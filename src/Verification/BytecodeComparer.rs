//! Bytecode identity and mismatch diagnostics.

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::Arc;

use crate::core::py_bridge::{PyBridge, PyBridgeError};
use crate::core::python_locator::PythonLocator;
use crate::model::fail_fast_exception::FailFastException;
use crate::model::op_codes::OpCodes;
use crate::model::python_code_object::{PythonCodeObject, PythonValue};
use crate::model::python_instruction::PythonInstruction;

/// The result of comparing two code objects and their nested code objects.
#[derive(Debug)]
pub struct DiffResult {
    /// Whether any discrepancies were found.
    pub is_identical: bool,
    /// Number of compared instructions in the original.
    pub total_original: usize,
    /// Number of compared instructions in the recompiled input.
    pub total_decompiled: usize,
    /// Mismatch diagnostics in comparison order, with long nested paths abbreviated.
    pub discrepancies: Vec<String>,
}

/// Compares normalized instructions, code metadata, and constants.
pub struct BytecodeComparer;

type CodeIndices = BTreeMap<*const PythonCodeObject, usize>;
type CodeIndicesPair<'a> = (&'a CodeIndices, &'a CodeIndices);

impl BytecodeComparer {
    /// Compiles the emitted source and compares it against the original bytecode.
    pub fn compare(
        original_path: &Path,
        decompiled_source: &str,
        original_code: Option<&PythonCodeObject>,
    ) -> Result<DiffResult, PyBridgeError> {
        let loaded;
        let orig_code = if let Some(code) = original_code {
            code
        } else {
            loaded = PyBridge::load(original_path, None)?;
            &loaded
        };
        let decomp_code =
            PyBridge::recompile(decompiled_source, original_path, &orig_code.python_version)?;

        let mut diffs = Vec::new();
        let mut orig_total = 0;
        let mut decomp_total = 0;
        Self::compare_code_object(
            orig_code,
            &decomp_code,
            "<module>",
            &mut diffs,
            &mut orig_total,
            &mut decomp_total,
            0,
        )?;
        Ok(DiffResult {
            is_identical: diffs.is_empty(),
            total_original: orig_total,
            total_decompiled: decomp_total,
            discrepancies: diffs,
        })
    }

    fn compare_code_object(
        orig: &PythonCodeObject,
        decomp: &PythonCodeObject,
        path: &str,
        diffs: &mut Vec<String>,
        orig_total: &mut usize,
        decomp_total: &mut usize,
        depth: usize,
    ) -> Result<(), FailFastException> {
        if depth > 64 {
            diffs.push(format!("{path}: code-object nesting exceeds 64 levels"));
            return Ok(());
        }
        orig.validate_control_flow()?;
        if orig.name != decomp.name {
            diffs.push(format!(
                "{path}: code name '{}' vs '{}'",
                orig.name, decomp.name
            ));
        }
        if orig.qual_name != decomp.qual_name {
            diffs.push(format!(
                "{path}: qualname '{}' vs '{}'",
                orig.qual_name, decomp.qual_name
            ));
        }
        Self::compare_scalar(path, "argcount", orig.arg_count, decomp.arg_count, diffs);
        Self::compare_scalar(
            path,
            "posonlyargcount",
            orig.pos_only_arg_count,
            decomp.pos_only_arg_count,
            diffs,
        );
        Self::compare_scalar(
            path,
            "kwonlyargcount",
            orig.kw_only_arg_count,
            decomp.kw_only_arg_count,
            diffs,
        );
        Self::compare_scalar(path, "flags", orig.flags, decomp.flags, diffs);
        Self::compare_string_list(path, "names", &orig.names, &decomp.names, diffs);
        Self::compare_string_list(path, "varnames", &orig.var_names, &decomp.var_names, diffs);
        Self::compare_string_list(path, "freevars", &orig.free_vars, &decomp.free_vars, diffs);
        Self::compare_string_list(path, "cellvars", &orig.cell_vars, &decomp.cell_vars, diffs);
        let orig_line = Self::first_line_metadata_load(orig);
        let decomp_line = Self::first_line_metadata_load(decomp);
        let (orig_skip, decomp_skip) = match orig_line.zip(decomp_line) {
            Some((a, b)) if orig.first_line_no != decomp.first_line_no => (
                Self::metadata_constant_indices(orig, a, decomp, b),
                Self::metadata_constant_indices(decomp, b, orig, a),
            ),
            _ => (Vec::new(), Vec::new()),
        };
        let orig_indices = Self::index_nested_codes(orig);
        let decomp_indices = Self::index_nested_codes(decomp);
        let code_indices = (&orig_indices, &decomp_indices);
        Self::compare_constants(
            path,
            &Self::filter_constants(&orig.constants, &orig_skip),
            &Self::filter_constants(&decomp.constants, &decomp_skip),
            code_indices,
            diffs,
        )?;

        let orig_instrs: Vec<_> = orig
            .instructions
            .iter()
            .filter(|i| !Self::is_transparent(i))
            .collect();
        let decomp_instrs: Vec<_> = decomp
            .instructions
            .iter()
            .filter(|i| !Self::is_transparent(i))
            .collect();
        let overflow = || FailFastException::new("instruction count overflow", None);
        *orig_total = orig_total
            .checked_add(orig_instrs.len())
            .ok_or_else(overflow)?;
        *decomp_total = decomp_total
            .checked_add(decomp_instrs.len())
            .ok_or_else(overflow)?;
        Self::compare_instructions(
            path,
            &orig_instrs,
            &decomp_instrs,
            code_indices,
            (orig_line.map(|i| i.offset), decomp_line.map(|i| i.offset)),
            (&orig_skip, &decomp_skip),
            diffs,
        )?;
        Self::compare_exception_table(path, orig, decomp, &orig_instrs, &decomp_instrs, diffs);

        let orig_nested = &orig.nested_codes;
        let decomp_nested = &decomp.nested_codes;
        if orig_nested.len() != decomp_nested.len() {
            diffs.push(format!(
                "{path}: nested code-object count {} vs {}",
                orig_nested.len(),
                decomp_nested.len()
            ));
        }
        for (i, (original, decompiled)) in orig_nested.iter().zip(decomp_nested).enumerate() {
            Self::compare_code_object(
                original,
                decompiled,
                &format!("{path:.96}/{:.64}#{i}", original.name),
                diffs,
                orig_total,
                decomp_total,
                depth + 1,
            )?;
        }
        Ok(())
    }

    fn is_transparent(instruction: &PythonInstruction) -> bool {
        matches!(
            instruction.op_name.as_str(),
            "NOP" | "EXTENDED_ARG" | "NOT_TAKEN"
        )
    }

    fn index_nested_codes(code: &PythonCodeObject) -> CodeIndices {
        let mut indices = CodeIndices::new();
        for (index, child) in code.nested_codes.iter().enumerate() {
            indices.entry(Arc::as_ptr(child)).or_insert(index);
        }
        indices
    }

    fn first_line_metadata_load(code: &PythonCodeObject) -> Option<&PythonInstruction> {
        if code.name == "<module>"
            || !matches!(
                PythonLocator::major_minor(&code.python_version),
                Some("3.13" | "3.14" | "3.15")
            )
        {
            return None;
        }
        let prologue: Vec<_> = code
            .instructions
            .iter()
            .filter(|ins| !Self::is_transparent(ins))
            .skip_while(|ins| {
                matches!(
                    ins.op_code,
                    OpCodes::COPY_FREE_VARS | OpCodes::MAKE_CELL | OpCodes::RESUME
                )
            })
            .take(6)
            .collect();
        let [name, module, qualname, store_qualname, line, store_line] = prologue.as_slice() else {
            return None;
        };
        let named = |ins: &PythonInstruction, op, expected| {
            ins.op_code == op
                && matches!(ins.arg_val.as_ref(), Some(PythonValue::String(text)) if text == expected)
        };
        let line_matches = match line.arg_val.as_ref() {
            Some(PythonValue::Long(line)) => *line == i64::from(code.first_line_no),
            Some(PythonValue::Integer(line)) => *line == code.first_line_no,
            _ => false,
        };
        (named(name, OpCodes::LOAD_NAME, "__name__")
            && named(module, OpCodes::STORE_NAME, "__module__")
            && named(qualname, OpCodes::LOAD_CONST, code.qual_name.as_str())
            && named(store_qualname, OpCodes::STORE_NAME, "__qualname__")
            && line.op_code == OpCodes::LOAD_CONST
            && line_matches
            && named(store_line, OpCodes::STORE_NAME, "__firstlineno__"))
        .then_some(*line)
    }

    fn metadata_constant_indices(
        code: &PythonCodeObject,
        load: &PythonInstruction,
        other: &PythonCodeObject,
        other_load: &PythonInstruction,
    ) -> Vec<i32> {
        let constant_index =
            |ins: &PythonInstruction| ins.op_arg.filter(|_| Self::uses_constant_index(ins));
        let own_index = constant_index(load);
        let mut excluded: Vec<_> = own_index.into_iter().collect();
        let shared = constant_index(other_load).is_some_and(|index| {
            other
                .instructions
                .iter()
                .any(|ins| ins.offset != other_load.offset && constant_index(ins) == Some(index))
        });
        if shared {
            // CPython can intern a user literal in the line metadata's slot. Its
            // position may shift after recompilation, but its uses still compare by value.
            let alias = code.instructions.iter().find_map(|ins| {
                let index = constant_index(ins).filter(|&index| Some(index) != own_index)?;
                match (ins.arg_val.as_ref(), other_load.arg_val.as_ref()) {
                    (Some(PythonValue::Long(a)), Some(PythonValue::Long(b))) if a == b => {
                        Some(index)
                    }
                    (Some(PythonValue::Integer(a)), Some(PythonValue::Integer(b))) if a == b => {
                        Some(index)
                    }
                    _ => None,
                }
            });
            excluded.extend(alias);
        }
        excluded
    }

    fn uses_constant_index(ins: &PythonInstruction) -> bool {
        matches!(
            ins.op_name.as_str(),
            "LOAD_CONST" | "RETURN_CONST" | "KW_NAMES"
        )
    }

    fn filter_constants<'a>(
        constants: &'a [Option<PythonValue>],
        skip: &[i32],
    ) -> Vec<Option<&'a PythonValue>> {
        constants
            .iter()
            .enumerate()
            .filter(|(i, _)| !skip.iter().any(|&skip| usize::try_from(skip) == Ok(*i)))
            .map(|(_, value)| value.as_ref())
            .collect()
    }

    fn remap_const_index(ins: &PythonInstruction, skip: &[i32]) -> Option<i32> {
        let index = ins.op_arg?;
        if !Self::uses_constant_index(ins) {
            return Some(index);
        }
        Some(skip.iter().fold(index, |mapped, &skipped| {
            if 0 <= skipped && skipped < index {
                mapped - 1
            } else {
                mapped
            }
        }))
    }

    fn compare_instructions(
        path: &str,
        orig_instrs: &[&PythonInstruction],
        decomp_instrs: &[&PythonInstruction],
        code_indices: CodeIndicesPair<'_>,
        metadata_offsets: (Option<i32>, Option<i32>),
        skipped_constants: (&[i32], &[i32]),
        diffs: &mut Vec<String>,
    ) -> Result<(), FailFastException> {
        let orig_offsets: Vec<_> = orig_instrs
            .iter()
            .map(|instruction| instruction.offset)
            .collect();
        let decomp_offsets: Vec<_> = decomp_instrs
            .iter()
            .map(|instruction| instruction.offset)
            .collect();
        let max_len = orig_instrs.len().max(decomp_instrs.len());
        for i in 0..max_len {
            let (orig, decomp) = match (orig_instrs.get(i), decomp_instrs.get(i)) {
                (None, Some(decomp)) => {
                    diffs.push(format!(
                        "{path}: extra instruction #{i} in decompiled: {} at offset {}",
                        decomp.op_name, decomp.offset,
                    ));
                    continue;
                }
                (Some(orig), None) => {
                    diffs.push(format!(
                        "{path}: missing instruction #{i} in decompiled: {} at offset {}",
                        orig.op_name, orig.offset,
                    ));
                    continue;
                }
                (Some(orig), Some(decomp)) => (orig, decomp),
                (None, None) => {
                    return Err(FailFastException::new(
                        "instruction index out of bounds",
                        None,
                    ));
                }
            };
            let name = &orig.op_name;
            let literal = |ins: &PythonInstruction| {
                matches!(ins.op_name.as_str(), "LOAD_CONST" | "LOAD_SMALL_INT")
            };
            if orig.op_code != decomp.op_code
                || (orig.op_name != decomp.op_name && !(literal(orig) && literal(decomp)))
            {
                diffs.push(format!(
                    "{path}: instr #{i} opcode {name} vs {}",
                    decomp.op_name
                ));
                continue;
            }
            if metadata_offsets == (Some(orig.offset), Some(decomp.offset)) {
                continue;
            }
            if orig.target_offset.is_some() || decomp.target_offset.is_some() {
                let orig_target = orig
                    .target_offset
                    .map(|offset| Self::map_boundary(&orig_offsets, offset));
                let decomp_target = decomp
                    .target_offset
                    .map(|offset| Self::map_boundary(&decomp_offsets, offset));
                if orig_target != decomp_target {
                    diffs.push(format!(
                        "{path}: instr #{i} {name} jump target #{} vs #{} (offset {} vs {})",
                        Self::format_index(orig_target),
                        Self::format_index(decomp_target),
                        Self::format_offset(orig.target_offset),
                        Self::format_offset(decomp.target_offset),
                    ));
                }
                continue;
            }
            let left = orig.arg_val.as_ref();
            let right = decomp.arg_val.as_ref();
            let same_values = || Self::indexed_values_equal(left, right, code_indices);
            if literal(orig) && literal(decomp) && same_values()? {
                continue;
            }
            let orig_arg = Self::remap_const_index(orig, skipped_constants.0);
            let decomp_arg = Self::remap_const_index(decomp, skipped_constants.1);
            if orig_arg != decomp_arg {
                diffs.push(format!(
                    "{path}: instr #{i} {name} arg {} vs {} (value {} vs {})",
                    Self::format_offset(orig_arg),
                    Self::format_offset(decomp_arg),
                    Self::format_value(left, 0)?,
                    Self::format_value(right, 0)?,
                ));
                continue;
            }
            if !same_values()? {
                diffs.push(format!(
                    "{path}: instr #{i} {name} value {} vs {}",
                    Self::format_value(left, 0)?,
                    Self::format_value(right, 0)?
                ));
            }
        }
        Ok(())
    }

    fn compare_exception_table(
        path: &str,
        orig: &PythonCodeObject,
        decomp: &PythonCodeObject,
        orig_instrs: &[&PythonInstruction],
        decomp_instrs: &[&PythonInstruction],
        diffs: &mut Vec<String>,
    ) {
        if orig.exception_table.len() != decomp.exception_table.len() {
            diffs.push(format!(
                "{path}: exception table entries {} vs {}",
                orig.exception_table.len(),
                decomp.exception_table.len()
            ));
        }
        let orig_offsets: Vec<_> = orig_instrs.iter().map(|i| i.offset).collect();
        let decomp_offsets: Vec<_> = decomp_instrs.iter().map(|i| i.offset).collect();
        for (i, (a, b)) in orig
            .exception_table
            .iter()
            .zip(&decomp.exception_table)
            .enumerate()
        {
            let normalized_a = (
                Self::map_boundary(&orig_offsets, a.start),
                Self::map_boundary(&orig_offsets, a.end),
                Self::map_boundary(&orig_offsets, a.target),
                a.depth,
                a.last_i,
            );
            let normalized_b = (
                Self::map_boundary(&decomp_offsets, b.start),
                Self::map_boundary(&decomp_offsets, b.end),
                Self::map_boundary(&decomp_offsets, b.target),
                b.depth,
                b.last_i,
            );
            if normalized_a != normalized_b {
                let (start_a, end_a, target_a, depth_a, last_i_a) = normalized_a;
                let (start_b, end_b, target_b, depth_b, last_i_b) = normalized_b;
                diffs.push(format!(
                    "{path}: exception entry #{i} [{start_a}..{end_a}) -> #{} depth {depth_a} lasti {} vs [{start_b}..{end_b}) -> #{} depth {depth_b} lasti {}",
                    target_a, Self::format_bool(last_i_a), target_b, Self::format_bool(last_i_b),
                ));
            }
        }
    }

    fn map_boundary(offsets: &[i32], boundary: i32) -> usize {
        offsets.partition_point(|&offset| offset < boundary)
    }

    fn format_offset(offset: Option<i32>) -> String {
        offset.map_or_else(String::new, |offset| offset.to_string())
    }

    fn format_index(index: Option<usize>) -> String {
        index.map_or_else(|| "-1".to_owned(), |index| index.to_string())
    }

    fn format_bool(flag: bool) -> &'static str {
        if flag { "True" } else { "False" }
    }

    fn compare_scalar(path: &str, label: &str, orig: i32, decomp: i32, diffs: &mut Vec<String>) {
        if orig != decomp {
            diffs.push(format!("{path}: {label} {orig} vs {decomp}"));
        }
    }

    fn compare_string_list(
        path: &str,
        label: &str,
        orig: &[String],
        decomp: &[String],
        diffs: &mut Vec<String>,
    ) {
        if orig != decomp {
            diffs.push(format!(
                "{path}: {label} [{}] vs [{}]",
                orig.join(", "),
                decomp.join(", ")
            ));
        }
    }

    fn compare_constants(
        path: &str,
        orig: &[Option<&PythonValue>],
        decomp: &[Option<&PythonValue>],
        code_indices: CodeIndicesPair<'_>,
        diffs: &mut Vec<String>,
    ) -> Result<(), FailFastException> {
        if orig.len() != decomp.len() {
            diffs.push(format!(
                "{path}: constant count {} vs {}",
                orig.len(),
                decomp.len()
            ));
        }
        for (i, (&a, &b)) in orig.iter().zip(decomp).enumerate() {
            if !Self::indexed_values_equal(a, b, code_indices)? {
                diffs.push(format!(
                    "{path}: constant #{i} {} vs {}",
                    Self::format_value(a, 0)?,
                    Self::format_value(b, 0)?
                ));
            }
        }
        Ok(())
    }

    pub(crate) fn values_equal(
        a: Option<&PythonValue>,
        b: Option<&PythonValue>,
        depth: usize,
    ) -> Result<bool, FailFastException> {
        Ok(ConstantKey::new(a, None, depth)? == ConstantKey::new(b, None, depth)?)
    }

    fn indexed_values_equal(
        a: Option<&PythonValue>,
        b: Option<&PythonValue>,
        (left, right): CodeIndicesPair<'_>,
    ) -> Result<bool, FailFastException> {
        Ok(ConstantKey::new(a, Some(left), 0)? == ConstantKey::new(b, Some(right), 0)?)
    }

    fn format_value(
        value: Option<&PythonValue>,
        depth: usize,
    ) -> Result<String, FailFastException> {
        if depth > 64 {
            return Err(FailFastException::new(
                "constant nesting exceeds 64 levels",
                None,
            ));
        }
        let Some(value) = value else {
            return Ok("None".to_owned());
        };
        let format_items = |items: &[Option<PythonValue>]| {
            items
                .iter()
                .map(|item| Self::format_value(item.as_ref(), depth + 1))
                .collect::<Result<Vec<_>, _>>()
                .map(|items| items.join(", "))
        };
        Ok(match value {
            PythonValue::String(text) => format!("'{text}'"),
            PythonValue::SurrogateString(_) => format!("'{value}'"),
            PythonValue::Ellipsis | PythonValue::Bool(_) | PythonValue::Float(_) => {
                value.to_string()
            }
            PythonValue::Tuple(list) => format!("[{}]", format_items(list)?),
            PythonValue::Set(set) => format!("{{{}}}", format_items(set)?),
            PythonValue::FrozenSet(frozen) => {
                format!("frozenset({{{}}})", format_items(&frozen.items)?)
            }
            PythonValue::Slice(slice) => format!(
                "slice({}, {}, {})",
                Self::format_value(slice.start.as_ref(), depth + 1)?,
                Self::format_value(slice.stop.as_ref(), depth + 1)?,
                Self::format_value(slice.step.as_ref(), depth + 1)?
            ),
            PythonValue::Integer(_) => format!("{value} (Int32)"),
            PythonValue::Long(_) => format!("{value} (Int64)"),
            PythonValue::BigInteger(_) => format!("{value} (BigInteger)"),
            PythonValue::Complex { .. } => format!("{value} (Complex)"),
            PythonValue::Bytes(_) => "System.Byte[] (Byte[])".to_owned(),
            PythonValue::Code(_) => format!("{value} (PythonCodeObject)"),
        })
    }
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum ConstantKey<'a> {
    None,
    Ellipsis,
    Bool(bool),
    Integer(i32),
    Long(i64),
    BigInteger(&'a str),
    Float(u64),
    Complex(u64, u64),
    String(&'a str),
    SurrogateString(&'a [u32]),
    Bytes(&'a [u8]),
    Tuple(Vec<Self>),
    Set(Vec<Self>),
    FrozenSet(Vec<Self>),
    Slice(Box<[Self; 3]>),
    NestedCode(usize),
    ExternalCode(*const PythonCodeObject),
}

impl<'a> ConstantKey<'a> {
    pub(crate) fn for_literal(value: Option<&'a PythonValue>) -> Option<Self> {
        match value {
            Some(PythonValue::Tuple(items)) if !items.is_empty() => None,
            Some(
                PythonValue::Set(_)
                | PythonValue::FrozenSet(_)
                | PythonValue::Slice(_)
                | PythonValue::Code(_),
            ) => None,
            _ => Self::new(value, None, 0).ok(),
        }
    }

    fn new(
        value: Option<&'a PythonValue>,
        indices: Option<&CodeIndices>,
        depth: usize,
    ) -> Result<Self, FailFastException> {
        use PythonValue as V;

        if depth > 64 {
            return Err(FailFastException::new(
                "constant nesting exceeds 64 levels",
                None,
            ));
        }
        let Some(value) = value else {
            return Ok(Self::None);
        };
        let child = |value| Self::new(value, indices, depth + 1);
        let sequence = |items: &'a [Option<PythonValue>]| {
            items
                .iter()
                .map(|item| child(item.as_ref()))
                .collect::<Result<Vec<_>, _>>()
        };
        Ok(match value {
            V::Ellipsis => Self::Ellipsis,
            V::Bool(value) => Self::Bool(*value),
            V::Integer(value) => Self::Integer(*value),
            V::Long(value) => Self::Long(*value),
            V::BigInteger(value) => Self::BigInteger(value),
            V::Float(value) => Self::Float(value.to_bits()),
            V::Complex { real, imag } => Self::Complex(real.to_bits(), imag.to_bits()),
            V::String(value) => Self::String(value),
            V::SurrogateString(value) => Self::SurrogateString(value),
            V::Bytes(value) => Self::Bytes(value),
            V::Tuple(items) => Self::Tuple(sequence(items)?),
            V::Set(items) => {
                let mut keys = sequence(items)?;
                keys.sort_unstable();
                Self::Set(keys)
            }
            V::FrozenSet(items) => {
                let mut keys = sequence(&items.items)?;
                keys.sort_unstable();
                Self::FrozenSet(keys)
            }
            V::Slice(slice) => Self::Slice(Box::new([
                child(slice.start.as_ref())?,
                child(slice.stop.as_ref())?,
                child(slice.step.as_ref())?,
            ])),
            V::Code(code) => {
                let pointer = Arc::as_ptr(code);
                // Compare the reference here; the matching child is compared separately.
                indices
                    .and_then(|indices| indices.get(&pointer))
                    .copied()
                    .map_or(Self::ExternalCode(pointer), Self::NestedCode)
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::{BytecodeComparer, PythonValue};

    #[test]
    fn constant_types_and_float_bits_are_significant() {
        let zeroes = [
            PythonValue::Bool(false),
            PythonValue::Long(0),
            PythonValue::Float(0.0),
            PythonValue::Float(-0.0),
        ];
        for (i, a) in zeroes.iter().enumerate() {
            for (j, b) in zeroes.iter().enumerate() {
                assert_eq!(
                    BytecodeComparer::values_equal(Some(a), Some(b), 0).expect("equal"),
                    i == j
                );
            }
        }
        let a = PythonValue::Float(f64::from_bits(0x7ff8_0000_0000_0001));
        let b = PythonValue::Float(f64::from_bits(0x7ff8_0000_0000_0002));
        assert!(BytecodeComparer::values_equal(Some(&a), Some(&a), 0).expect("equal"));
        assert!(!BytecodeComparer::values_equal(Some(&a), Some(&b), 0).expect("different"));
    }

    #[test]
    fn bounds_recursive_constant_comparison() {
        let mut constant = PythonValue::Long(0);
        for _ in 0..65 {
            constant = PythonValue::Tuple(vec![Some(constant)]);
        }
        assert!(BytecodeComparer::values_equal(Some(&constant), Some(&constant), 0).is_err());
        assert!(BytecodeComparer::format_value(Some(&constant), 0).is_err());
    }
}
