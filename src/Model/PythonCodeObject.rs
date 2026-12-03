//! `CPython` code objects and their metadata.

use std::fmt;
use std::sync::Arc;

use super::exception_table_entry::ExceptionTableEntry;
use super::fail_fast_exception::FailFastException;
use super::frozen_set_value::FrozenSetValue;
use super::op_codes::OpCodes;
use super::python_instruction::PythonInstruction;
use super::slice_value::SliceValue;

/// A non-null value in a constant table or instruction operand.
#[derive(Clone, Debug)]
pub enum PythonValue {
    /// A Boolean value.
    Bool(bool),
    /// An integer representable as a signed 32-bit value.
    Integer(i32),
    /// An integer representable as a signed 64-bit value.
    Long(i64),
    /// A larger integer, represented in decimal.
    BigInteger(String),
    /// A double-precision floating-point value.
    Float(f64),
    /// A double-precision complex value.
    Complex {
        /// Real component.
        real: f64,
        /// Imaginary component.
        imag: f64,
    },
    /// A Unicode string.
    String(String),
    /// A Python string containing surrogate code points that Rust strings cannot represent.
    SurrogateString(Vec<u32>),
    /// A byte string.
    Bytes(Vec<u8>),
    /// An ordered sequence of constants.
    Tuple(Vec<Option<Self>>),
    /// A set represented in decode order.
    Set(Vec<Option<Self>>),
    /// An immutable set.
    FrozenSet(FrozenSetValue),
    /// Slice bounds and stride.
    Slice(Box<SliceValue>),
    /// A nested code object.
    Code(Arc<PythonCodeObject>),
    /// The `Ellipsis` singleton.
    Ellipsis,
}

impl fmt::Display for PythonValue {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Bool(value) => formatter.write_str(if *value { "True" } else { "False" }),
            Self::Integer(value) => value.fmt(formatter),
            Self::Long(value) => value.fmt(formatter),
            Self::BigInteger(value) | Self::String(value) => value.fmt(formatter),
            Self::SurrogateString(codepoints) => {
                for point in codepoints {
                    write!(formatter, "\\U{point:08x}")?;
                }
                Ok(())
            }
            Self::Float(value) if value.is_infinite() => {
                formatter.write_str(if value.is_sign_negative() {
                    "-Infinity"
                } else {
                    "Infinity"
                })
            }
            Self::Float(value) => value.fmt(formatter),
            Self::Complex { real, imag } => write!(formatter, "<{real}; {imag}>"),
            Self::Bytes(value) => write!(formatter, "{value:?}"),
            Self::Tuple(value) | Self::Set(value) => write!(formatter, "{value:?}"),
            Self::FrozenSet(value) => write!(formatter, "{value:?}"),
            Self::Slice(value) => write!(formatter, "{value:?}"),
            Self::Code(value) => formatter.write_str(&value.name),
            Self::Ellipsis => formatter.write_str("Ellipsis"),
        }
    }
}

/// A decoded `CPython` code object.
#[derive(Clone, Debug)]
pub struct PythonCodeObject {
    /// Unqualified name.
    pub name: String,
    /// Qualified name.
    pub qual_name: String,
    /// `CPython` version that produced the bytecode.
    pub python_version: String,
    /// Original source filename.
    pub file_name: String,
    /// First source line number.
    pub first_line_no: i32,
    /// Number of positional arguments.
    pub arg_count: i32,
    /// Number of positional-only arguments.
    pub pos_only_arg_count: i32,
    /// Number of keyword-only arguments.
    pub kw_only_arg_count: i32,
    /// Required value stack size.
    pub stack_size: i32,
    /// `CPython` code flags.
    pub flags: i32,
    /// Constant table in bytecode order.
    pub constants: Vec<Option<PythonValue>>,
    /// Referenced names in bytecode order.
    pub names: Vec<String>,
    /// Local variable names in bytecode order.
    pub var_names: Vec<String>,
    /// Free variable names in bytecode order.
    pub free_vars: Vec<String>,
    /// Cell variable names in bytecode order.
    pub cell_vars: Vec<String>,
    /// Decoded instruction stream.
    pub instructions: Vec<PythonInstruction>,
    /// Exception handlers in table order.
    pub exception_table: Vec<ExceptionTableEntry>,
    /// Nested code objects in constant order.
    pub nested_codes: Vec<Arc<Self>>,
}

impl PythonCodeObject {
    pub(crate) fn validate_control_flow(&self) -> Result<(), FailFastException> {
        let malformed = |message| FailFastException::new(message, None);
        let Some(last) = self.instructions.last() else {
            return Err(malformed("empty instruction stream".to_owned()));
        };
        let end = last.offset.checked_add(2).ok_or_else(|| {
            malformed(format!(
                "instruction offset {} overflows bytecode end",
                last.offset
            ))
        })?;
        // Dialect normalization may expand one instruction into several at the same offset.
        let mut prev = 0;
        for ins in &self.instructions {
            if ins.offset < prev || ins.offset % 2 != 0 {
                return Err(malformed(format!(
                    "invalid instruction offset {}",
                    ins.offset
                )));
            }
            prev = ins.offset;
        }
        let has_offset = |offset| {
            self.instructions
                .binary_search_by_key(&offset, |ins| ins.offset)
                .is_ok()
        };
        for ins in &self.instructions {
            if ins.target_offset.map_or_else(
                || OpCodes::requires_target(ins.op_code),
                |target| !has_offset(target),
            ) {
                return Err(malformed(format!(
                    "invalid jump target {:?} at offset {}",
                    ins.target_offset, ins.offset,
                )));
            }
        }
        for entry in &self.exception_table {
            if entry.start >= entry.end
                || !(0..=self.stack_size).contains(&entry.depth)
                || !has_offset(entry.start)
                || !has_offset(entry.target)
                || (entry.end != end && !has_offset(entry.end))
            {
                return Err(malformed(format!(
                    "invalid exception range or target: {entry:?}"
                )));
            }
        }
        Ok(())
    }
}
