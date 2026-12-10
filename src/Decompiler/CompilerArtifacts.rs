//! Reconstructs source constructs that leave only compiler metadata behind.

use std::borrow::Cow;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use super::control_structures::combine_bool;
use super::instruction_execution::{binary, call};
use super::python_emitter::PythonEmitter;
use super::structural_decompiler::{
    DecodeResult, MAX_DEPTH, StructuralDecompiler, constant, fail, name, return_stmt, strip_null,
};
use crate::ast::ast_budget::AstBudget;
use crate::ast::ast_nodes::{ExceptClause, ExprNode as Expr, StmtNode as Stmt};
use crate::model::frozen_set_value::FrozenSetValue;
use crate::model::op_codes::OpCodes as Op;
use crate::model::python_code_object::{PythonCodeObject, PythonValue as Value};
use crate::model::python_instruction::PythonInstruction;
use crate::verification::bytecode_comparer::{BytecodeComparer, ConstantKey};

#[derive(Default)]
pub(super) struct CompilerArtifacts {
    used_constants: BTreeSet<usize>,
    folded_constants: BTreeMap<usize, Expr>,
    explicit_empty_tuple_from: Option<usize>,
    packed_positional_tuples: BTreeSet<usize>,
    folded_annotation_guard: Option<usize>,
}

#[derive(Default)]
struct DeadBranch {
    names: Vec<String>,
    literals: Vec<Option<Value>>,
}

impl DeadBranch {
    fn statement(self) -> Stmt {
        let mut body: Vec<_> = self
            .names
            .into_iter()
            .map(|ident| expression_statement(name(ident)))
            .collect();
        body.extend(self.literals.into_iter().map(|value| {
            expression_statement(Expr::ListExpr {
                elements: vec![constant(value)],
            })
        }));
        Stmt::IfStmt {
            condition: Box::new(constant(Some(Value::Bool(false)))),
            then_body: body,
            else_body: Vec::new(),
        }
    }
}

impl CompilerArtifacts {
    pub(super) fn build(code: &PythonCodeObject, version: (u32, u32)) -> DecodeResult<Self> {
        // Reconstructing constant order can require two index tables at once.
        AstBudget::new().collection_items(code.constants.len(), 2 * size_of::<Option<usize>>())?;
        let mut result = Self::default();
        let mut first_loads = vec![None; code.constants.len()];
        let orders_empty_tuples = matches!(version, (3, 10..=13));
        for (position, instruction) in code.instructions.iter().enumerate() {
            let Some(index) = instruction.op_arg.and_then(|arg| usize::try_from(arg).ok()) else {
                continue;
            };
            let Some(first) = first_loads.get_mut(index) else {
                continue;
            };
            let op_name = instruction.op_name.as_str();
            if matches!(op_name, "LOAD_CONST" | "KW_NAMES" | "RETURN_CONST") {
                result.used_constants.insert(index);
                if orders_empty_tuples || op_name == "LOAD_CONST" {
                    first.get_or_insert(position);
                }
            }
        }
        if orders_empty_tuples {
            // The peephole optimizer's empty call tuple follows the constants
            // recorded by code generation. An earlier slot can be explicit,
            // but its first source use must follow the preceding constants.
            let mut first_possible = 0;
            let count = code.constants.len().saturating_sub(1);
            for (value, position) in code.constants.iter().zip(&first_loads).take(count) {
                if matches!(value, Some(Value::Tuple(items)) if items.is_empty()) {
                    result.explicit_empty_tuple_from = Some(first_possible);
                    break;
                }
                // A function can reserve None at slot zero and first load it
                // in an implicit return after the whole body.
                if let Some(position) = position.filter(|_| value.is_some()) {
                    first_possible = first_possible.max(position + 1);
                }
            }
            // An eager annotation can keep the True constant of a folded
            // guard. Its slot precedes the first literal of the live suite.
            result.folded_annotation_guard = code
                .constants
                .iter()
                .zip(first_loads.windows(2))
                .find_map(|(value, uses)| match (value, uses) {
                    (Some(Value::Bool(true)), [None, Some(next)]) => Some(*next),
                    _ => None,
                });
        }
        if version < (3, 14) {
            result.find_packed_positional_tuples(code, version, &first_loads);
        } else {
            result.recover_folds(code, &first_loads)?;
        }
        if version >= (3, 10) {
            result.recover_positive_operands(code, version, &first_loads)?;
        }
        if matches!(version, (3, 10..=13)) {
            result.recover_retained_tests(code, version, &first_loads)?;
        }
        Ok(result)
    }

    fn recover_retained_tests(
        &mut self,
        code: &PythonCodeObject,
        version: (u32, u32),
        first_loads: &[Option<usize>],
    ) -> DecodeResult<()> {
        let mut budget = AstBudget::new();
        for (slot, (guard, positions)) in code
            .constants
            .iter()
            .zip(first_loads.windows(2))
            .enumerate()
        {
            let (test, op, live, dead) = match (guard, positions) {
                (Some(Value::Bool(true)), [Some(first), Some(live)]) if live < first => {
                    (true, "and", *live, slot + 1..slot + 1)
                }
                (Some(Value::Bool(false)), [None, _]) if version < (3, 12) => {
                    let Some((next, live)) = first_loads
                        .iter()
                        .enumerate()
                        .skip(slot + 1)
                        .find_map(|(next, live)| live.map(|live| (next, live)))
                    else {
                        continue;
                    };
                    (false, "or", live, slot + 1..next)
                }
                _ => continue,
            };
            let Some(load) = code.instructions.get(live).filter(|load| {
                load.op_name == "LOAD_CONST"
                    && !load.is_jump_target
                    && (test || load.starts_line.is_none())
            }) else {
                continue;
            };
            // Constant tests can reserve a slot before the live expression.
            let Some(value) = load.arg_val.as_ref().filter(|value| preservable(value)) else {
                continue;
            };
            let dead_values = code.constants.get(dead.clone()).unwrap_or_default();
            if !dead_values.is_empty() {
                let previous = first_loads
                    .get(..slot)
                    .and_then(|loads| loads.iter().rev().flatten().next())
                    .copied();
                let start = previous.map_or(0, |position| position + 1);
                // A line-bearing NOP gives the dead literals a statement site
                // of their own. Otherwise they can belong to a folded ternary.
                if !dead_values
                    .iter()
                    .all(|value| value.as_ref().is_some_and(preservable))
                    || !code
                        .instructions
                        .get(start..live)
                        .is_some_and(|instructions| {
                            instructions
                                .iter()
                                .all(|ins| ins.op_code != Op::NOP || ins.starts_line.is_none())
                        })
                {
                    continue;
                }
            }
            let operand = self
                .folded_constants
                .remove(&live)
                .unwrap_or_else(|| constant(Some(value.clone())));
            let condition = constant(Some(Value::Bool(test)));
            let folded = if dead_values.is_empty() {
                combine_bool(op, condition, operand)
            } else {
                let mut elements = Vec::new();
                for value in dead_values {
                    budget.collection_items(1, size_of::<Expr>())?;
                    budget.value(value.as_ref(), 0)?;
                    elements.push(constant(value.clone()));
                }
                Expr::TernaryExpr {
                    condition: Box::new(condition),
                    if_true: Box::new(Expr::ListExpr { elements }),
                    if_false: Box::new(operand),
                }
            };
            budget.expression(&folded)?;
            self.folded_constants.insert(live, folded);
            self.used_constants.insert(slot);
            self.used_constants.extend(dead);
        }
        Ok(())
    }

    fn recover_positive_operands(
        &mut self,
        code: &PythonCodeObject,
        version: (u32, u32),
        first_loads: &[Option<usize>],
    ) -> DecodeResult<()> {
        let mut positions = BTreeMap::new();
        let mut instructions = code.instructions.iter().enumerate().peekable();
        while let Some((position, load)) = instructions.next() {
            if load.op_code != Op::LOAD_CONST
                || !load.arg_val.as_ref().is_some_and(positive_folds)
                || !instructions.peek().is_some_and(|(_, ins)| {
                    ins.op_code == Op::UNARY_POSITIVE
                        || (ins.op_code == Op::CALL_INTRINSIC_1 && ins.op_arg == Some(5))
                })
            {
                continue;
            }
            positions.insert(position, None);
        }

        // In 3.10–3.12 the literal eliminated by the short-circuit optimizer
        // can remain in the pool between adjacent live constants.
        if version < (3, 13) {
            let mut previous_slot = 0;
            let mut earliest = 0;
            for (slot, &next) in first_loads.iter().enumerate() {
                let Some(next) = next else { continue };
                if let Some([Some(Value::String(text))]) = code.constants.get(previous_slot..slot)
                    && !text.is_empty()
                    && earliest < next
                {
                    let mut candidates = positions.range_mut(earliest..next);
                    if let Some((_, guard)) = candidates.next()
                        && candidates.next().is_none()
                    {
                        *guard = Some((previous_slot, text));
                    }
                }
                previous_slot = slot + 1;
                if code.constants.get(slot).is_some_and(Option::is_some) {
                    earliest = earliest.max(next + 1);
                }
            }
        }

        let mut budget = AstBudget::new();
        for (position, guard) in positions {
            let Some(value) = code
                .instructions
                .get(position)
                .and_then(|ins| ins.arg_val.as_ref())
            else {
                continue;
            };
            let operand = self
                .folded_constants
                .remove(&position)
                .unwrap_or_else(|| constant(Some(value.clone())));
            let guard = if let Some((slot, text)) = guard {
                self.used_constants.insert(slot);
                constant(Some(Value::String(text.clone())))
            } else {
                // An unoptimized unary plus would have folded a literal.
                // A short circuit between identical operands delays that
                // folding without introducing another literal into the pool.
                operand.clone()
            };
            let operand = combine_bool("and", guard, operand);
            budget.expression(&operand)?;
            self.folded_constants.insert(position, operand);
        }
        Ok(())
    }

    fn find_packed_positional_tuples(
        &mut self,
        code: &PythonCodeObject,
        version: (u32, u32),
        first_loads: &[Option<usize>],
    ) {
        let mut earlier_literals = BTreeSet::new();
        let mut latest_load = None;
        for (value, first_load) in code.constants.iter().zip(first_loads) {
            let Some(value) = value else { continue };
            if let (Value::Tuple(items), Some(position)) = (value, first_load) {
                // CALL_FUNCTION_EX's positional tuple is folded after codegen.
                // Keyword literals can precede it in the pool but be loaded later.
                let ordered_after_keywords = latest_load.is_some_and(|load| load > *position);
                let has_folded_member = version < (3, 12)
                    && items.iter().any(|item| {
                        ConstantKey::for_literal(item.as_ref())
                            .is_some_and(|key| earlier_literals.contains(&key))
                    });
                if !items.is_empty() && (ordered_after_keywords || has_folded_member) {
                    self.packed_positional_tuples.insert(*position);
                }
            }
            if let Some(position) = first_load {
                latest_load = latest_load.max(Some(*position));
            } else if version < (3, 12) {
                if let Some(key) = ConstantKey::for_literal(Some(value)) {
                    earlier_literals.insert(key);
                }
            }
        }
    }

    fn recover_folds(
        &mut self,
        code: &PythonCodeObject,
        first_loads: &[Option<usize>],
    ) -> DecodeResult<()> {
        let mut earliest = None;
        let mut delayed_true = BTreeMap::new();
        for (index, (value, position)) in code.constants.iter().zip(first_loads).enumerate().rev() {
            if matches!(value, Some(Value::Bool(true)))
                && let Some((here, later)) =
                    position.zip(earliest).filter(|(here, later)| later < here)
            {
                let before = first_loads
                    .get(index + 1)
                    .copied()
                    .flatten()
                    .filter(|next| *next < here);
                delayed_true.insert(index, before.unwrap_or(later));
            }
            // Folded tuples can be placed late in the pool even when all of
            // their source operands precede this boolean. Only an out-of-order
            // scalar literal can anchor the retained boolean to an earlier fold.
            if let Some(position) = position.filter(|_| value.as_ref().is_some_and(preservable)) {
                earliest =
                    Some(earliest.map_or(position, |previous: usize| previous.min(position)));
            }
        }
        let mut latest = None;
        let prior_loads: Vec<_> = code
            .constants
            .iter()
            .zip(first_loads)
            .enumerate()
            .map(|(slot, (value, position))| {
                let prior = latest;
                if !(delayed_true.contains_key(&slot) || value.as_ref().is_some_and(is_generated)) {
                    latest = latest.max(*position);
                }
                prior
            })
            .collect();
        let mut operand = code
            .constants
            .first()
            .and_then(Option::as_ref)
            .filter(|_| !self.used_constants.contains(&0));
        let mut literal_slots = None;
        let index_literals = || {
            let mut slots = BTreeMap::new();
            for (slot, value) in code.constants.iter().enumerate() {
                if let Some(key) = ConstantKey::for_literal(value.as_ref()) {
                    slots.entry(key).or_insert(slot);
                }
            }
            slots
        };
        let mut budget = AstBudget::new();
        for (position, instruction) in code.instructions.iter().enumerate() {
            if instruction.op_code != Op::LOAD_CONST
                || instruction.op_name == "LOAD_COMMON_CONSTANT"
            {
                continue;
            }
            let Some(value) = instruction.arg_val.as_ref() else {
                continue;
            };
            if let Value::FrozenSet(set) = value {
                let slots = literal_slots.get_or_insert_with(index_literals);
                if self.order_set_members(position, set, slots, &mut budget)? {
                    self.used_constants.insert(0);
                    operand = None;
                }
                continue;
            }
            if let (Some(first), Value::Tuple(items)) = (operand, value)
                && items.len() >= 3
                && code
                    .instructions
                    .get(position + 1)
                    .is_some_and(|ins| ins.op_code == Op::LIST_EXTEND)
                && let Some(member) = items.first().and_then(Option::as_ref)
                && BytecodeComparer::values_equal(Some(first), Some(member), 0)?
            {
                // Folding a list display can retain its leading literal before
                // the tuple loaded by LIST_EXTEND. The display restores that slot.
                self.used_constants.insert(0);
                operand = None;
            }
            if instruction.op_name == "LOAD_SMALL_INT"
                && operand.is_some_and(|earlier| integer(earlier) == integer(value))
            {
                // A direct small-int load can account for the retained slot
                // itself, with no arithmetic fold needed.
                self.used_constants.insert(0);
                operand = None;
                continue;
            }
            let delayed_slot = instruction
                .op_arg
                .filter(|_| instruction.op_name == "LOAD_CONST")
                .and_then(|arg| usize::try_from(arg).ok())
                .filter(|&slot| {
                    prior_loads
                        .get(slot)
                        .copied()
                        .flatten()
                        .is_some_and(|prior| prior > position)
                });
            if let Some(folded) = operand
                .and_then(|operand| fold_with_operand(operand, value))
                .filter(|folded| delayed_slot.is_none() || is_delayed_fold(folded))
            {
                budget.expression(&folded)?;
                self.folded_constants.insert(position, folded);
                self.used_constants.insert(0);
                operand = None;
            } else if let Some(slot) = delayed_slot {
                let compound = match value {
                    Value::String(text) => delayed_string_fold(
                        text,
                        slot,
                        position,
                        first_loads,
                        literal_slots.get_or_insert_with(index_literals),
                    ),
                    Value::Tuple(items) => {
                        delayed_tuple_fold(items, slot, position, code, first_loads)?
                    }
                    _ => None,
                };
                if let Some(folded) = compound.or_else(|| delayed_fold(value)) {
                    budget.expression(&folded)?;
                    self.folded_constants.insert(position, folded);
                }
            } else if integer(value) == Some(2)
                && let Some((&slot, &before)) = delayed_true.first_key_value()
                && position < before
            {
                delayed_true.remove(&slot);
                let folded = fold(Value::Bool(true), "+", Value::Bool(true));
                budget.expression(&folded)?;
                self.folded_constants.insert(position, folded);
            }
        }
        for (slot, before) in delayed_true {
            let after = prior_loads
                .get(slot)
                .copied()
                .flatten()
                .map_or(0, |position| position + 1);
            if after < before
                && let Some((_, expression)) =
                    self.folded_constants.range_mut(after..before).next_back()
            {
                // A folded conditional test can reserve True before an arithmetic result.
                let folded =
                    combine_bool("and", constant(Some(Value::Bool(true))), expression.clone());
                budget.expression(&folded)?;
                *expression = folded;
            }
        }
        Ok(())
    }

    fn order_set_members(
        &mut self,
        position: usize,
        set: &FrozenSetValue,
        slots: &BTreeMap<ConstantKey<'_>, usize>,
        budget: &mut AstBudget,
    ) -> DecodeResult<bool> {
        // 3.14+ records the source literals before folding the set. Retained
        // literals (including slot zero) can anchor the original member order.
        AstBudget::new().collection_items(set.items.len(), size_of::<(usize, &Option<Value>)>())?;
        let mut members: Vec<_> = set
            .items
            .iter()
            .map(|item| {
                let mut leading_value = item.as_ref();
                while let Some(Value::Tuple(items)) = leading_value {
                    let Some(first) = items.first() else { break };
                    leading_value = first.as_ref();
                }
                let slot = ConstantKey::for_literal(leading_value)
                    .and_then(|key| slots.get(&key).copied())
                    .unwrap_or(usize::MAX);
                (slot, item)
            })
            .collect();
        let has_first_literal = members.iter().any(|(slot, _)| *slot == 0);
        if !members.is_sorted_by_key(|(slot, _)| *slot) {
            budget.collection_items(1, size_of::<Expr>() + size_of::<Option<Value>>())?;
            for item in &set.items {
                budget.value(item.as_ref(), 1)?;
            }
            members.sort_by_key(|(slot, _)| *slot);
            let items = members.into_iter().map(|(_, item)| item.clone()).collect();
            self.folded_constants.insert(
                position,
                constant(Some(Value::FrozenSet(FrozenSetValue { items }))),
            );
        }
        Ok(has_first_literal)
    }

    pub(super) fn folded_constant(&self, position: usize) -> Option<Expr> {
        self.folded_constants.get(&position).cloned()
    }

    pub(super) fn is_implicit_empty_tuple(&self, position: usize, version: (u32, u32)) -> bool {
        version >= (3, 10)
            && self
                .explicit_empty_tuple_from
                .is_none_or(|first| position < first)
    }

    pub(super) fn is_packed_positional_tuple(&self, position: usize) -> bool {
        self.packed_positional_tuples.contains(&position)
    }
}

impl StructuralDecompiler<'_> {
    pub(super) fn restore_empty_generator(&self, body: &mut Vec<Stmt>) -> DecodeResult<()> {
        // The compiler can remove every yield while retaining the generator flag.
        if self
            .instrs
            .iter()
            .any(|ins| matches!(ins.op_code, Op::YIELD_VALUE | Op::LEGACY_YIELD_FROM))
        {
            return Err(fail("lost the body of a generator"));
        }
        let yield_statement = expression_statement(Expr::YieldExpr { value: None });
        let guard = if self.version < (3, 14) {
            Some(Value::Bool(false))
        } else {
            self.code
                .constants
                .iter()
                .flatten()
                .find(|&value| matches!(value, Value::Bool(false)) || integer(value) == Some(0))
                .cloned()
        };
        if let Some(guard) = guard {
            body.push(Stmt::IfStmt {
                condition: Box::new(constant(Some(guard))),
                then_body: vec![yield_statement],
                else_body: Vec::new(),
            });
        } else if self.code.constants.iter().any(Option::is_none) {
            body.push(Stmt::ReturnStmt {
                value: None,
                from_return_const: false,
            });
            body.push(yield_statement);
        } else {
            return Err(fail("unrecognized empty generator layout"));
        }
        Ok(())
    }

    pub(super) fn has_folded_annotation_guard(&self, index: usize) -> bool {
        let Some(first_load) = self.compiler_artifacts.folded_annotation_guard else {
            return false;
        };
        let Some(statement) = self
            .instrs
            .get(..=index)
            .and_then(|instrs| instrs.iter().rposition(|ins| ins.starts_line.is_some()))
        else {
            return false;
        };
        (statement..index).contains(&first_load)
            && statement.checked_sub(1).is_some_and(|previous| {
                matches!(self.op(previous), Some(Op::NOP | Op::SETUP_ANNOTATIONS))
                    && self
                        .instrs
                        .get(previous)
                        .is_some_and(|ins| ins.starts_line.is_some())
            })
    }

    pub(super) fn suite_order(
        &self,
        first: Range<usize>,
        second: Range<usize>,
    ) -> Option<Ordering> {
        let mut names = BTreeMap::new();
        let mut constants = BTreeMap::new();
        for (index, ins) in self
            .instrs
            .iter()
            .enumerate()
            .take(first.end.max(second.end))
        {
            if let Some(name) = name_operand(ins) {
                names.entry(name).or_insert(index);
            }
            if matches!(
                ins.op_name.as_str(),
                "LOAD_CONST" | "RETURN_CONST" | "KW_NAMES"
            ) && let Some(slot) = ins.op_arg.and_then(|arg| usize::try_from(arg).ok())
                && self.code.constants.get(slot).is_some_and(|value| {
                    // Before 3.14 a leading None can be reserved before codegen.
                    self.version >= (3, 14) || value.is_some()
                })
            {
                constants.entry(slot).or_insert(index);
            }
        }
        let name_slot = |suite: &Range<usize>| {
            self.code.names.iter().position(|name| {
                names
                    .get(name.as_str())
                    .is_some_and(|index| suite.contains(index))
            })
        };
        let constant_slot = |suite: &Range<usize>| {
            constants
                .iter()
                .find_map(|(&slot, index)| suite.contains(index).then_some(slot))
        };
        name_slot(&first)
            .zip(name_slot(&second))
            .or_else(|| constant_slot(&first).zip(constant_slot(&second)))
            .map(|(first, second)| first.cmp(&second))
    }

    pub(super) fn plan_dead_branches(&self) -> DecodeResult<BTreeMap<usize, Stmt>> {
        let mut first_uses = BTreeMap::new();
        let mut sites = Vec::new();
        for (index, ins) in self.instrs.iter().enumerate() {
            if let Some(name) = name_operand(ins) {
                first_uses.entry(name).or_insert(index);
            }
            if ins.starts_line.is_some()
                && (self.version < (3, 10)
                    || ins.op_code == Op::NOP
                    || self
                        .constant_return_end(index, self.instrs.len())
                        .is_some_and(|end| self.is_implicit_none_return(index..end)))
            {
                sites.push(index);
            }
        }
        let mut branches = BTreeMap::<_, DeadBranch>::new();
        let mut budget = AstBudget::new();
        // Missing names have to appear between their neighbors' first uses. Tie
        // each synthetic suite to an instruction so nested ranges can restore it.
        let mut first_name = 0;
        let mut earliest = 0;
        let uses = self
            .code
            .names
            .iter()
            .map(|name| first_uses.get(name.as_str()).copied())
            .chain(std::iter::once(Some(self.instrs.len())));
        for (i, next) in uses.enumerate() {
            let Some(next) = next else { continue };
            if let Some(names) = self.code.names.get(first_name..i).filter(|names| {
                !names.is_empty() && names.iter().all(|name| PythonEmitter::is_identifier(name))
            }) {
                if let Some(index) = dead_branch_site(&sites, earliest, next) {
                    for name in names {
                        budget.collection_items(
                            1,
                            size_of::<Stmt>() + size_of::<Expr>() + name.len(),
                        )?;
                    }
                    branches
                        .entry(index)
                        .or_default()
                        .names
                        .extend_from_slice(names);
                }
            }
            first_name = i + 1;
            earliest = earliest.max(next.saturating_add(1));
        }
        if matches!(self.version, (3, 10 | 11)) {
            self.restore_dead_branch_literals(&sites, &mut branches, &mut budget)?;
        }
        Ok(branches
            .into_iter()
            .map(|(index, branch)| (index, branch.statement()))
            .collect())
    }

    fn restore_dead_branch_literals(
        &self,
        sites: &[usize],
        branches: &mut BTreeMap<usize, DeadBranch>,
        budget: &mut AstBudget,
    ) -> DecodeResult<()> {
        // 3.10 and 3.11 keep discarded literals in their compile-time order. A
        // single False slot can be shared by unrelated suites and by live code.
        let constants = &self.code.constants;
        let Some(guard) = constants
            .iter()
            .position(|value| matches!(value, Some(Value::Bool(false))))
        else {
            return Ok(());
        };
        let mut first_uses = vec![None; constants.len()];
        for (index, ins) in self.instrs.iter().enumerate() {
            if !matches!(
                ins.op_name.as_str(),
                "LOAD_CONST" | "RETURN_CONST" | "KW_NAMES"
            ) {
                continue;
            }
            let Some(slot) = ins.op_arg.and_then(|arg| usize::try_from(arg).ok()) else {
                continue;
            };
            if let Some(first) = first_uses.get_mut(slot) {
                first.get_or_insert(index);
            }
        }
        let mut earliest = 0;
        let mut start = 0;
        for (slot, next) in first_uses
            .into_iter()
            .chain([Some(self.instrs.len())])
            .enumerate()
        {
            let Some(next) = next else { continue };
            let first = start.max(guard);
            if let Some(values) = constants.get(first..slot).filter(|values| {
                !values.is_empty()
                    && values
                        .iter()
                        .all(|value| value.as_ref().is_some_and(preservable))
                    && (first..slot)
                        .all(|slot| !self.compiler_artifacts.used_constants.contains(&slot))
            }) {
                let site = dead_branch_site(sites, earliest, next).or_else(|| {
                    // A folded conditional expression keeps the dead arm's
                    // constants without leaving a NOP before the live arm.
                    (start <= guard && earliest <= next)
                        .then(|| self.instrs.get(earliest..=next))
                        .flatten()
                        .and_then(|instructions| {
                            instructions
                                .iter()
                                .rposition(|ins| ins.starts_line.is_some())
                        })
                        .map(|offset| earliest + offset)
                        .filter(|&site| {
                            self.instrs.get(site).is_some_and(|ins| !ins.is_jump_target)
                        })
                });
                if let Some(index) = site {
                    let branch = branches.entry(index).or_default();
                    for value in values
                        .iter()
                        .filter(|value| !matches!(value, Some(Value::Bool(false))))
                    {
                        budget.collection_items(1, size_of::<Stmt>() + 2 * size_of::<Expr>())?;
                        budget.value(value.as_ref(), 0)?;
                        branch.literals.push(value.clone());
                    }
                }
            }
            start = slot + 1;
            // A function's slot zero can contain None loaded at its implicit return.
            if constants.get(slot).is_some_and(Option::is_some) {
                earliest = earliest.max(next + 1);
            }
        }
        Ok(())
    }

    pub(super) fn discarded_finally_literal(&mut self) -> DecodeResult<Option<Expr>> {
        if self.code.name == "<module>" || !(self.version == (3, 9) || self.version >= (3, 14)) {
            return Ok(None);
        }
        // These compilers can retain an unreferenced literal when a finally exit
        // removes the return that would have loaded it. Only use an unambiguous literal.
        let mut candidate = None;
        for (index, value) in self.code.constants.iter().enumerate() {
            let Some(value) = value.as_ref().filter(|value| preservable(value)) else {
                continue;
            };
            if self.compiler_artifacts.used_constants.contains(&index) {
                continue;
            }
            let mut loaded = false;
            for ins in self
                .instrs
                .iter()
                .filter(|ins| ins.op_name == "LOAD_SMALL_INT")
            {
                if BytecodeComparer::values_equal(Some(value), ins.arg_val.as_ref(), 0)? {
                    loaded = true;
                    break;
                }
            }
            if !loaded && candidate.replace((index, value)).is_some() {
                return Ok(None);
            }
        }
        Ok(candidate.map(|(index, value)| {
            self.compiler_artifacts.used_constants.insert(index);
            constant(Some(value.clone()))
        }))
    }

    pub(super) fn synthesize_dead_else(
        &self,
        body: &[Stmt],
        handlers: &[ExceptClause],
    ) -> DecodeResult<Vec<Stmt>> {
        let var_index = |handler: &ExceptClause| {
            let name = handler
                .variable_name
                .as_deref()
                .filter(|name| !name.is_empty())?;
            self.code.var_names.iter().position(|var| var == name)
        };
        if matches!(
            body.last(),
            Some(Stmt::RaiseStmt { .. } | Stmt::ReturnStmt { .. })
        ) {
            if let Some(first_handler_var) = handlers.iter().filter_map(var_index).min() {
                let mut assigned = BTreeSet::new();
                for handler in handlers {
                    collect_assigned_names(&handler.body, &mut assigned, false, 0);
                }
                let mut budget = AstBudget::new();
                let assignments = self
                    .code
                    .var_names
                    .iter()
                    .take(first_handler_var)
                    .filter(|var| assigned.contains(var.as_str()))
                    .map(|var| {
                        budget.collection_items(
                            1,
                            size_of::<Stmt>() + 2 * size_of::<Expr>() + var.len(),
                        )?;
                        Ok(dead_assignment(var))
                    })
                    .collect::<DecodeResult<Vec<_>>>()?;
                if !assignments.is_empty() {
                    return Ok(assignments);
                }
            }
        } else if !matches!(body.last(), Some(Stmt::BreakStmt | Stmt::ContinueStmt)) {
            return Ok(vec![]);
        }
        for handler in handlers {
            let Some(index) = var_index(handler) else {
                continue;
            };
            let mut assigned = BTreeSet::new();
            collect_assigned_names(&handler.body, &mut assigned, true, 0);
            if let Some(var) = self
                .code
                .var_names
                .iter()
                .take(index)
                .find(|var| assigned.contains(var.as_str()))
            {
                return Ok(vec![dead_assignment(var)]);
            }
        }
        Ok(vec![])
    }

    pub(super) fn dead_except_else(
        &self,
        protected: Range<usize>,
        dispatch: Range<usize>,
    ) -> DecodeResult<Vec<Stmt>> {
        if self.version != (3, 11) {
            return Ok(Vec::new());
        }
        // Code generation visits a try's else suite before its handlers.
        // A terminating body can leave its constants between those suites.
        let slots = |range: Range<usize>| {
            range.filter_map(|index| {
                let ins = self.instrs.get(index)?;
                (ins.op_code == Op::LOAD_CONST)
                    .then(|| usize::try_from(ins.op_arg?).ok())
                    .flatten()
            })
        };
        let Some((first, last)) = slots(protected).max().zip(slots(dispatch).next()) else {
            return Ok(Vec::new());
        };
        let Some(values) = self.code.constants.get(first + 1..last) else {
            return Ok(Vec::new());
        };
        if values.is_empty()
            || (first + 1..last).any(|slot| self.compiler_artifacts.used_constants.contains(&slot))
            || !values
                .iter()
                .all(|value| value.as_ref().is_some_and(preservable))
        {
            return Ok(Vec::new());
        }
        let mut budget = AstBudget::new();
        let mut elements = Vec::new();
        for value in values {
            budget.collection_items(1, size_of::<Expr>())?;
            budget.value(value.as_ref(), 0)?;
            elements.push(constant(value.clone()));
        }
        Ok(vec![expression_statement(Expr::ListExpr { elements })])
    }

    pub(super) fn append_unused_name_references(
        &self,
        statements: &mut Vec<Stmt>,
        budget: &mut AstBudget,
    ) -> DecodeResult<()> {
        if !always_terminates(statements, 0) {
            return Ok(());
        }
        let used: BTreeSet<_> = self
            .instrs
            .iter()
            .filter_map(|ins| match ins.arg_val.as_ref() {
                Some(Value::String(value)) => Some(value.as_str()),
                _ => None,
            })
            .collect();
        for value in &self.code.names {
            if !value.is_empty() && !used.contains(value.as_str()) {
                budget.collection_items(1, size_of::<Stmt>() + size_of::<Expr>() + value.len())?;
                statements.push(expression_statement(name(value)));
            }
        }
        Ok(())
    }

    pub(super) fn append_unreachable_literals(
        &self,
        statements: &mut Vec<Stmt>,
        budget: &mut AstBudget,
    ) -> DecodeResult<()> {
        if self.version >= (3, 10)
            || matches!(self.code.name.as_str(), "<module>" | "<lambda>")
            || self.is_class_body()
            || !always_terminates(statements, 0)
        {
            return Ok(());
        }
        // The old peephole optimizer removes unreachable returns after code
        // generation. Their trailing literals are still in co_consts.
        let first = self
            .compiler_artifacts
            .used_constants
            .last()
            .map_or(0, |i| i + 1);
        for value in self.code.constants.iter().skip(first).flatten() {
            if preservable(value) {
                budget.collection_items(1, size_of::<Stmt>() + size_of::<Expr>())?;
                budget.value(Some(value), 0)?;
                statements.push(return_stmt(constant(Some(value.clone())), false));
            }
        }
        Ok(())
    }

    pub(super) fn preserve_unreachable_else(
        &self,
        statements: &mut [Stmt],
        budget: &mut AstBudget,
    ) -> DecodeResult<()> {
        let mut unused_constants =
            self.code
                .constants
                .iter()
                .enumerate()
                .filter_map(|(index, value)| {
                    value.as_ref().filter(|value| {
                        !self.compiler_artifacts.used_constants.contains(&index)
                            && preservable(value)
                    })
                });
        let used = self.used_names();
        AstBudget::new().collection_items(self.code.names.len(), size_of::<&String>())?;
        let unused_names: Vec<_> = self
            .code
            .names
            .iter()
            .filter(|name| !used.contains(name.as_str()) && PythonEmitter::is_identifier(name))
            .collect();
        let callee = unused_names.first().copied().or_else(|| {
            self.code
                .names
                .iter()
                .chain(&self.code.var_names)
                .find(|name| PythonEmitter::is_identifier(name))
        });
        if let Some(callee) = callee {
            preserve_else(
                statements,
                &unused_names,
                &mut unused_constants,
                callee,
                matches!(self.version, (3, 10 | 11)),
                0,
                budget,
            )?;
        }
        Ok(())
    }

    fn used_names(&self) -> BTreeSet<&str> {
        self.instrs
            .iter()
            .flat_map(|instruction| {
                let value = match instruction.arg_val.as_ref() {
                    Some(Value::String(value)) => Some(value.as_str()),
                    _ => None,
                };
                [
                    value,
                    instruction
                        .arg_repr
                        .as_deref()
                        .map(|text| strip_null(text).0),
                ]
                .into_iter()
                .flatten()
            })
            .collect()
    }
}

fn dead_branch_site(sites: &[usize], earliest: usize, latest: usize) -> Option<usize> {
    let index = sites.partition_point(|&index| index < earliest);
    sites.get(index).copied().filter(|&index| index <= latest)
}

fn name_operand(instruction: &PythonInstruction) -> Option<&str> {
    if !matches!(
        instruction.op_code,
        Op::LOAD_NAME
            | Op::STORE_NAME
            | Op::DELETE_NAME
            | Op::LOAD_GLOBAL
            | Op::STORE_GLOBAL
            | Op::DELETE_GLOBAL
            | Op::LOAD_ATTR
            | Op::STORE_ATTR
            | Op::DELETE_ATTR
            | Op::LOAD_SUPER_ATTR
            | Op::LOAD_FROM_DICT_OR_GLOBALS
            | Op::IMPORT_NAME
            | Op::IMPORT_FROM
    ) {
        return None;
    }
    match instruction.arg_val.as_ref() {
        Some(Value::String(value)) => Some(value),
        _ => None,
    }
}

fn dead_assignment(target: &str) -> Stmt {
    Stmt::AssignStmt {
        targets: vec![name(target)],
        value: Box::new(constant(None)),
    }
}

fn collect_assigned_names<'a>(
    statements: &'a [Stmt],
    names: &mut BTreeSet<&'a str>,
    simple: bool,
    depth: usize,
) {
    if depth >= MAX_DEPTH {
        return;
    }
    let visit =
        |body, names: &mut BTreeSet<_>| collect_assigned_names(body, names, simple, depth + 1);
    let target =
        |expr, names: &mut BTreeSet<_>| collect_target_names(expr, names, simple, depth + 1);
    for statement in statements {
        match statement {
            Stmt::AssignStmt { targets, .. } => {
                for expr in targets {
                    target(expr, names);
                }
            }
            Stmt::AugAssignStmt { target: expr, .. } => target(expr, names),
            Stmt::ForStmt {
                target: expr,
                body,
                else_body,
                ..
            } => {
                target(expr, names);
                if !simple {
                    visit(body, names);
                    visit(else_body, names);
                }
            }
            Stmt::WhileStmt {
                body, else_body, ..
            }
            | Stmt::IfStmt {
                then_body: body,
                else_body,
                ..
            } => {
                visit(body, names);
                visit(else_body, names);
            }
            Stmt::TryStmt {
                body,
                handlers,
                else_body,
                finally_body,
            } => {
                visit(body, names);
                for handler in handlers {
                    visit(&handler.body, names);
                }
                visit(else_body, names);
                if let Some(body) = finally_body {
                    visit(body, names);
                }
            }
            Stmt::WithStmt { items, body, .. } => {
                if !simple {
                    for expr in items.iter().filter_map(|item| item.optional_vars.as_ref()) {
                        target(expr, names);
                    }
                }
                visit(body, names);
            }
            Stmt::MatchStmt { cases, .. } if !simple => {
                for case in cases {
                    visit(&case.body, names);
                }
            }
            _ => {}
        }
    }
}

fn collect_target_names<'a>(
    expr: &'a Expr,
    names: &mut BTreeSet<&'a str>,
    simple: bool,
    depth: usize,
) {
    if depth >= MAX_DEPTH {
        return;
    }
    match expr {
        Expr::NameExpr { name } if !name.is_empty() => {
            names.insert(name);
        }
        Expr::TupleExpr { elements } | Expr::ListExpr { elements } if !simple => {
            for expr in elements {
                collect_target_names(expr, names, simple, depth + 1);
            }
        }
        Expr::StarredExpr { value } if !simple => {
            collect_target_names(value, names, simple, depth + 1);
        }
        _ => {}
    }
}

fn preserve_else<'a>(
    statements: &mut [Stmt],
    names: &[&String],
    constants: &mut impl Iterator<Item = &'a Value>,
    callee: &str,
    is_310_or_311: bool,
    depth: usize,
    budget: &mut AstBudget,
) -> DecodeResult<()> {
    if depth >= MAX_DEPTH {
        return Ok(());
    }
    for stmt in statements {
        let mut visit = |body: &mut [Stmt]| {
            preserve_else(
                body,
                names,
                constants,
                callee,
                is_310_or_311,
                depth + 1,
                budget,
            )
        };
        match stmt {
            Stmt::TryStmt {
                body,
                handlers,
                else_body,
                finally_body,
            } => {
                for handler in handlers.iter_mut() {
                    visit(&mut handler.body)?;
                }
                visit(else_body)?;
                if let Some(finally_body) = finally_body {
                    visit(finally_body)?;
                    let star = handlers.iter().any(|handler| handler.is_star);
                    if (star || is_310_or_311)
                        && else_body.is_empty()
                        && !handlers.is_empty()
                        && matches!(
                            body.last(),
                            Some(
                                Stmt::RaiseStmt { .. }
                                    | Stmt::ReturnStmt { .. }
                                    | Stmt::BreakStmt
                                    | Stmt::ContinueStmt
                            )
                        )
                    {
                        if star {
                            for value in names {
                                budget.collection_items(
                                    1,
                                    size_of::<Stmt>() + size_of::<Expr>() + value.len(),
                                )?;
                                else_body.push(expression_statement(name(value.as_str())));
                            }
                        }
                        if has_call_with_constant(finally_body, 0) {
                            if let Some(value) = constants.next() {
                                budget.collection_items(
                                    1,
                                    size_of::<Stmt>() + 3 * size_of::<Expr>() + callee.len(),
                                )?;
                                budget.value(Some(value), 0)?;
                                else_body.push(expression_statement(call(
                                    name(callee),
                                    vec![constant(Some(value.clone()))],
                                    vec![],
                                )));
                            }
                        }
                    }
                }
                preserve_else(
                    body,
                    names,
                    constants,
                    callee,
                    is_310_or_311,
                    depth + 1,
                    budget,
                )?;
            }
            Stmt::WithStmt { body, .. } => visit(body)?,
            Stmt::ForStmt {
                body, else_body, ..
            }
            | Stmt::WhileStmt {
                body, else_body, ..
            }
            | Stmt::IfStmt {
                then_body: body,
                else_body,
                ..
            } => {
                visit(body)?;
                visit(else_body)?;
            }
            _ => {}
        }
    }
    Ok(())
}

fn always_terminates(statements: &[Stmt], depth: usize) -> bool {
    if depth >= MAX_DEPTH {
        return false;
    }
    match statements.last() {
        Some(Stmt::ReturnStmt { .. } | Stmt::RaiseStmt { .. }) => true,
        Some(Stmt::TryStmt {
            body,
            handlers,
            else_body,
            finally_body,
        }) => {
            finally_body
                .as_deref()
                .is_some_and(|body| always_terminates(body, depth + 1))
                || ((always_terminates(body, depth + 1) || always_terminates(else_body, depth + 1))
                    && handlers.iter().all(|handler| {
                        !handler.is_star && always_terminates(&handler.body, depth + 1)
                    }))
        }
        Some(Stmt::IfStmt {
            then_body,
            else_body,
            ..
        }) => always_terminates(then_body, depth + 1) && always_terminates(else_body, depth + 1),
        _ => false,
    }
}

fn has_call_with_constant(stmts: &[Stmt], depth: usize) -> bool {
    if depth >= MAX_DEPTH {
        return false;
    }
    let nested = |stmts: &[Stmt]| has_call_with_constant(stmts, depth + 1);
    let expr = |expr: &Expr| call_with_constant(expr, depth + 1);
    stmts.iter().any(|statement| match statement {
        Stmt::ExprStmt { expression } => expr(expression),
        Stmt::AssignStmt { targets, value } => expr(value) || targets.iter().any(expr),
        Stmt::AugAssignStmt { target, value, .. } => expr(value) || expr(target),
        Stmt::ReturnStmt { value, .. } => value.as_deref().is_some_and(expr),
        Stmt::IfStmt {
            then_body,
            else_body,
            ..
        }
        | Stmt::ForStmt {
            body: then_body,
            else_body,
            ..
        }
        | Stmt::WhileStmt {
            body: then_body,
            else_body,
            ..
        } => nested(then_body) || nested(else_body),
        Stmt::WithStmt { items, body, .. } => {
            nested(body) || items.iter().any(|item| expr(&item.context_expr))
        }
        Stmt::TryStmt {
            body,
            handlers,
            else_body,
            finally_body,
        } => {
            nested(body)
                || nested(else_body)
                || handlers.iter().any(|handler| nested(&handler.body))
                || finally_body.as_deref().is_some_and(nested)
        }
        _ => false,
    })
}

fn call_with_constant(expr: &Expr, depth: usize) -> bool {
    if depth >= MAX_DEPTH {
        return false;
    }
    let nested = |expr: &Expr| call_with_constant(expr, depth + 1);
    let is_constant = |expr: &Expr| matches!(expr, Expr::ConstantExpr { .. });
    match expr {
        Expr::CallExpr {
            function,
            arguments,
            keyword_arguments,
            keyword_sequence,
        } => {
            arguments.iter().any(is_constant)
                || keyword_arguments
                    .iter()
                    .any(|(_, value)| is_constant(value))
                || keyword_sequence
                    .iter()
                    .flatten()
                    .any(|(name, value)| name.is_some() && is_constant(value))
                || nested(function)
                || arguments.iter().any(nested)
        }
        Expr::BinaryExpr { left, right, .. }
        | Expr::SubscriptExpr {
            target: left,
            index: right,
        } => nested(left) || nested(right),
        Expr::UnaryExpr { operand, .. }
        | Expr::AttributeExpr {
            target: operand, ..
        } => nested(operand),
        Expr::TupleExpr { elements } | Expr::ListExpr { elements } => elements.iter().any(nested),
        Expr::DictExpr { entries } => entries
            .iter()
            .any(|(key, value)| key.as_ref().is_some_and(nested) || nested(value)),
        _ => false,
    }
}

fn expression_statement(expression: Expr) -> Stmt {
    Stmt::ExprStmt {
        expression: Box::new(expression),
    }
}

fn is_generated(value: &Value) -> bool {
    match value {
        // Individual slice constants are entered in code generation order.
        Value::Code(_) => true,
        Value::Tuple(values) | Value::Set(values) => values
            .iter()
            .any(|value| matches!(value, Some(Value::Slice(_)))),
        _ => false,
    }
}

fn preservable(value: &Value) -> bool {
    matches!(
        value,
        Value::String(_)
            | Value::SurrogateString(_)
            | Value::Bool(_)
            | Value::Integer(_)
            | Value::Long(_)
            | Value::BigInteger(_)
            | Value::Float(_)
            | Value::Complex { .. }
    )
}

fn positive_folds(value: &Value) -> bool {
    matches!(
        value,
        Value::Bool(_)
            | Value::Integer(_)
            | Value::Long(_)
            | Value::BigInteger(_)
            | Value::Float(_)
            | Value::Complex { .. }
    )
}

fn integer(value: &Value) -> Option<i128> {
    match value {
        Value::Integer(value) => Some(i128::from(*value)),
        Value::Long(value) => Some(i128::from(*value)),
        Value::BigInteger(value) => value.parse().ok(),
        _ => None,
    }
}

fn integer_value(value: i128) -> Value {
    i64::try_from(value).map_or_else(|_| Value::BigInteger(value.to_string()), Value::Long)
}

fn fold(a: Value, op: &str, b: Value) -> Expr {
    binary(constant(Some(a)), op, constant(Some(b)))
}

fn power_exponent(value: u128, base: u128) -> Option<u32> {
    if value <= 1 || base < 2 {
        return None;
    }
    let mut power = base;
    // CPython's integer power folder bounds the estimated result by its bit width.
    for exponent in 2..=128 / bit_length(base) {
        power = power.checked_mul(base)?;
        if power >= value {
            return (power == value).then_some(exponent);
        }
    }
    None
}

fn bit_length(value: u128) -> u32 {
    u128::BITS - value.leading_zeros()
}

fn positive_integer(value: &Value) -> Option<u128> {
    match value {
        Value::BigInteger(text) => text.parse().ok(),
        _ => u128::try_from(integer(value)?).ok(),
    }
}

fn integer_fold(operand: &Value, value: &Value) -> Option<Expr> {
    if let Some(target) = positive_integer(value) {
        if integer(operand) == Some(1) && target.is_power_of_two() {
            return Some(fold(
                operand.clone(),
                "<<",
                Value::Long(i64::from(target.trailing_zeros())),
            ));
        }
        if let Some(exponent) =
            positive_integer(operand).and_then(|base| power_exponent(target, base))
        {
            return Some(fold(
                operand.clone(),
                "**",
                Value::Long(i64::from(exponent)),
            ));
        }
    }
    if let Some((base, target)) = integer(operand).zip(integer(value)) {
        if let Some(divisor) = target.checked_div(base).filter(|divisor| {
            target.checked_rem(base) == Some(0)
                && bit_length(base.unsigned_abs()) + bit_length(divisor.unsigned_abs()) <= 128
        }) {
            return Some(fold(operand.clone(), "*", integer_value(divisor)));
        }
    }
    Some(fold(
        operand.clone(),
        "+",
        integer_difference(value, operand)?,
    ))
}

fn integer_decimal(value: &Value) -> Option<Cow<'_, str>> {
    match value {
        Value::Integer(value) => Some(Cow::Owned(value.to_string())),
        Value::Long(value) => Some(Cow::Owned(value.to_string())),
        Value::BigInteger(value) => Some(Cow::Borrowed(value)),
        _ => None,
    }
}

fn integer_difference(left: &Value, right: &Value) -> Option<Value> {
    if let Some(difference) = integer(left)
        .zip(integer(right))
        .and_then(|(left, right)| left.checked_sub(right))
    {
        return Some(integer_value(difference));
    }
    let left = integer_decimal(left)?;
    let right = integer_decimal(right)?;
    let (mut left, mut left_negative) = decimal_magnitude(&left)?;
    let (mut right, right_negative) = decimal_magnitude(&right)?;
    let add = left_negative != right_negative;
    if left
        .len()
        .cmp(&right.len())
        .then_with(|| left.cmp(right))
        .is_lt()
    {
        std::mem::swap(&mut left, &mut right);
        left_negative ^= !add;
    }
    let capacity = left.len().checked_add(2)?;
    AstBudget::new()
        .collection_items(capacity, size_of::<u8>())
        .ok()?;
    let mut digits = Vec::with_capacity(capacity);
    let mut carry = 0;
    let mut right = right.bytes().rev();
    for digit in left.bytes().rev() {
        let x = i32::from(digit - b'0');
        let y = i32::from(right.next().map_or(0, |digit| digit - b'0'));
        let sum = x + if add { y } else { -y } + carry;
        carry = sum.div_euclid(10);
        digits.push(b'0' + u8::try_from(sum.rem_euclid(10)).ok()?);
    }
    if carry == 1 {
        digits.push(b'1');
    }
    while digits.last() == Some(&b'0') {
        digits.pop();
    }
    if digits.is_empty() {
        return Some(Value::Long(0));
    }
    if left_negative {
        digits.push(b'-');
    }
    digits.reverse();
    let decimal = String::from_utf8(digits).ok()?;
    Some(
        decimal
            .parse()
            .map_or_else(|_| Value::BigInteger(decimal), Value::Long),
    )
}

fn decimal_magnitude(decimal: &str) -> Option<(&str, bool)> {
    let negative = decimal.starts_with('-');
    let digits = decimal.strip_prefix('-').unwrap_or(decimal);
    (!digits.is_empty() && digits.bytes().all(|digit| digit.is_ascii_digit()))
        .then_some((digits.trim_start_matches('0'), negative))
}

fn fold_with_operand(operand: &Value, value: &Value) -> Option<Expr> {
    match (operand, value) {
        (Value::String(operand), Value::String(value))
            if !operand.is_empty() && value.len() > operand.len() =>
        {
            let chunks = value.as_bytes().chunks(operand.len());
            let count = i64::try_from(chunks.len()).ok()?;
            chunks
                .clone()
                .all(|chunk| chunk == operand.as_bytes())
                .then(|| fold(Value::String(operand.clone()), "*", Value::Long(count)))
        }
        (Value::Bool(true), _) if integer(value) == Some(2) => {
            Some(fold(operand.clone(), "+", operand.clone()))
        }
        (
            Value::Bool(true),
            Value::Integer(_)
            | Value::Long(_)
            | Value::BigInteger(_)
            | Value::Float(_)
            | Value::Complex { .. },
        )
        | (Value::Bool(false), _)
            if matches!(operand, Value::Bool(true)) || integer(value) == Some(0) =>
        {
            Some(fold(operand.clone(), "*", value.clone()))
        }
        (_, Value::Float(target)) => {
            let numeric = match operand {
                Value::Float(value) => *value,
                Value::Integer(value) => f64::from(*value),
                Value::Long(_) | Value::BigInteger(_) => operand.to_string().parse().ok()?,
                _ => return None,
            };
            float_fold(operand, numeric, *target)
        }
        (_, Value::Complex { real, imag }) => complex_fold(operand, *real, *imag),
        _ => integer_fold(operand, value),
    }
}

fn float_fold(operand: &Value, source: f64, target: f64) -> Option<Expr> {
    if source.is_finite() && target.is_finite() && source != 0.0 {
        let scaled = target / source;
        if (source * scaled).to_bits() == target.to_bits() {
            return Some(fold(operand.clone(), "*", Value::Float(scaled)));
        }
        return Some(binary(
            fold(operand.clone(), "/", Value::Float(source)),
            "*",
            constant(Some(Value::Float(target))),
        ));
    }
    let delta = target - source;
    if delta.is_finite() && (source + delta).to_bits() == target.to_bits() {
        return Some(fold(operand.clone(), "+", Value::Float(delta)));
    }
    let reverse = source - target;
    (reverse.is_finite() && (source - reverse).to_bits() == target.to_bits())
        .then(|| fold(operand.clone(), "-", Value::Float(reverse)))
}

fn complex_fold(operand: &Value, real: f64, imag: f64) -> Option<Expr> {
    let (ar, ai) = match operand {
        Value::Complex { real, imag } => (*real, *imag),
        Value::Integer(_) | Value::Long(_) | Value::BigInteger(_) => {
            (operand.to_string().parse().ok()?, 0.0)
        }
        _ => return None,
    };
    let denominator = ar * ar + ai * ai;
    if denominator.is_finite() && denominator > 0.0 {
        let br = (real * ar + imag * ai) / denominator;
        let bi = (imag * ar - real * ai) / denominator;
        if (ar * br - ai * bi).to_bits() == real.to_bits()
            && (ar * bi + ai * br).to_bits() == imag.to_bits()
        {
            return Some(fold(
                operand.clone(),
                "*",
                Value::Complex { real: br, imag: bi },
            ));
        }
    }
    let br = real - ar;
    let bi = imag - ai;
    if (ar + br).to_bits() == real.to_bits() && (ai + bi).to_bits() == imag.to_bits() {
        return Some(fold(
            operand.clone(),
            "+",
            Value::Complex { real: br, imag: bi },
        ));
    }
    let br = ar - real;
    let bi = ai - imag;
    ((ar - br).to_bits() == real.to_bits() && (ai - bi).to_bits() == imag.to_bits())
        .then(|| fold(operand.clone(), "-", Value::Complex { real: br, imag: bi }))
}

fn is_delayed_fold(expr: &Expr) -> bool {
    let Expr::BinaryExpr { left, op, right } = expr else {
        return false;
    };
    match op.as_str() {
        "<<" | "**" => true,
        "+" | "-" => !numeric_eq(left, 0) && !numeric_eq(right, 0),
        "*" => [left, right]
            .iter()
            .all(|operand| !numeric_eq(operand, 0) && !numeric_eq(operand, 1)),
        "/" => !numeric_eq(right, 0) && !numeric_eq(right, 1),
        _ => false,
    }
}

fn numeric_eq(expression: &Expr, expected: i32) -> bool {
    let Expr::ConstantExpr { value: Some(value) } = expression else {
        return false;
    };
    let near = |value: f64| (value - f64::from(expected)) == 0.0;
    match value {
        Value::Float(value) => near(*value),
        Value::Complex { real, imag } => near(*real) && *imag == 0.0,
        _ => integer(value) == Some(i128::from(expected)),
    }
}

fn delayed_string_fold(
    text: &str,
    slot: usize,
    position: usize,
    first_loads: &[Option<usize>],
    slots: &BTreeMap<ConstantKey<'_>, usize>,
) -> Option<Expr> {
    if text.len() > 4096 {
        return None;
    }
    let earlier = |part| {
        slots
            .get(&ConstantKey::String(part))
            .copied()
            .filter(|&operand| {
                operand < slot
                    && first_loads
                        .get(operand)
                        .copied()
                        .flatten()
                        .is_some_and(|first| first > position)
            })
    };
    // The final result can follow its constituent strings in the pool even
    // when no instruction loads those strings until much later.
    text.char_indices().skip(1).find_map(|(length, _)| {
        let (left, right) = text.split_at_checked(length)?;
        let right_slot = earlier(right)?;
        let (unit, repeats) = repeated_string(left).unwrap_or((left, 1));
        let left_slot = earlier(unit)?;
        if left_slot.checked_add(1) != Some(right_slot) {
            return None;
        }
        let left = if repeats > 1 {
            fold(Value::String(unit.to_owned()), "*", Value::Long(repeats))
        } else {
            constant(Some(Value::String(unit.to_owned())))
        };
        Some(binary(
            left,
            "+",
            constant(Some(Value::String(right.to_owned()))),
        ))
    })
}

fn delayed_tuple_fold(
    items: &[Option<Value>],
    slot: usize,
    position: usize,
    code: &PythonCodeObject,
    first_loads: &[Option<usize>],
) -> DecodeResult<Option<Expr>> {
    let Some(previous) = slot.checked_sub(1).filter(|&previous| {
        first_loads
            .get(previous)
            .copied()
            .flatten()
            .is_some_and(|first| first > position)
    }) else {
        return Ok(None);
    };
    let Some(Some(Value::Tuple(prefix))) = code.constants.get(previous) else {
        return Ok(None);
    };
    if prefix.is_empty() || prefix.len() >= items.len() || items.len() > 256 {
        return Ok(None);
    }
    for (left, right) in prefix.iter().zip(items) {
        if !BytecodeComparer::values_equal(left.as_ref(), right.as_ref(), 0)? {
            return Ok(None);
        }
    }
    let Some(rest) = items.get(prefix.len()..) else {
        return Ok(None);
    };
    Ok(Some(fold(
        Value::Tuple(prefix.clone()),
        "+",
        Value::Tuple(rest.to_vec()),
    )))
}

fn repeated_string(text: &str) -> Option<(&str, i64)> {
    // Repeat only within CPython's folding limit.
    if text.len() > 4096 {
        return None;
    }
    for (length, _) in text
        .char_indices()
        .skip(1)
        .take_while(|&(i, _)| i <= text.len() / 2)
    {
        if text.len() % length != 0 {
            continue;
        }
        let unit = text.get(..length)?;
        if text
            .as_bytes()
            .chunks_exact(length)
            .all(|part| part == unit.as_bytes())
        {
            return Some((unit, i64::try_from(text.len() / length).ok()?));
        }
    }
    None
}

fn delayed_fold(value: &Value) -> Option<Expr> {
    const FACTORS: [f64; 10] = [3.0, 2.0, 4.0, 0.5, 5.0, 7.0, 10.0, 0.25, 1.5, 2.5];

    if let Value::String(text) = value {
        let (unit, count) = repeated_string(text)?;
        return Some(fold(
            Value::String(unit.to_owned()),
            "*",
            Value::Long(count),
        ));
    }
    if matches!(
        value,
        Value::Integer(_) | Value::Long(_) | Value::BigInteger(_)
    ) {
        if positive_integer(value).is_some_and(|target| target >= 256 && target.is_power_of_two()) {
            return integer_fold(&Value::Integer(1), value);
        }
        if integer(value).is_some_and(|value| value.unsigned_abs() < 1_000_000_000) {
            return None;
        }
        if let Some(target) = positive_integer(value) {
            for base in (2..=10).rev() {
                if let Some(exponent) = power_exponent(target, base) {
                    return Some(fold(
                        Value::Long(i64::try_from(base).ok()?),
                        "**",
                        Value::Long(i64::from(exponent)),
                    ));
                }
            }
        }
        return Some(fold(
            Value::Integer(1),
            "+",
            integer_difference(value, &Value::Integer(1))?,
        ));
    }
    let Value::Float(value) = value else {
        return None;
    };
    if !value.is_finite() {
        return None;
    }
    for factor in FACTORS {
        let dividend = value * factor;
        if dividend.is_finite() && (dividend / factor).to_bits() == value.to_bits() {
            return Some(fold(Value::Float(dividend), "/", Value::Float(factor)));
        }
    }
    for factor in FACTORS {
        let other = value / factor;
        if other.is_finite()
            && (other - 1.0) != 0.0
            && (factor * other).to_bits() == value.to_bits()
        {
            return Some(fold(Value::Float(factor), "*", Value::Float(other)));
        }
    }
    for addend in FACTORS {
        let other = value - addend;
        if other.is_finite() && other != 0.0 && (addend + other).to_bits() == value.to_bits() {
            return Some(fold(Value::Float(addend), "+", Value::Float(other)));
        }
    }
    None
}
