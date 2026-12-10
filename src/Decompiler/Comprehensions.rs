//! Reconstruction of inlined and nested-code comprehensions.

use std::ops::Range;

use super::compiler_artifacts::CompilerArtifacts;
use super::control_structures::{branch_test, combine_bool};
use super::instruction_execution::call;
use super::structural_decompiler::{
    DecodeResult, MAX_DEPTH, Recognition, StructuralDecompiler, fail, is_store, name, operand_name,
    operand_text,
};
use super::symbolic_stack::SymbolicStack;
use crate::ast::ast_nodes::{ComprehensionClause, ExprNode as Expr};
use crate::model::op_codes::OpCodes as Op;
use crate::model::python_code_object::PythonValue as Value;
use crate::verification::bytecode_comparer::BytecodeComparer;

struct ComprehensionParts {
    clauses: Vec<ComprehensionClause>,
    element: Box<Expr>,
    key: Option<Box<Expr>>,
}

pub(super) struct InlinedComprehension {
    pub(super) value: Expr,
    pub(super) store: Option<usize>,
}

impl StructuralDecompiler<'_> {
    /// Decompiles a generator expression, substituting its outer iterator.
    pub fn decompile_gen_expr(&mut self, outer_iter: Expr) -> DecodeResult<Expr> {
        let ComprehensionParts {
            element, clauses, ..
        } = self.legacy_comprehension_parts(outer_iter)?;
        Ok(Expr::GeneratorExpr { element, clauses })
    }

    /// Decompiles a comprehension represented by a separate code object.
    pub fn decompile_legacy_comprehension(&mut self, outer_iter: Expr) -> DecodeResult<Expr> {
        let parts = self.legacy_comprehension_parts(outer_iter)?;
        let kind = match self.code.name.as_str() {
            "<listcomp>" => Op::BUILD_LIST,
            "<setcomp>" => Op::BUILD_SET,
            "<dictcomp>" => Op::BUILD_MAP,
            _ => Op::YIELD_VALUE,
        };
        parts.into_expression(kind, &self.code.name)
    }

    fn legacy_comprehension_parts(&mut self, outer_iter: Expr) -> DecodeResult<ComprehensionParts> {
        self.code.validate_control_flow()?;
        self.compiler_artifacts = CompilerArtifacts::build(self.code, self.version)?;
        let header = self
            .instrs
            .iter()
            .position(|ins| matches!(ins.op_code, Op::FOR_ITER | Op::GET_ANEXT))
            .ok_or_else(|| {
                fail(format!(
                    "comprehension '{}' has no iterator",
                    self.code.name
                ))
            })?;
        let end = self.comprehension_end(header, self.instrs.len())?;
        self.comprehension_parts(header, end, outer_iter)
    }

    pub(super) fn try_inlined_comprehension(
        &mut self,
        index: usize,
        end: usize,
        stack: &mut SymbolicStack,
    ) -> Recognition<InlinedComprehension> {
        if stack.count() == 0
            || !matches!(
                self.op(index),
                Some(Op::LOAD_FAST_AND_CLEAR | Op::MAKE_CELL)
            )
        {
            return Ok(None);
        }
        let mut position = index;
        let mut clear_vars = Vec::new();
        while position < end
            && matches!(
                self.op(position),
                Some(Op::LOAD_FAST_AND_CLEAR | Op::MAKE_CELL)
            )
        {
            if self.op(position) == Some(Op::LOAD_FAST_AND_CLEAR) {
                clear_vars.push(operand_text(self.instruction(position)?));
            }
            position += 1;
        }
        if clear_vars.is_empty()
            || position + 3 >= end
            || self.op(position) != Some(Op::SWAP)
            || self.arg(position).and_then(|arg| usize::try_from(arg).ok())
                != Some(clear_vars.len() + 1)
            || self.arg(position + 1) != Some(0)
            || self.op(position + 2) != Some(Op::SWAP)
            || self.arg(position + 2) != Some(2)
        {
            return Ok(None);
        }
        let Some(kind @ (Op::BUILD_LIST | Op::BUILD_SET | Op::BUILD_MAP)) = self.op(position + 1)
        else {
            return Ok(None);
        };
        let mut header = position + 3;
        if matches!(self.op(header), Some(Op::GET_AITER | Op::GET_ITER)) {
            header += 1;
        }
        if !matches!(self.op(header), Some(Op::FOR_ITER | Op::GET_ANEXT)) {
            return Ok(None);
        }

        let exhausted = self.comprehension_end(header, end)?;
        let mut next = self.skip_ops(exhausted, end, &[Op::END_FOR, Op::END_ASYNC_FOR]);
        if next == exhausted && self.op(header) == Some(Op::FOR_ITER) {
            return Err(fail("inlined comprehension does not end with END_FOR"));
        }
        if self.op(next) == Some(Op::JUMP_FORWARD) {
            next = self.resolve_forward_jump(next);
        }
        if next > end {
            return Err(fail("comprehension cleanup is outside its enclosing block"));
        }
        let (store, next) = if let Some(after) = self.comprehension_store(next, end, &clear_vars) {
            (Some(next), after)
        } else {
            (
                None,
                self.skip_comprehension_restores(next, end, &clear_vars),
            )
        };
        let iterator = stack.pop()?;
        let iterator = if index >= 2
            && matches!(self.op(index - 1), Some(Op::GET_ITER | Op::GET_AITER))
            && matches!(iterator, Expr::NameExpr { .. })
            && self.source_line_at(index - 2) != self.source_line_at(index)
        {
            self.preserve_comprehension_line(index - 2, iterator)
        } else {
            iterator
        };
        let value = self
            .comprehension_parts(header, exhausted, iterator)?
            .into_expression(kind, &self.code.name)?;
        Ok(Some((InlinedComprehension { value, store }, next)))
    }

    fn comprehension_store(&self, start: usize, end: usize, cleared: &[String]) -> Option<usize> {
        let store = self
            .instrs
            .get(start)
            .filter(|ins| ins.op_code == Op::STORE_FAST)?;
        if cleared.iter().any(|name| name == operand_name(store)) {
            return None;
        }
        // The optimizer can eliminate the final SWAP by moving the result store
        // before the restores. The last saved local is then deepest on the stack.
        let (deepest, rest) = cleared.split_last()?;
        let mut cursor = start + 1;
        for expected in rest.iter().rev().chain([deepest]) {
            cursor = self.skip_ops(cursor, end, &[Op::EXTENDED_ARG]);
            let ins = self.instrs.get(cursor).filter(|ins| {
                cursor < end && ins.op_code == Op::STORE_FAST && !ins.is_jump_target
            })?;
            if operand_name(ins) != expected {
                return None;
            }
            cursor += 1;
        }
        Some(cursor)
    }

    fn skip_comprehension_restores(&self, start: usize, end: usize, cleared: &[String]) -> usize {
        let mut restored = 0;
        let mut next = start;
        while let Some(ins) = self
            .instrs
            .get(next)
            .filter(|_| next < end && restored < cleared.len())
        {
            if is_store(ins.op_code) && cleared.contains(&operand_text(ins)) {
                restored += 1;
            } else if !matches!(
                ins.op_code,
                Op::SWAP | Op::EXTENDED_ARG | Op::NOT_TAKEN | Op::NOP
            ) {
                break;
            }
            next += 1;
        }
        next
    }

    pub(super) fn is_comprehension_cleanup(&self, range: Range<usize>) -> bool {
        // Adjacent exceptional restores can share an exception table entry
        // when each reraises to the enclosing handler.
        let mut index = range.start;
        for _ in range.clone() {
            if index == range.end {
                return true;
            }
            let Some(restores) = self
                .arg(index + 2)
                .and_then(|arg| usize::try_from(arg).ok())
            else {
                return false;
            };
            if restores < 2
                || self.op(index) != Some(Op::SWAP)
                || self.arg(index) != Some(2)
                || self.op(index + 1) != Some(Op::POP_TOP)
                || self.op(index + 2) != Some(Op::SWAP)
            {
                return false;
            }
            let start = index + 3;
            let reraise = self.skip_ops(start, range.end, &[Op::STORE_FAST, Op::EXTENDED_ARG]);
            if reraise >= range.end
                || self.op(reraise) != Some(Op::RERAISE)
                || self.arg(reraise) != Some(0)
                || (start..reraise)
                    .filter(|&i| self.op(i) == Some(Op::STORE_FAST))
                    .count()
                    != restores - 1
            {
                return false;
            }
            index = self.skip_transparent(reraise + 1, range.end);
        }
        false
    }

    fn comprehension_end(&self, header: usize, limit: usize) -> DecodeResult<usize> {
        let exhausted = if self.op(header) == Some(Op::FOR_ITER) {
            self.target(header)
        } else {
            self.async_iteration_end(header, limit)
        };
        exhausted
            .filter(|&end| end > header && end <= limit)
            .ok_or_else(|| fail("invalid comprehension loop exit"))
    }

    fn comprehension_parts(
        &mut self,
        header: usize,
        end: usize,
        outer_iter: Expr,
    ) -> DecodeResult<ComprehensionParts> {
        if self.depth >= MAX_DEPTH {
            return Err(fail("comprehension nesting exceeds 64 levels"));
        }
        self.depth += 1;
        let was_in_comprehension = std::mem::replace(&mut self.in_comprehension, true);
        let result = self.read_comprehension_parts(header, end, outer_iter);
        self.in_comprehension = was_in_comprehension;
        self.depth -= 1;
        result
    }

    fn read_comprehension_parts(
        &mut self,
        mut header: usize,
        end: usize,
        outer_iter: Expr,
    ) -> DecodeResult<ComprehensionParts> {
        let (mut clause, mut cursor) = self.comprehension_clause(header, end, outer_iter)?;
        let mut operand_start = cursor;
        let mut clauses = Vec::new();
        let mut inner = SymbolicStack::default();
        let mut statements = Vec::new();
        while cursor < end {
            let previous = cursor;
            let op = self.instruction(cursor)?.op_code;
            match op {
                Op::FOR_ITER | Op::GET_ANEXT => {
                    clauses.push(clause);
                    header = cursor;
                    let iterator = self.preserve_comprehension_line(operand_start, inner.pop()?);
                    (clause, cursor) = self.comprehension_clause(header, end, iterator)?;
                    operand_start = cursor;
                }
                Op::YIELD_VALUE | Op::LIST_APPEND | Op::SET_ADD | Op::MAP_ADD
                    if self.arg(cursor) != Some(1) || op == Op::YIELD_VALUE =>
                {
                    let element = Box::new(inner.pop()?);
                    let key = if op == Op::MAP_ADD {
                        Some(Box::new(inner.pop()?))
                    } else {
                        None
                    };
                    if self.op(operand_start.saturating_sub(1)) == Some(Op::STORE_FAST) {
                        // The element precedes the binding in source. Break at
                        // the binding so the two operations stay on separate lines.
                        clause.target =
                            self.preserve_comprehension_line(operand_start, clause.target);
                    }
                    clauses.push(clause);
                    return Ok(ComprehensionParts {
                        clauses,
                        element,
                        key,
                    });
                }
                _ => {
                    let value = if let Some(result) = self.try_walrus(cursor, end, &mut inner)? {
                        Some(result)
                    } else if let Some(result) =
                        self.try_await_or_yield_from(cursor, end, &mut inner)?
                    {
                        Some(result)
                    } else if let Some(result) = self.try_genexpr_collection(cursor, end)? {
                        Some(result)
                    } else if let Some((comprehension, next)) =
                        self.try_inlined_comprehension(cursor, end, &mut inner)?
                    {
                        if comprehension.store.is_some() {
                            return Err(fail("unexpected assignment in comprehension"));
                        }
                        Some((comprehension.value, next))
                    } else if let Some(result) = self.try_short_circuit(cursor, end, &mut inner)? {
                        Some(result)
                    } else if let Some(result) = self.try_ternary(cursor, end, &mut inner)? {
                        Some(result)
                    } else {
                        self.try_chained_comparison(cursor, end, &mut inner)?
                    };
                    if let Some((value, next)) = value {
                        inner.push_checked(value)?;
                        cursor = next;
                    } else if let Some(((condition, threaded), next)) =
                        self.comprehension_filter(cursor, header, end, &mut inner)?
                    {
                        let condition = if threaded {
                            self.preserve_comprehension_line(operand_start, condition)
                        } else {
                            condition
                        };
                        clause.filters.push(condition);
                        clause
                            .filter_threaded
                            .get_or_insert_with(Vec::new)
                            .push(threaded);
                        cursor = next;
                        operand_start = next;
                    } else {
                        self.execute_instruction(cursor, &mut inner, &mut statements)?;
                        if !statements.is_empty() {
                            return Err(fail("unexpected statement in comprehension"));
                        }
                        cursor += 1;
                    }
                }
            }
            if cursor <= previous || cursor > end {
                return Err(fail("invalid comprehension successor"));
            }
        }
        Err(fail(format!(
            "comprehension '{}' has no element expression",
            self.code.name
        )))
    }

    fn preserve_comprehension_line(&self, start: usize, value: Expr) -> Expr {
        let (Some(first), Some(previous)) = (
            self.instrs.get(start),
            start
                .checked_sub(1)
                .and_then(|index| self.instrs.get(index)),
        ) else {
            return value;
        };
        // On one line, CPython can fuse the first load with the previous local
        // operation, changing whether the loaded reference is borrowed.
        if self.version >= (3, 14)
            && first.starts_line.is_some()
            && !first.is_jump_target
            && first.op_name == "LOAD_FAST_BORROW"
            && first.offset != previous.offset
            && matches!(previous.op_name.as_str(), "STORE_FAST" | "LOAD_FAST")
            && [first, previous]
                .iter()
                .all(|ins| ins.op_arg.is_some_and(|slot| (0..16).contains(&slot)))
        {
            Expr::LineBreakExpr {
                value: Box::new(value),
            }
        } else {
            value
        }
    }

    fn comprehension_clause(
        &mut self,
        header: usize,
        end: usize,
        iterator: Expr,
    ) -> DecodeResult<(ComprehensionClause, usize)> {
        let is_async = self.op(header) == Some(Op::GET_ANEXT);
        let binding = if is_async {
            self.send_completion(header + 1, end)
                .ok_or_else(|| fail("missing async comprehension iteration target"))?
        } else {
            header + 1
        };
        let (target, next) = self
            .parse_target(binding, end, 0)?
            .ok_or_else(|| fail("unrecognized comprehension target"))?;
        Ok((
            ComprehensionClause {
                target,
                iterator,
                filters: Vec::new(),
                is_async,
                filter_threaded: Some(Vec::new()),
            },
            next,
        ))
    }

    fn comprehension_filter(
        &mut self,
        index: usize,
        header: usize,
        end: usize,
        stack: &mut SymbolicStack,
    ) -> Recognition<(Expr, bool)> {
        if let Some(((test, threaded), next)) =
            self.comprehension_comparison_filter(index, header, end, stack)?
        {
            stack.pop_count(2)?;
            return Ok(Some(((test, threaded), next)));
        }
        let ins = self.instruction(index)?;
        if !Op::is_conditional_jump(ins.op_code) {
            return Ok(None);
        }
        let target = self.require_target(ins)?;
        let back = self.skip_transparent(index + 1, end);
        if target > back && target < end && self.filter_rejects(back, header, end) {
            return Ok(Some((
                (branch_test(stack.pop()?, ins.op_code, true), true),
                target,
            )));
        }
        if self.filter_rejects(target, header, end) {
            return Ok(Some((
                (branch_test(stack.pop()?, ins.op_code, false), false),
                index + 1,
            )));
        }
        if target > index + 1 && target < end {
            let candidate =
                (index + 1..target).find(|&i| self.op(i).is_some_and(Op::is_conditional_jump));
            if let Some(candidate) = candidate {
                let other_target = self.require_target(self.instruction(candidate)?)?;
                let following = self.skip_transparent(candidate + 1, end);
                let positive = if following == target
                    && self.filter_rejects(other_target, header, end)
                {
                    Some(false)
                } else if other_target == target && self.filter_rejects(following, header, end) {
                    Some(true)
                } else {
                    None
                };
                if let Some(positive) = positive {
                    if let Some(right) = self.evaluate_expression(index + 1..candidate)? {
                        let left = branch_test(stack.pop()?, ins.op_code, true);
                        let right =
                            branch_test(right, self.instruction(candidate)?.op_code, positive);
                        return Ok(Some(((combine_bool("or", left, right), positive), target)));
                    }
                }
            }
        }
        Err(fail(format!(
            "unrecognized comprehension branch at offset {}",
            ins.offset
        )))
    }

    fn comprehension_comparison_filter(
        &mut self,
        index: usize,
        header: usize,
        end: usize,
        stack: &SymbolicStack,
    ) -> Recognition<(Expr, bool)> {
        let Some((test, branch, cleanup)) = self.comparison_branch_parts(index, end, stack)? else {
            return Ok(None);
        };
        let pop = self.skip_transparent(cleanup, end);
        if pop >= end || self.op(pop) != Some(Op::POP_TOP) {
            return Ok(None);
        }
        // Early failure discards the saved comparator before resuming the loop.
        // A failed final link has already consumed both of its operands.
        let ins = self.instruction(branch)?;
        let target = self.require_target(ins)?;
        let fallthrough = self.skip_transparent(branch + 1, end);
        let (success, failure, threaded) = match ins.op_code {
            Op::POP_JUMP_IF_TRUE => (target, fallthrough, true),
            Op::POP_JUMP_IF_FALSE => (fallthrough, target, false),
            _ => return Ok(None),
        };
        let next = self.resolve_forward_jump(success);
        Ok((next > branch
            && next < end
            && self.filter_rejects(failure, header, end)
            && self.filter_rejects(pop + 1, header, end))
        .then_some(((test, threaded), next)))
    }

    fn filter_rejects(&self, index: usize, header: usize, end: usize) -> bool {
        let index = self.resolve_forward_jump(self.skip_transparent(index, end));
        index == header
            || (index + 1 == header && self.op(index) == Some(Op::LEGACY_SETUP_FINALLY))
            || index >= end
            || matches!(
                self.op(index),
                Some(Op::FOR_ITER | Op::END_FOR | Op::END_ASYNC_FOR)
            )
            || (self.op(index).is_some_and(Op::is_relative_backward_jump)
                && self.target(index).is_some_and(|target| target <= header))
    }

    pub(super) fn try_genexpr_collection(&mut self, index: usize, end: usize) -> Recognition<Expr> {
        if index + 4 >= end
            || !matches!(self.op(index), Some(Op::LOAD_GLOBAL | Op::LOAD_NAME))
            || !self.is_copy_top(index + 1)
            || self.instruction(index + 2)?.op_name != "LOAD_COMMON_CONSTANT"
            || self.op(index + 3) != Some(Op::IS_OP)
            || self.arg(index + 3) != Some(0)
            || self.op(index + 4) != Some(Op::POP_JUMP_IF_FALSE)
        {
            return Ok(None);
        }
        let constructor = operand_text(self.instruction(index)?);
        let builtin = operand_text(self.instruction(index + 2)?);
        let builtin = builtin
            .strip_prefix("<built-in function ")
            .and_then(|value| value.strip_suffix('>'))
            .unwrap_or(&builtin);
        if constructor != builtin
            || !matches!(
                constructor.as_str(),
                "list" | "tuple" | "set" | "all" | "any"
            )
        {
            return Ok(None);
        }
        let pop = self.skip_transparent(index + 5, end);
        if self.op(pop) != Some(Op::POP_TOP) {
            return Ok(None);
        }
        let fallback = self.require_target(self.instruction(index + 4)?)?;
        let start = self.skip_transparent(pop + 1, end);
        if fallback <= start || fallback >= end || self.op(fallback) != Some(Op::PUSH_NULL) {
            return Ok(None);
        }
        let (mut generator, exit, short_circuit) = if matches!(constructor.as_str(), "all" | "any")
        {
            let Some((header, exit, short)) = (start..fallback).find_map(|header| {
                let (exit, short) =
                    self.genexpr_boolean_loop(header, fallback, constructor == "any")?;
                Some((header, exit, short))
            }) else {
                return Ok(None);
            };
            (start..header, exit, Some(short))
        } else {
            let Some((header, exit)) = self.genexpr_collection_loop(start, fallback, &constructor)
            else {
                return Ok(None);
            };
            (start + 1..header, exit, None)
        };
        while generator.end > generator.start
            && matches!(self.op(generator.end - 1), Some(Op::NOP | Op::NOT_TAKEN))
        {
            generator.end -= 1;
        }
        if generator.end > generator.start && self.op(generator.end - 1) == Some(Op::PUSH_NULL) {
            generator.end -= 1;
        }
        let fallback_call = fallback + 1 + generator.len();
        if fallback_call >= end
            || self.op(fallback_call) != Some(Op::CALL)
            || self.arg(fallback_call) != Some(1)
            || !self.same_collection_path(generator.clone(), fallback + 1)
        {
            return Ok(None);
        }
        let slow = fallback_call + 1;
        let Some(next) = self.genexpr_collection_resume(exit, fallback, slow, end) else {
            return Ok(None);
        };
        if short_circuit.is_some_and(|short| {
            self.genexpr_collection_resume(short.start, short.end, slow, end) != Some(next)
        }) {
            return Ok(None);
        }
        let Ok(Some(value @ Expr::GeneratorExpr { .. })) = self.evaluate_expression(generator)
        else {
            return Ok(None);
        };
        Ok(Some((call(name(constructor), vec![value], vec![]), next)))
    }

    fn genexpr_collection_loop(
        &self,
        start: usize,
        limit: usize,
        constructor: &str,
    ) -> Option<(usize, usize)> {
        let (build, append) = if constructor == "set" {
            (Op::BUILD_SET, Op::SET_ADD)
        } else {
            (Op::BUILD_LIST, Op::LIST_APPEND)
        };
        if self.op(start) != Some(build) || self.arg(start) != Some(0) {
            return None;
        }
        let depth = if self.version >= (3, 15) { 3 } else { 2 };
        let header = (start + 1..limit.saturating_sub(3)).find(|&i| {
            self.op(i) == Some(Op::FOR_ITER)
                && self.op(i + 1) == Some(append)
                && self.arg(i + 1) == Some(depth)
                && self.op(i + 2) == Some(Op::JUMP_BACKWARD)
                && self.target(i + 2) == Some(i)
                && self.op(i + 3) == Some(Op::END_FOR)
                && self.target(i) == Some(i + 3)
        })?;
        let mut exit = self.skip_transparent(header + 4, limit);
        if constructor == "tuple" {
            if self.op(exit) != Some(Op::CALL_INTRINSIC_1) || self.arg(exit) != Some(6) {
                return None;
            }
            exit = self.skip_transparent(exit + 1, limit);
        }
        Some((header, exit))
    }

    fn genexpr_boolean_loop(
        &self,
        header: usize,
        limit: usize,
        shortcut_value: bool,
    ) -> Option<(usize, Range<usize>)> {
        let test = header + 2;
        let branch = if shortcut_value {
            Op::POP_JUMP_IF_TRUE
        } else {
            Op::POP_JUMP_IF_FALSE
        };
        if self.op(header) != Some(Op::FOR_ITER)
            || self.instrs.get(header + 1)?.op_name != "TO_BOOL"
            || self.op(test) != Some(branch)
        {
            return None;
        }
        let back = self.skip_transparent(test + 1, limit);
        let shortcut = self.target(test)?;
        let exhausted = self.target(header)?;
        if shortcut != back + 1
            || shortcut + 1 >= exhausted
            || exhausted >= limit
            || self.op(back) != Some(Op::JUMP_BACKWARD)
            || self.target(back) != Some(header)
            || self.instrs.get(shortcut)?.op_name != "POP_ITER"
            || self.op(exhausted) != Some(Op::END_FOR)
        {
            return None;
        }
        let short_result = shortcut + 1;
        let full_result = self.skip_transparent(exhausted + 1, limit);
        let loads_bool = |index, expected| {
            self.op(index) == Some(Op::LOAD_CONST)
                && self.instrs.get(index).is_some_and(
                    |ins| matches!(ins.arg_val, Some(Value::Bool(value)) if value == expected),
                )
        };
        if full_result >= limit
            || !loads_bool(short_result, shortcut_value)
            || !loads_bool(full_result, !shortcut_value)
        {
            return None;
        }
        Some((full_result + 1, short_result + 1..exhausted))
    }

    fn genexpr_collection_resume(
        &self,
        fast: usize,
        fallback: usize,
        slow: usize,
        end: usize,
    ) -> Option<usize> {
        if self.op(fast) == Some(Op::JUMP_FORWARD)
            && self.skip_transparent(fast + 1, end) == fallback
        {
            return self
                .target(fast)
                .filter(|&join| slow <= join && join <= end);
        }
        // The optimizer can duplicate the final use of the collection and its return.
        // Continue with only the fallback copy, after checking that both tails agree.
        let terminal = (fast..fallback)
            .find(|&i| matches!(self.op(i), Some(Op::RETURN_VALUE | Op::RETURN_CONST)))?;
        (slow + (terminal + 1 - fast) <= end
            && self.skip_transparent(terminal + 1, fallback) == fallback
            && self.same_collection_path(fast..terminal + 1, slow))
        .then_some(slow)
    }

    fn same_collection_path(&self, fast: Range<usize>, slow: usize) -> bool {
        let slow_end = slow + fast.len();
        fast.clone().zip(slow..slow_end).all(|(a, b)| {
            let (Some(left), Some(right)) = (self.instrs.get(a), self.instrs.get(b)) else {
                return false;
            };
            if left.op_name != right.op_name || left.op_code != right.op_code {
                return false;
            }
            match (self.target(a), self.target(b)) {
                (None, None) => {
                    left.op_arg == right.op_arg
                        && left.arg_repr == right.arg_repr
                        && BytecodeComparer::values_equal(
                            left.arg_val.as_ref(),
                            right.arg_val.as_ref(),
                            0,
                        )
                        .is_ok_and(|equal| equal)
                }
                (Some(a), Some(b)) => {
                    (fast.start..=fast.end).contains(&a) && b == slow + (a - fast.start)
                }
                _ => false,
            }
        })
    }
}

impl ComprehensionParts {
    fn into_expression(self, kind: i32, name: &str) -> DecodeResult<Expr> {
        let Self {
            element,
            key,
            clauses,
        } = self;
        Ok(match kind {
            Op::BUILD_LIST => Expr::ListCompExpr { element, clauses },
            Op::BUILD_SET => Expr::SetCompExpr { element, clauses },
            Op::BUILD_MAP => Expr::DictCompExpr {
                key: key.ok_or_else(|| {
                    fail(format!(
                        "dict comprehension '{name}' has no key/value expression"
                    ))
                })?,
                value: element,
                clauses,
            },
            _ => Expr::GeneratorExpr { element, clauses },
        })
    }
}
