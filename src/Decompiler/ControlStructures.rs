//! Reconstruction of branches, loops, assertions, and comparison chains.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::{Range, RangeInclusive};

use super::instruction_execution::{compare, compare_operator, unary};
use super::structural_decompiler::{
    DecodeResult, LoopRegion, MAX_DEPTH, Recognition, StructuralDecompiler, call_operand, constant,
    fail, is_jump, is_store, return_stmt,
};
use super::symbolic_stack::SymbolicStack;
use crate::ast::ast_nodes::{ExprNode as Expr, StmtNode as Stmt};
use crate::model::op_codes::OpCodes as Op;
use crate::model::python_code_object::PythonValue as Value;
use crate::model::python_instruction::PythonInstruction as Instruction;
use crate::verification::bytecode_comparer::BytecodeComparer;

const BRANCH_PADDING: &[i32] = &[Op::NOT_TAKEN, Op::CACHE, Op::EXTENDED_ARG];

struct Condition {
    test: Expr,
    body_start: usize,
    other_start: usize,
    operands: i32,
}

struct Decision {
    test: Expr,
    taken: usize,
    fallthrough: usize,
}

struct ComparisonLink {
    op: String,
    jump: usize,
    next: usize,
    copies_result: bool,
}

#[derive(Clone, Copy)]
struct IteratorRegion {
    header: usize,
    binding: usize,
    exhausted: usize,
    is_async: bool,
}

impl StructuralDecompiler<'_> {
    pub(super) fn try_match_guard(
        &mut self,
        start: usize,
        limit: usize,
        failures: RangeInclusive<usize>,
        keeps_subject: bool,
    ) -> Option<(Expr, usize, usize)> {
        let mut decisions = BTreeMap::<_, Decision>::new();
        let mut cursor = start;
        let mut result = None;
        while cursor < limit && decisions.len() < MAX_DEPTH {
            let branch = self.condition_operand_end(cursor, limit);
            if branch >= limit {
                break;
            }
            let Some(Decision {
                test,
                taken,
                fallthrough,
            }) = self.read_forward_decision(cursor, branch, *failures.end(), None)
            else {
                break;
            };
            if taken <= branch || fallthrough <= branch || fallthrough > limit {
                break;
            }
            // Preserve the NOP that can introduce a nested try in the case body.
            let taken = self.skip_ops(taken, *failures.end(), BRANCH_PADDING);
            let fallthrough = self.skip_ops(fallthrough, limit, BRANCH_PADDING);
            let (fallthrough, next) = self
                .conditional_arm_join(fallthrough, limit, &decisions)
                .unwrap_or((fallthrough, fallthrough));
            decisions.insert(
                cursor,
                Decision {
                    test,
                    taken,
                    fallthrough,
                },
            );
            if failures.contains(&taken) {
                if let Some(test) = condition_expression(&decisions, start, fallthrough, taken, 0) {
                    let after = if keeps_subject && self.op(fallthrough) == Some(Op::POP_TOP) {
                        fallthrough + 1
                    } else {
                        fallthrough
                    };
                    result = Some((
                        test,
                        after,
                        self.skip_ops(
                            taken,
                            *failures.end(),
                            &[Op::POP_TOP, Op::NOT_TAKEN, Op::NOP, Op::EXTENDED_ARG],
                        ),
                    ));
                }
            }
            cursor = next;
        }
        result
    }

    fn conditional_arm_join(
        &self,
        fallthrough: usize,
        limit: usize,
        decisions: &BTreeMap<usize, Decision>,
    ) -> Option<(usize, usize)> {
        // The first arm of a conditional test jumps over its second arm.
        if self.op(fallthrough) != Some(Op::JUMP_FORWARD) {
            return None;
        }
        let resume = self.skip_ops(fallthrough + 1, limit, BRANCH_PADDING);
        let target = self.target(fallthrough)?;
        (resume < target
            && target < limit
            && decisions.values().any(|decision| decision.taken == resume))
        .then(|| (self.skip_ops(target, limit, BRANCH_PADDING), resume))
    }

    fn read_forward_decision(
        &mut self,
        start: usize,
        branch: usize,
        end: usize,
        loop_header: Option<usize>,
    ) -> Option<Decision> {
        let op = self.op(branch)?;
        if Op::is_conditional_jump(op) {
            let taken = self
                .target(branch)
                .filter(|&target| target > branch || loop_header == Some(target))?;
            let test = self.evaluate_expression(start..branch).ok()??;
            return Some(Decision {
                test: branch_test(test, op, true),
                taken,
                fallthrough: branch + 1,
            });
        }
        if self.comparison_link(branch, end)?.copies_result {
            return None;
        }
        let stack = self.evaluate_stack(start..branch).ok()??;
        let comparison = self.read_comparison_branch(branch, end, &stack).ok()??;
        Some(Decision {
            test: invert(comparison.test),
            taken: comparison.other_start,
            fallthrough: comparison.body_start,
        })
    }

    fn condition_operand_end(&self, mut index: usize, limit: usize) -> usize {
        while let Some(ins) = self.instrs.get(index).filter(|_| index < limit) {
            if condition_operand(ins) {
                index += 1;
            } else if self.walrus_copy(index, limit) {
                index += 2;
            } else {
                break;
            }
        }
        index
    }

    pub(super) fn try_await_or_yield_from(
        &self,
        index: usize,
        end: usize,
        stack: &mut SymbolicStack,
    ) -> Recognition<Expr> {
        let Some(op @ (Op::GET_AWAITABLE | Op::GET_YIELD_FROM_ITER | Op::GET_ITER)) =
            self.op(index)
        else {
            return Ok(None);
        };
        if stack.count() == 0 {
            return Ok(None);
        }
        let next = if op != Op::GET_ITER
            && index + 2 < end
            && self.op(index + 1) == Some(Op::LOAD_CONST)
            && self.op(index + 2) == Some(Op::LEGACY_YIELD_FROM)
        {
            index + 3
        } else if let Some(next) = self.send_completion(index + 1, end) {
            next
        } else {
            return Ok(None);
        };
        let operand = stack.pop()?;
        let expression = if op == Op::GET_AWAITABLE {
            let clauses = match &operand {
                Expr::ListCompExpr { clauses, .. }
                | Expr::SetCompExpr { clauses, .. }
                | Expr::DictCompExpr { clauses, .. }
                | Expr::GeneratorExpr { clauses, .. } => clauses.as_slice(),
                _ => &[],
            };
            if clauses.iter().any(|clause| clause.is_async) {
                operand
            } else {
                Expr::AwaitExpr {
                    value: Box::new(operand),
                }
            }
        } else {
            Expr::YieldFromExpr {
                value: Box::new(operand),
            }
        };
        Ok(Some((expression, next)))
    }

    pub(super) fn send_completion(&self, start: usize, end: usize) -> Option<usize> {
        let start = self.skip_ops(
            start,
            end,
            &[Op::NOP, Op::NOT_TAKEN, Op::PUSH_NULL, Op::EXTENDED_ARG],
        );
        if start >= end || self.op(start) != Some(Op::LOAD_CONST) {
            return None;
        }
        let send = self.skip_ops(
            start + 1,
            end,
            &[Op::NOP, Op::NOT_TAKEN, Op::PUSH_NULL, Op::EXTENDED_ARG],
        );
        if send >= end {
            return None;
        }
        match self.op(send)? {
            Op::LEGACY_YIELD_FROM => Some(self.skip_ops(send + 1, end, &[Op::LEGACY_POP_BLOCK])),
            Op::SEND => {
                let target = self.target(send)?;
                (target > send && target <= end).then(|| {
                    self.skip_transparent(self.skip_ops(target, end, &[Op::END_SEND]), end)
                })
            }
            _ => None,
        }
    }

    pub(super) fn resolve_forward_jump(&self, mut target: usize) -> usize {
        while self.op(target) == Some(Op::JUMP_FORWARD) {
            let Some(next) = self.target(target).filter(|&next| next > target) else {
                break;
            };
            target = next;
        }
        target
    }

    fn short_circuit_jump(&self, index: usize, end: usize) -> Option<(usize, usize)> {
        if !self.is_copy_top(index) {
            return None;
        }
        let jump = self.skip_transparent(index + 1, end);
        let pop = self.skip_transparent(jump + 1, end);
        (pop < end
            && matches!(
                self.op(jump),
                Some(Op::POP_JUMP_IF_FALSE | Op::POP_JUMP_IF_TRUE)
            )
            && self.op(pop) == Some(Op::POP_TOP))
        .then_some((jump, pop + 1))
    }

    pub(super) fn try_short_circuit(
        &mut self,
        index: usize,
        end: usize,
        stack: &mut SymbolicStack,
    ) -> Recognition<Expr> {
        if stack.count() == 0 {
            return Ok(None);
        }
        let Some((jump, right_start)) = self.short_circuit_jump(index, end) else {
            if self.version < (3, 12)
                && matches!(
                    self.op(index),
                    Some(Op::POP_JUMP_IF_FALSE | Op::POP_JUMP_IF_TRUE)
                )
            {
                let Some(target) = self
                    .target(index)
                    .map(|target| self.resolve_forward_jump(target))
                else {
                    return Ok(None);
                };
                let nested = (index + 2..=target.min(end)).find(|&i| {
                    self.short_circuit_jump(i, target)
                        .is_some_and(|(jump, after_pop)| {
                            after_pop == target && self.op(jump) != self.op(index)
                        })
                });
                if let Some(nested) = nested {
                    if let Ok(Some(right)) = self.evaluate_expression(index + 1..nested) {
                        return Ok(Some((
                            combine_bool(bool_operator(self.op(index)), stack.pop()?, right),
                            nested,
                        )));
                    }
                }
            }
            return Ok(None);
        };
        let target = self.require_target(self.instruction(jump)?)?;
        let resolved = self.resolve_forward_jump(target);
        let mut right_end = resolved;
        for candidate in right_start..resolved.min(end) {
            if let Some((jump, _)) = self.short_circuit_jump(candidate, end) {
                if self.target(jump).is_some_and(|next| next > target) {
                    right_end = candidate;
                    break;
                }
            }
        }
        if resolved > end {
            let shared_pop =
                self.short_circuit_jump(end, self.instrs.len())
                    .is_some_and(|(jump, after_pop)| {
                        after_pop - 1 == resolved && self.target(jump).is_some_and(|i| i > resolved)
                    });
            let shared_jump = self.op(end) == Some(Op::JUMP_FORWARD)
                && self.target(end).map(|i| self.resolve_forward_jump(i)) == Some(resolved);
            if !shared_jump && !shared_pop {
                return Ok(None);
            }
            right_end = end;
        }
        if right_start >= right_end {
            return Ok(None);
        }
        let Some(right) = self.evaluate_expression(right_start..right_end)? else {
            return Ok(None);
        };
        Ok(Some((
            combine_bool(bool_operator(self.op(jump)), stack.pop()?, right),
            right_end,
        )))
    }

    pub(super) fn try_ternary(
        &mut self,
        index: usize,
        end: usize,
        stack: &mut SymbolicStack,
    ) -> Recognition<Expr> {
        if stack.count() == 0 {
            return Ok(None);
        }
        if matches!(self.version, (3, 8 | 9)) && stack.count() == 1 {
            if let Some((value, join)) =
                self.legacy_conditional_return(index, end, stack.peek(0)?)?
            {
                stack.pop()?;
                return Ok(Some((value, join)));
            }
        }
        let condition = if self.version == (3, 11) {
            // Both expression arms can share a final return after a short-circuit test.
            self.read_condition(index, end, stack)?
        } else {
            self.read_comparison_branch(index, end, stack)?
        };
        let (test, operands, yes, no) = if let Some(condition) = condition {
            let Some((yes, no)) =
                self.ternary_ranges(condition.body_start, condition.other_start, end)
            else {
                return Ok(None);
            };
            if yes.start <= index {
                return Ok(None);
            }
            (condition.test, condition.operands, yes, no)
        } else {
            let Some((op, yes, no)) = self.ternary_branches(index, end) else {
                return Ok(None);
            };
            (branch_test(stack.peek(0)?.clone(), op, false), 1, yes, no)
        };
        let join = no.end;
        let Ok(Some(if_true)) = self.evaluate_expression(yes) else {
            return Ok(None);
        };
        let Ok(Some(if_false)) = self.evaluate_expression(no) else {
            return Ok(None);
        };
        stack.pop_count(operands)?;
        Ok(Some((ternary(test, if_true, if_false), join)))
    }

    fn legacy_conditional_return(
        &mut self,
        index: usize,
        end: usize,
        test: &Expr,
    ) -> DecodeResult<Option<(Expr, usize)>> {
        let Some(op) = self.op(index).filter(|&op| Op::is_conditional_jump(op)) else {
            return Ok(None);
        };
        let Some(other) = self.target(index).filter(|&i| index + 1 < i && i < end) else {
            return Ok(None);
        };
        // 3.8 and 3.9 can share a return with one nested arm and copy it into the others.
        let Some(join) = (index + 1..other).find_map(|i| {
            (self.op(i) == Some(Op::JUMP_FORWARD))
                .then(|| self.target(i))
                .flatten()
                .filter(|&join| {
                    other < join && join < end && self.op(join) == Some(Op::RETURN_VALUE)
                })
        }) else {
            return Ok(None);
        };
        let Some(if_true) = self.legacy_return_arm(index + 1..other, join, 0)? else {
            return Ok(None);
        };
        let Some(if_false) = self.legacy_return_arm(other..join, join, 0)? else {
            return Ok(None);
        };
        Ok(Some((
            ternary(branch_test(test.clone(), op, false), if_true, if_false),
            join,
        )))
    }

    fn legacy_return_arm(
        &mut self,
        range: Range<usize>,
        join: usize,
        depth: usize,
    ) -> DecodeResult<Option<Expr>> {
        if range.is_empty() || depth >= MAX_DEPTH {
            return Ok(None);
        }
        let Some(branch) = range.clone().find(|&i| {
            self.op(i)
                .is_some_and(|op| is_jump(op) || is_terminal(op) || Op::is_conditional_jump(op))
        }) else {
            return if range.end == join {
                self.evaluate_expression(range)
            } else {
                Ok(None)
            };
        };
        let Some(op) = self.op(branch) else {
            return Ok(None);
        };
        let Ok(Some(value)) = self.evaluate_expression(range.start..branch) else {
            return Ok(None);
        };
        if Op::is_conditional_jump(op) {
            let Some(other) = self
                .target(branch)
                .filter(|&i| branch + 1 < i && i < range.end)
            else {
                return Ok(None);
            };
            let Some(if_true) = self.legacy_return_arm(branch + 1..other, join, depth + 1)? else {
                return Ok(None);
            };
            let Some(if_false) = self.legacy_return_arm(other..range.end, join, depth + 1)? else {
                return Ok(None);
            };
            return Ok(Some(ternary(
                branch_test(value, op, false),
                if_true,
                if_false,
            )));
        }
        let completes_arm = self.skip_transparent(branch + 1, range.end) == range.end;
        Ok((completes_arm
            && (op == Op::RETURN_VALUE || (is_jump(op) && self.target(branch) == Some(join))))
        .then_some(value))
    }

    pub(super) fn try_discarded_ternary(
        &mut self,
        index: usize,
        end: usize,
        stack: &mut SymbolicStack,
    ) -> Recognition<Stmt> {
        let Some((op, yes, no)) = self.ternary_branches(index, end) else {
            return Ok(None);
        };
        let Some(yes_pop) = self.last_branch_instruction(yes.clone()) else {
            return Ok(None);
        };
        let Some(no_pop) = self.last_branch_instruction(no.clone()) else {
            return Ok(None);
        };
        if stack.count() == 0
            || self.op(yes_pop) != Some(Op::POP_TOP)
            || self.op(no_pop) != Some(Op::POP_TOP)
        {
            return Ok(None);
        }
        let Ok(Some(if_true)) = self.evaluate_expression(yes.start..yes_pop) else {
            return Ok(None);
        };
        let Ok(Some(if_false)) = self.evaluate_expression(no.start..no_pop) else {
            return Ok(None);
        };
        // Standalone constant statements are optimized away. A discarded constant arm
        // identifies a conditional expression whose POP_TOP was copied to both branches.
        if ![&if_true, &if_false]
            .into_iter()
            .any(|arm| matches!(arm, Expr::ConstantExpr { .. }))
        {
            return Ok(None);
        }
        Ok(Some((
            Stmt::ExprStmt {
                expression: Box::new(ternary(
                    branch_test(stack.pop()?, op, false),
                    if_true,
                    if_false,
                )),
            },
            no.end,
        )))
    }

    pub(super) fn try_duplicated_conditional_tail(
        &mut self,
        index: usize,
        end: usize,
        stack: &mut SymbolicStack,
    ) -> Recognition<Vec<Stmt>> {
        let Some(op) = self.op(index).filter(|&op| Op::is_conditional_jump(op)) else {
            return Ok(None);
        };
        if self.version < (3, 10)
            || (self.version == (3, 11) && self.code.name != "<module>")
            || stack.count() == 0
        {
            return Ok(None);
        }
        let Some(other) = self.target(index).filter(|&i| i > index + 1 && i < end) else {
            return Ok(None);
        };
        let Some(left_end) = self.last_branch_instruction(index + 1..other) else {
            return Ok(None);
        };
        if !self.op(left_end).is_some_and(is_terminal) {
            return Ok(None);
        }
        let Some(right_end) = (other..end).find(|&i| {
            self.instrs.get(i).is_some_and(|ins| {
                is_terminal(ins.op_code)
                    || ins.target_offset.is_some()
                    || ins.op_code == Op::PUSH_EXC_INFO
            })
        }) else {
            return Ok(None);
        };
        if self.op(left_end) != self.op(right_end) || self.returns_borrowed_local(right_end) {
            return Ok(None);
        }

        let left = (index + 1..=left_end)
            .rev()
            .filter(|&i| !self.op(i).is_some_and(transparent));
        let right = (other..=right_end)
            .rev()
            .filter(|&i| !self.op(i).is_some_and(transparent));
        let mut splits = Vec::new();
        for (left, right) in left.zip(right).take(MAX_DEPTH) {
            let a = self.instruction(left)?;
            let b = self.instruction(right)?;
            if left == index + 1 || right == other || !self.same_branch_tail(a, b)? {
                break;
            }
            splits.push((left, right));
        }
        for (left, right) in splits.into_iter().rev() {
            // Conditional arms produce a value of their own. Anything below it was
            // already evaluated before the test (e.g. the callable and earlier arguments).
            if !self.branch_stays_in(index + 1..left) || !self.branch_stays_in(other..right) {
                continue;
            }
            let Ok(Some(if_true)) = self.evaluate_expression(index + 1..left) else {
                continue;
            };
            let Ok(Some(if_false)) = self.evaluate_expression(other..right) else {
                continue;
            };
            let mut merged = stack.clone();
            let test = branch_test(merged.pop()?, op, false);
            merged.push_checked(ternary(test, if_true, if_false))?;
            let keywords = self.active_kw_names.clone();
            let result = self.decompile_range(left..left_end + 1, &mut merged);
            if let Ok(statements) = result {
                *stack = merged;
                return Ok(Some((statements, self.after_terminal(right_end, end))));
            }
            self.active_kw_names = keywords;
        }
        Ok(None)
    }

    fn branch_stays_in(&self, range: Range<usize>) -> bool {
        range.clone().all(|i| {
            self.instrs.get(i).is_some_and(|ins| {
                ins.target_offset.is_none()
                    || self
                        .target(i)
                        .is_some_and(|target| i < target && target <= range.end)
            })
        })
    }

    fn same_branch_tail(&self, a: &Instruction, b: &Instruction) -> DecodeResult<bool> {
        let op = a.op_code;
        if op != b.op_code
            || a.op_arg != b.op_arg
            || a.arg_repr != b.arg_repr
            || a.target_offset.is_some()
            || b.target_offset.is_some()
            || !(condition_operand(a)
                || matches!(
                    op,
                    Op::BUILD_TUPLE
                        | Op::BUILD_LIST
                        | Op::BUILD_SET
                        | Op::BUILD_MAP
                        | Op::BUILD_CONST_KEY_MAP
                        | Op::BUILD_STRING
                        | Op::FORMAT_VALUE
                        | Op::FORMAT_SIMPLE
                        | Op::FORMAT_WITH_SPEC
                        | Op::CONVERT_VALUE
                        | Op::POP_TOP
                        | Op::RETURN_VALUE
                        | Op::RETURN_CONST
                        | Op::RAISE_VARARGS
                ))
        {
            return Ok(false);
        }
        let protection = |offset| {
            self.code.exception_table.iter().filter_map(move |entry| {
                entry
                    .encloses(offset)
                    .then_some((entry.target, entry.depth, entry.last_i))
            })
        };
        Ok(protection(a.offset).eq(protection(b.offset))
            && BytecodeComparer::values_equal(a.arg_val.as_ref(), b.arg_val.as_ref(), 0)?)
    }

    fn ternary_branches(
        &self,
        index: usize,
        end: usize,
    ) -> Option<(i32, Range<usize>, Range<usize>)> {
        let op = self.op(index).filter(|&op| Op::is_conditional_jump(op))?;
        let other = self
            .target(index)
            .filter(|&target| target > index + 1 && target < end)?;
        let (yes, no) = self.ternary_ranges(index + 1, other, end)?;
        Some((op, yes, no))
    }

    pub(super) fn try_legacy_folded_ternary(
        &self,
        index: usize,
        end: usize,
        stack: &mut SymbolicStack,
    ) -> Recognition<Expr> {
        if !matches!(self.version, (3, 8 | 9))
            || self.op(index) != Some(Op::JUMP_FORWARD)
            || self.target(index) != Some(index + 2)
            || index + 2 > end
            || stack.count() == 0
        {
            return Ok(None);
        }
        let Some(live) = index.checked_sub(1).and_then(|i| self.instrs.get(i)) else {
            return Ok(None);
        };
        let dead = self.instruction(index + 1)?;
        let guard = live
            .op_arg
            .and_then(|arg| usize::try_from(arg).ok())
            .and_then(|slot| slot.checked_sub(1))
            .and_then(|slot| self.code.constants.get(slot));
        // The compiler removed the test but left the single-load dead arm
        // and the True slot recorded immediately before the live operand.
        if live.op_code != Op::LOAD_CONST
            || dead.op_code != Op::LOAD_CONST
            || dead.is_jump_target
            || dead.starts_line.is_some()
            || !matches!(guard, Some(Some(Value::Bool(true))))
        {
            return Ok(None);
        }
        Ok(Some((
            ternary(
                constant(Some(Value::Bool(true))),
                stack.pop()?,
                constant(dead.arg_val.clone()),
            ),
            index + 2,
        )))
    }

    fn ternary_ranges(
        &self,
        yes: usize,
        no: usize,
        end: usize,
    ) -> Option<(Range<usize>, Range<usize>)> {
        if yes >= no || no >= end {
            return None;
        }
        let jump = self.branch_tail(yes, no)?;
        let target = self
            .target(jump)
            .filter(|&target| target > no && self.loop_jump(target).is_none())?;
        let join = if target <= end {
            target
        } else if self.op(end) == Some(Op::JUMP_FORWARD) && self.target(end) == Some(target) {
            // A nested ternary can jump straight to the enclosing expression's join.
            end
        } else {
            return None;
        };
        Some((yes..jump, no..join))
    }

    fn last_branch_instruction(&self, range: Range<usize>) -> Option<usize> {
        let last = self
            .instrs
            .get(range.clone())?
            .iter()
            .rposition(|ins| !transparent(ins.op_code))?;
        Some(range.start + last)
    }

    fn branch_tail(&self, start: usize, end: usize) -> Option<usize> {
        let last = self.last_branch_instruction(start..end)?;
        (self.op(last) == Some(Op::JUMP_FORWARD)).then_some(last)
    }

    pub(super) fn try_assert(
        &mut self,
        index: usize,
        end: usize,
        stack: &mut SymbolicStack,
    ) -> Recognition<Stmt> {
        let Some(condition) = self.read_condition(index, end, stack)? else {
            return Ok(None);
        };
        let then = self.skip_transparent(condition.body_start, end);
        let other = self.skip_transparent(condition.other_start, end);
        let (load, next, test) = if self.instrs.get(then).is_some_and(is_assertion_load) {
            (then, condition.other_start, invert(condition.test))
        } else if self.instrs.get(other).is_some_and(is_assertion_load) {
            (other, condition.body_start, condition.test)
        } else {
            return Ok(None);
        };
        let Some(raise) = (load + 1..next).find(|&i| self.op(i) == Some(Op::RAISE_VARARGS)) else {
            return Ok(None);
        };
        let message = if load + 1 == raise {
            None
        } else {
            let call = (load + 1..raise)
                .rev()
                .find(|&i| !self.op(i).is_some_and(transparent));
            let start = if call.is_some_and(|i| {
                self.op(i) == Some(Op::CALL) && self.arg(i).unwrap_or_default() > 0
            }) {
                load
            } else {
                load + 1
            };
            self.evaluate_assertion_message(start..raise)?
        };
        stack.pop_count(condition.operands)?;
        Ok(Some((
            Stmt::AssertStmt {
                test: Box::new(test),
                message,
            },
            next,
        )))
    }

    fn evaluate_assertion_message(
        &mut self,
        range: Range<usize>,
    ) -> DecodeResult<Option<Box<Expr>>> {
        let mut stack = SymbolicStack::default();
        self.decompile_range(range, &mut stack)?;
        if stack.count() == 0 {
            return Ok(None);
        }
        let mut message = stack.pop()?;
        if let Expr::CallExpr {
            function,
            arguments,
            ..
        } = &mut message
        {
            let constructor = matches!(function.as_ref(), Expr::AssertionErrorExpr)
                || matches!(function.as_ref(), Expr::NameExpr { name } if name == "AssertionError");
            if arguments.len() == 1 && constructor {
                return Ok(arguments.pop().map(Box::new));
            }
            if arguments.is_empty() {
                return Ok(Some(function.clone()));
            }
        }
        Ok(Some(Box::new(message)))
    }

    pub(super) fn try_conditional(
        &mut self,
        index: usize,
        end: usize,
        stack: &mut SymbolicStack,
    ) -> Recognition<Stmt> {
        let Some(condition) = self.read_condition(index, end, stack)? else {
            return Ok(None);
        };
        let Condition {
            mut test,
            mut body_start,
            mut other_start,
            operands,
        } = condition;
        if let Some(region) = self.loops.last()
            && region.body_end == end
            && self.split_while_exit(index, end.saturating_add(2).min(self.instrs.len()))
                == Some(region.header)
        {
            let taken = self.require_target(self.instruction(index)?)?;
            if taken >= end && region.exit == Some(taken) {
                stack.pop_count(operands)?;
                return Ok(Some((
                    if_stmt(invert(test), vec![Stmt::BreakStmt], vec![]),
                    end,
                )));
            }
            if taken < end {
                stack.pop_count(operands)?;
                let then = self.decompile_range(taken..end, &mut stack.clone())?;
                return Ok(Some((if_stmt(invert(test), then, vec![]), end)));
            }
        }
        if self.iterator_return_guard(index, body_start, other_start, end) {
            stack.pop_count(operands)?;
            let then = self.decompile_range(other_start..end, &mut stack.clone())?;
            return Ok(Some((if_stmt(invert(test), then, vec![]), end)));
        }
        let added_body = if let Some(statement) = self.loop_jump(other_start) {
            if other_start <= index || other_start > end {
                stack.pop_count(operands)?;
                let tail = self.skip_transparent(body_start, end);
                let tail = self.skip_inline_exit_cleanup(tail, end).unwrap_or(tail);
                if matches!(statement, Stmt::ContinueStmt)
                    && tail < end
                    && self.skip_transparent(tail + 1, end) == end
                    && self.op(tail).is_some_and(is_jump)
                    && self
                        .target(tail)
                        .and_then(|target| self.loop_jump(target))
                        .is_some_and(|stmt| matches!(stmt, Stmt::BreakStmt))
                {
                    return Ok(Some((if_stmt(test, vec![Stmt::BreakStmt], vec![]), end)));
                }
                if matches!(statement, Stmt::ContinueStmt) {
                    if let Some(exit) =
                        self.legacy_else_continue(index, body_start, end, other_start)
                    {
                        let then = self.decompile_range(body_start..exit, &mut stack.clone())?;
                        return Ok(Some((if_stmt(test, then, vec![statement]), end)));
                    }
                    if self.legacy_loop_latch(end) == Some(other_start)
                        && body_start < end
                        && (body_start..end).all(|i| {
                            self.target(i).is_none_or(|target| {
                                (body_start..end).contains(&target)
                                    || self.loop_jump(target).is_some()
                            })
                        })
                    {
                        // The optimizer threaded an empty arm to the loop
                        // header. The fallthrough suite still belongs to the if.
                        let then = self.decompile_range(body_start..end, &mut stack.clone())?;
                        return Ok(Some((if_stmt(test, then, vec![]), end)));
                    }
                }
                return Ok(Some((
                    if_stmt(invert(test), vec![statement], vec![]),
                    body_start.min(end),
                )));
            }
            None
        } else if other_start <= index {
            return Ok(None);
        } else {
            self.loop_jump(body_start)
        };
        if let Some(statement) = added_body {
            if body_start <= index || body_start > end {
                stack.pop_count(operands)?;
                return Ok(Some((
                    if_stmt(test, vec![statement], vec![]),
                    other_start.min(end),
                )));
            }
        }
        if body_start <= index || body_start > end {
            return Ok(None);
        }
        if other_start < body_start {
            std::mem::swap(&mut body_start, &mut other_start);
            test = invert(test);
        }
        let (then_suite, else_suite) =
            self.conditional_arm_bounds(index, body_start, other_start.min(end), end)?;
        stack.pop_count(operands)?;
        let implicit_return =
            else_suite.is_empty() && self.implicit_else_return(index, else_suite.start, end);
        let (statement, next) =
            self.read_conditional_arms(test, then_suite, else_suite, end, stack)?;
        Ok(Some((statement, if implicit_return { end } else { next })))
    }

    fn implicit_else_return(&self, branch: usize, target: usize, end: usize) -> bool {
        // 3.11 can emit implicit returns on both paths of a terminal if.
        // The false path's return inherits the condition's source line.
        if self.version != (3, 11)
            || end != self.instrs.len()
            || self.target(branch) != Some(target)
            || !self.is_implicit_none_return(target..end)
        {
            return false;
        }
        let false_line = self.instrs.get(target).and_then(|ins| ins.starts_line);
        self.instrs.get(..=branch).is_some_and(|prefix| {
            prefix
                .iter()
                .rev()
                .take(MAX_DEPTH)
                .find_map(|ins| ins.starts_line)
                .is_some_and(|line| false_line == Some(line))
        })
    }

    fn conditional_arm_bounds(
        &self,
        index: usize,
        body_start: usize,
        other_start: usize,
        end: usize,
    ) -> DecodeResult<(Range<usize>, Range<usize>)> {
        let mut then_end = other_start;
        let mut next = other_start;
        if let Some(jump) = self.branch_tail(body_start, other_start) {
            let target = self.require_target(self.instruction(jump)?)?;
            if target > other_start
                && self.loop_jump(target).is_none()
                && (target <= end
                    || (self.op(end) == Some(Op::JUMP_FORWARD) && self.target(end) == Some(target)))
            {
                then_end = jump;
                next = target.min(end);
            }
        } else if let Some(join) = self.terminal_except_join(body_start..other_start, end) {
            next = join;
        } else if let Some(jump) = self.legacy_loop_latch(end).and_then(|header| {
            let tail = self.last_branch_instruction(body_start..other_start)?;
            let ins = self.instrs.get(tail)?;
            (ins.op_code == Op::JUMP_BACKWARD
                && self.target(tail) == Some(header)
                && ins.starts_line.is_none()
                && (body_start..tail).any(|i| self.target(i) == Some(end)))
            .then_some(tail)
        }) {
            // A branch within the first suite jumps to the shared latch. Its
            // fallthrough has a private copy of the latch before the else suite.
            then_end = jump;
            next = end;
        } else if let Some(else_end) =
            self.explicit_else_continue(index, body_start..other_start, end)
        {
            let tail = self.last_branch_instruction(body_start..other_start);
            if let Some(tail) = tail.filter(|&tail| {
                tail > body_start
                    && self
                        .instrs
                        .get(tail)
                        .is_some_and(|ins| !ins.is_jump_target && ins.starts_line.is_none())
            }) {
                then_end = tail;
            }
            next = else_end;
        } else if self.op(end) == Some(Op::RERAISE)
            && self
                .last_branch_instruction(body_start..other_start)
                .is_some_and(|tail| {
                    self.op(tail) == Some(Op::RERAISE) && self.arg(tail).unwrap_or_default() == 0
                })
        {
            // Each arm of an inlined finalizer can terminate by resuming the exception.
            next = end;
        } else if self.has_legacy_terminal_else(body_start..other_start, other_start..end) {
            next = end;
        } else if self.loops.is_empty()
            && (self.code.name == "<module>"
                || self.is_class_body()
                || self.code.name == "<lambda>" && self.version < (3, 10))
            && self
                .last_branch_instruction(body_start..other_start)
                .and_then(|at| self.op(at))
                .is_some_and(|op| matches!(op, Op::RETURN_VALUE | Op::RETURN_CONST))
        {
            // There is no explicit return statement in the source. Keep the
            // alternate arm in the conditional instead of emitting a fallthrough.
            next = end;
        }
        Ok((body_start..then_end, other_start..next))
    }

    fn has_legacy_terminal_else(&self, first: Range<usize>, other: Range<usize>) -> bool {
        if self.version >= (3, 10) || !self.loops.is_empty() || other.end != self.instrs.len() {
            return false;
        }
        let Some(dummy) = other.end.checked_sub(2).filter(|&i| other.contains(&i)) else {
            return false;
        };
        // A final if/else whose arms both return still gets an unreachable
        // implicit return in 3.8–3.9. A standalone return ends the code instead.
        self.instrs
            .get(dummy)
            .is_some_and(|ins| !ins.is_jump_target && ins.starts_line.is_none())
            && self.is_implicit_none_return(dummy..other.end)
            && self
                .last_branch_instruction(first)
                .is_some_and(|last| self.op(last) == Some(Op::RETURN_VALUE))
            && self
                .last_branch_instruction(other.start..dummy)
                .is_some_and(|last| self.op(last) == Some(Op::RETURN_VALUE))
    }

    fn read_conditional_arms(
        &mut self,
        test: Expr,
        first: Range<usize>,
        mut second: Range<usize>,
        end: usize,
        stack: &SymbolicStack,
    ) -> DecodeResult<(Stmt, usize)> {
        let then_body = self.decompile_range(first.clone(), &mut stack.clone())?;
        let joins_return = self.version >= (3, 14)
            && second.is_empty()
            && stack.count() == 0
            && matches!(
                then_body.as_slice(),
                [Stmt::ReturnStmt {
                    from_return_const: false,
                    ..
                }]
            )
            && self.same_return_line(first, second.start..end);
        if joins_return {
            second.end = end;
        }
        let next = second.end;
        let else_body = if second.is_empty() {
            Vec::new()
        } else {
            self.decompile_range(second, &mut stack.clone())?
        };
        if joins_return {
            if let (
                [Stmt::ReturnStmt { value: if_true, .. }],
                [
                    Stmt::ReturnStmt {
                        value: if_false,
                        from_return_const: false,
                    },
                ],
            ) = (then_body.as_slice(), else_body.as_slice())
            {
                let value = |arm: &Option<Box<Expr>>| {
                    arm.as_deref().cloned().unwrap_or_else(|| constant(None))
                };
                let expr = ternary(test, value(if_true), value(if_false));
                return Ok((return_stmt(expr, false), next));
            }
        }
        Ok((if_stmt(test, then_body, else_body), next))
    }

    fn iterator_return_guard(&self, branch: usize, body: usize, other: usize, end: usize) -> bool {
        if !matches!(self.version, (3, 12..=14)) || other >= end {
            return false;
        }
        let latch = self.skip_transparent(body, other);
        let Some(region) = self.loops.last() else {
            return false;
        };
        // The false edge falls through to the implicit latch, before the
        // out-of-line return. An explicit continue can extend the protected range.
        region.iterator
            && region.body_end == end
            && latch < other
            && self.op(latch) == Some(Op::JUMP_BACKWARD)
            && self.target(latch) == Some(region.header)
            && self.skip_transparent(latch + 1, other) == other
            && self.source_line_at(latch) == self.source_line_at(branch)
            && (other..end).all(|i| self.target(i).is_none())
            && self
                .last_branch_instruction(other..end)
                .is_some_and(|last| {
                    matches!(self.op(last), Some(Op::RETURN_VALUE | Op::RETURN_CONST))
                })
    }

    fn same_return_line(&self, then: Range<usize>, otherwise: Range<usize>) -> bool {
        let Some((left, right)) = self
            .last_branch_instruction(then)
            .zip(self.last_branch_instruction(otherwise))
        else {
            return false;
        };
        // All copies of a conditional expression's RETURN_VALUE refer to the
        // same return statement. Independent returns can have different joins.
        self.op(left) == Some(Op::RETURN_VALUE)
            && self.op(right) == Some(Op::RETURN_VALUE)
            && !self.returns_borrowed_local(right)
            && self
                .source_line_at(left)
                .is_some_and(|line| self.source_line_at(right) == Some(line))
    }

    fn explicit_else_continue(
        &self,
        branch: usize,
        then: Range<usize>,
        end: usize,
    ) -> Option<usize> {
        let other = self.skip_transparent(then.end, end);
        let tail = self.last_branch_instruction(then)?;
        let target = self.target(other)?;
        let line = self.instrs.get(other)?.starts_line?;
        let test_line = self.source_line_at(branch);
        (other < end
            && self.op(other).is_some_and(is_jump)
            && self.op(tail).is_some_and(is_jump)
            && Some(line) != test_line
            && self.target(tail) == Some(target)
            && self.active_loop_header(target))
        .then_some(other + 1)
    }

    fn legacy_else_continue(
        &self,
        branch: usize,
        start: usize,
        end: usize,
        header: usize,
    ) -> Option<usize> {
        if self.version != (3, 9) || end <= start {
            return None;
        }
        let test_line = self.source_line_at(branch)?;
        let exit = (start..end)
            .rev()
            .take_while(|&i| {
                self.op(i) == Some(Op::JUMP_BACKWARD) && self.target(i) == Some(header)
            })
            .find(|&i| {
                self.instrs.get(i).is_some_and(|ins| {
                    !ins.is_jump_target && ins.starts_line.is_some_and(|line| line > test_line)
                })
            })?;
        (start..exit).rev().find(|&i| {
            self.op(i) == Some(Op::JUMP_FORWARD)
                && self
                    .target(i)
                    .is_some_and(|target| target >= end && self.target(target) == Some(header))
        })?;
        Some(exit)
    }

    fn legacy_loop_latch(&self, end: usize) -> Option<usize> {
        let region = self.loops.last()?;
        (matches!(self.version, (3, 8 | 9))
            && region.body_end == end
            && self.op(end) == Some(Op::JUMP_BACKWARD)
            && self.target(end) == Some(region.header))
        .then_some(region.header)
    }

    fn read_condition(
        &mut self,
        index: usize,
        end: usize,
        stack: &SymbolicStack,
    ) -> DecodeResult<Option<Condition>> {
        if stack.count() == 0 {
            return Ok(None);
        }
        if let Some(result) = self.read_comparison_branch(index, end, stack)? {
            return Ok(Some(self.extend_condition(index, end, result)));
        }
        let Some(op) = self.op(index).filter(|&op| Op::is_conditional_jump(op)) else {
            return Ok(None);
        };
        let target = self.require_target(self.instruction(index)?)?;
        let value = stack.peek(0)?.clone();
        let condition = Condition {
            test: branch_test(value.clone(), op, false),
            body_start: index + 1,
            other_start: target,
            operands: 1,
        };
        if target < index
            && self.legacy_loop_latch(end) == Some(target)
            && let Some(guard) =
                self.legacy_continue_guard(index, end, target, value.clone(), op)?
        {
            return Ok(Some(guard));
        }
        if target <= index + 1 || target > end {
            return Ok(Some(condition));
        }
        if self.code.name == "<lambda>" {
            if let Some(result) =
                self.duplicated_lambda_condition(index, target, end, &condition)?
            {
                return Ok(Some(result));
            }
        }
        Ok(Some(self.extend_condition(index, end, condition)))
    }

    fn extend_condition(
        &mut self,
        index: usize,
        end: usize,
        mut condition: Condition,
    ) -> Condition {
        let body = self.skip_transparent(condition.body_start, end);
        let other = self.skip_transparent(condition.other_start, end);
        if body.min(other) <= index || body.max(other) > end {
            return condition;
        }
        // For a chain on the left of an `or`, the comparison's cleanup path
        // falls through into the next operand, before the success suite.
        let (mut cursor, taken, test) = if body < other {
            (body, other, invert(condition.test.clone()))
        } else {
            (other, body, condition.test.clone())
        };
        let mut decisions = BTreeMap::from([(
            index,
            Decision {
                test,
                taken,
                fallthrough: cursor,
            },
        )]);
        let mut frontier = BTreeSet::from([taken, cursor]);
        let legacy_latch = self.legacy_loop_latch(end);
        while decisions.len() < MAX_DEPTH && frontier.range((cursor + 1)..).next().is_some() {
            let bound = frontier.last().copied().unwrap_or(end).min(end);
            let mut jump = cursor;
            let entry_offset = self.instrs.get(cursor).map(|ins| ins.offset);
            while jump < bound
                && self.instrs.get(jump).is_some_and(|ins| {
                    // Both parts of a fused load carry the target's offset.
                    condition_operand(ins)
                        && (!ins.is_jump_target || Some(ins.offset) == entry_offset)
                })
            {
                jump += 1;
            }
            if jump >= bound {
                break;
            }
            let threaded_header =
                legacy_latch.filter(|_| self.source_line_at(index) == self.source_line_at(jump));
            let Some(mut decision) = self.read_forward_decision(cursor, jump, end, threaded_header)
            else {
                break;
            };
            let threaded = threaded_header == Some(decision.taken);
            if !((jump < decision.taken || threaded)
                && decision.taken <= end
                && jump < decision.fallthrough
                && decision.fallthrough <= end)
            {
                break;
            }
            if !self.op(jump).is_some_and(Op::is_conditional_jump)
                && decision.taken < decision.fallthrough
            {
                // A negated comparison chain can place the rejection suite
                // before its success path. Preserve that branch order.
                std::mem::swap(&mut decision.taken, &mut decision.fallthrough);
                decision.test = invert(decision.test);
            }
            let taken = if threaded {
                decision.taken
            } else {
                self.skip_transparent(decision.taken, end)
            };
            let mut fallthrough = self.skip_transparent(decision.fallthrough, end);
            if !self.op(jump).is_some_and(Op::is_conditional_jump)
                && fallthrough < bound
                && bound < taken
                && self
                    .same_terminal_branch(fallthrough, bound, end)
                    .is_ok_and(|same| same)
            {
                // A later comparison chain can have a private copy of the
                // successful return before the earlier chain's copy.
                fallthrough = bound;
            }
            let (fallthrough, next) = self
                .conditional_arm_join(fallthrough, end, &decisions)
                .unwrap_or((fallthrough, fallthrough));
            let fallthrough_test = invert(decision.test.clone());
            decisions.insert(
                cursor,
                Decision {
                    test: decision.test,
                    taken,
                    fallthrough,
                },
            );
            frontier.remove(&cursor);
            frontier.extend([taken, fallthrough]);
            if let Some(other) = frontier
                .iter()
                .copied()
                .find(|&i| i != fallthrough)
                .filter(|_| frontier.len() == 2)
            {
                let combined = if self.skip_transparent(condition.body_start, end) == cursor
                    && self.skip_transparent(condition.other_start, end) == taken
                {
                    Some(combine_bool(
                        "and",
                        condition.test.clone(),
                        fallthrough_test,
                    ))
                } else {
                    condition_expression(&decisions, index, fallthrough, other, 0)
                };
                if let Some(test) = combined {
                    condition = Condition {
                        test,
                        body_start: fallthrough,
                        other_start: other,
                        operands: condition.operands,
                    };
                }
            }
            cursor = next;
        }
        condition
    }

    fn legacy_continue_guard(
        &mut self,
        index: usize,
        end: usize,
        header: usize,
        value: Expr,
        op: i32,
    ) -> DecodeResult<Option<Condition>> {
        let mut test = branch_test(value, op, true);
        let test_line = self.source_line_at(index);
        let mut cursor = index + 1;
        for _ in 1..MAX_DEPTH {
            let branch = self.condition_operand_end(cursor, end);
            let Some(op) = self.op(branch).filter(|&op| Op::is_conditional_jump(op)) else {
                break;
            };
            if branch >= end || self.source_line_at(branch) != test_line {
                break;
            }
            let Some(destination) = self.target(branch) else {
                break;
            };
            let fallthrough = self.skip_transparent(branch + 1, end);
            let last = destination > fallthrough
                && destination == self.skip_transparent(fallthrough + 1, end)
                && self.op(fallthrough) == Some(Op::JUMP_BACKWARD)
                && self.target(fallthrough) == Some(header)
                && self.source_line_at(fallthrough) != test_line;
            if !last && destination != header {
                break;
            }
            let Some(operand) = self.evaluate_expression(cursor..branch)? else {
                break;
            };
            test = combine_bool("or", test, branch_test(operand, op, !last));
            if last {
                return Ok(Some(Condition {
                    test,
                    body_start: fallthrough,
                    other_start: destination,
                    operands: 1,
                }));
            }
            cursor = fallthrough;
        }
        if cursor > index + 1 && cursor < end {
            // The tests share the loop header as a rejection target. No
            // separate continue is needed for the fallthrough suite.
            return Ok(Some(Condition {
                test: invert(test),
                body_start: cursor,
                other_start: header,
                operands: 1,
            }));
        }
        Ok(None)
    }

    fn duplicated_lambda_condition(
        &mut self,
        index: usize,
        other: usize,
        end: usize,
        condition: &Condition,
    ) -> DecodeResult<Option<Condition>> {
        let first = self.condition_operand_end(index + 1, other);
        let Some(failure) = self.target(first).filter(|&at| other < at && at < end) else {
            return Ok(None);
        };
        let second = self.condition_operand_end(other, failure);
        if first >= other
            || second >= failure
            || self.target(second) != Some(failure)
            || ![first, second]
                .into_iter()
                .all(|at| self.op(at).is_some_and(Op::is_conditional_jump))
            || !self
                .last_branch_instruction(first + 1..other)
                .and_then(|at| self.op(at))
                .is_some_and(|op| matches!(op, Op::RETURN_VALUE | Op::RETURN_CONST))
        {
            return Ok(None);
        }
        // CPython can copy the success return into both arms of the test.
        let tail = |range| {
            self.instrs
                .get(range)
                .into_iter()
                .flatten()
                .filter(|ins: &&Instruction| !transparent(ins.op_code))
        };
        let mut right = tail(second + 1..failure);
        for left in tail(first + 1..other) {
            let Some(next) = right.next() else {
                return Ok(None);
            };
            if !self.same_branch_tail(left, next)? {
                return Ok(None);
            }
        }
        if right.next().is_some() {
            return Ok(None);
        }
        let Some(left) = self.read_forward_decision(index + 1, first, end, None) else {
            return Ok(None);
        };
        let Some(right) = self.read_forward_decision(other, second, end, None) else {
            return Ok(None);
        };
        Ok(Some(Condition {
            test: ternary(
                condition.test.clone(),
                invert(left.test),
                invert(right.test),
            ),
            body_start: right.fallthrough,
            other_start: failure,
            operands: 1,
        }))
    }

    fn comparison_link(&self, index: usize, end: usize) -> Option<ComparisonLink> {
        let modern = self.op(index) == Some(Op::SWAP)
            && self.arg(index) == Some(2)
            && self.op(index + 1) == Some(Op::COPY)
            && self.arg(index + 1) == Some(2);
        let legacy = self.op(index) == Some(Op::LEGACY_DUP_TOP)
            && self.op(index + 1) == Some(Op::LEGACY_ROT_THREE);
        if !(modern || legacy) || index + 3 >= end {
            return None;
        }
        let compare = self
            .instrs
            .get(index + 2)
            .filter(|ins| is_compare(ins.op_code))?;
        let copy = self.skip_transparent(index + 3, end);
        let copies_result = self.is_copy_top(copy);
        let jump = if copies_result {
            self.skip_transparent(copy + 1, end)
        } else {
            copy
        };
        if jump >= end || self.op(jump) != Some(Op::POP_JUMP_IF_FALSE) {
            return None;
        }
        let mut next = jump + 1;
        if copies_result {
            let pop = self.skip_transparent(next, end);
            if pop >= end || self.op(pop) != Some(Op::POP_TOP) {
                return None;
            }
            next = pop + 1;
        }
        Some(ComparisonLink {
            op: compare_operator(compare),
            jump,
            next,
            copies_result,
        })
    }

    fn comparison_chain(
        &mut self,
        first: ComparisonLink,
        end: usize,
        stack: &SymbolicStack,
    ) -> DecodeResult<(Expr, usize)> {
        let mut comparators = vec![(first.op, stack.peek(0)?.clone())];
        let mut cursor = first.next;
        let mut operands = SymbolicStack::default();
        let mut statements = Vec::new();
        while cursor < end {
            if let Some(link) = self
                .comparison_link(cursor, end)
                .filter(|link| link.copies_result == first.copies_result)
            {
                comparators.push((link.op, operands.pop()?));
                cursor = link.next;
            } else if let Some(ins) = self
                .instrs
                .get(cursor)
                .filter(|ins| is_compare(ins.op_code))
            {
                comparators.push((compare_operator(ins), operands.pop()?));
                return Ok((
                    Expr::CompareExpr {
                        left: Box::new(stack.peek(1)?.clone()),
                        comparators,
                    },
                    cursor + 1,
                ));
            } else if let Some((value, next)) = self.try_walrus(cursor, end, &mut operands)? {
                operands.push_checked(value)?;
                cursor = next;
            } else {
                self.execute_instruction(cursor, &mut operands, &mut statements)?;
                if !statements.is_empty() {
                    break;
                }
                cursor += 1;
            }
        }
        Err(fail("chained comparison final operand missing"))
    }

    pub(super) fn try_chained_comparison(
        &mut self,
        index: usize,
        end: usize,
        stack: &mut SymbolicStack,
    ) -> Recognition<Expr> {
        let Some(link) = self
            .comparison_link(index, end)
            .filter(|link| link.copies_result && stack.count() >= 2)
        else {
            return Ok(None);
        };
        let exit = self.require_target(self.instruction(link.jump)?)?;
        if exit <= link.next || exit >= end {
            return Ok(None);
        }
        let (value, after_compare) = self.comparison_chain(link, exit, stack)?;
        let jump = self.skip_transparent(after_compare, exit);
        let next = if self.op(jump) == Some(Op::JUMP_FORWARD) {
            self.require_target(self.instruction(jump)?)?
        } else {
            self.skip_ops(exit, end, &[Op::SWAP, Op::POP_TOP, Op::LEGACY_ROT_TWO])
                .max(after_compare)
        };
        if next > end {
            return Ok(None);
        }
        stack.pop_count(2)?;
        Ok(Some((value, next)))
    }

    /// Reads the test, final branch, and early rejection entry of a comparison chain.
    pub(super) fn comparison_branch_parts(
        &mut self,
        index: usize,
        end: usize,
        stack: &SymbolicStack,
    ) -> DecodeResult<Option<(Expr, usize, usize)>> {
        let Some(link) = self
            .comparison_link(index, end)
            .filter(|link| !link.copies_result && stack.count() >= 2)
        else {
            return Ok(None);
        };
        let first_failure = self.require_target(self.instruction(link.jump)?)?;
        if first_failure <= link.next {
            return Ok(None);
        }
        let (test, next) = self.comparison_chain(link, first_failure.min(end), stack)?;
        let branch = self.skip_transparent(next, end);
        Ok(
            (branch < end && self.op(branch).is_some_and(Op::is_conditional_jump)).then_some((
                test,
                branch,
                first_failure,
            )),
        )
    }

    fn read_comparison_branch(
        &mut self,
        index: usize,
        end: usize,
        stack: &SymbolicStack,
    ) -> DecodeResult<Option<Condition>> {
        let Some((test, branch, first_failure)) =
            self.comparison_branch_parts(index, end, stack)?
        else {
            return Ok(None);
        };
        let final_branch = self.instruction(branch)?;
        let op = final_branch.op_code;
        let jump = self.require_target(final_branch)?;
        let fallthrough = self.skip_ops(branch + 1, end, BRANCH_PADDING);
        let fallthrough =
            if self.op(fallthrough) == Some(Op::JUMP_FORWARD) && fallthrough < first_failure {
                self.require_target(self.instruction(fallthrough)?)?
            } else {
                fallthrough
            };
        let (body_start, other_start) = if op == Op::POP_JUMP_IF_TRUE {
            (jump, fallthrough)
        } else {
            (fallthrough, jump)
        };
        let cleanup = self.skip_ops(
            first_failure,
            end,
            &[
                Op::NOP,
                Op::NOT_TAKEN,
                Op::EXTENDED_ARG,
                Op::POP_TOP,
                Op::SWAP,
            ],
        );
        let cleaned = self.resolve_forward_jump(cleanup);
        let iterator_header = self.loops.last().filter(|region| region.iterator);
        let repeats_iterator = |at| {
            iterator_header.is_some_and(|region| {
                at == region.header
                    || (self.op(at).is_some_and(Op::is_relative_backward_jump)
                        && self.target(at) == Some(region.header))
            })
        };
        let both_repeat = repeats_iterator(cleaned) && repeats_iterator(other_start);
        if both_repeat && other_start < first_failure {
            // A comparison at the tail of a for suite can have two private
            // rejection latches before an out-of-line success suite.
            let body_start = self.resolve_forward_jump(body_start);
            if cleaned < body_start
                && iterator_header.is_some_and(|region| region.body_end == end)
                && self.skip_transparent(cleaned + 1, body_start) == body_start
                && self
                    .last_branch_instruction(body_start..end)
                    .is_some_and(|last| self.op(last).is_some_and(is_terminal))
            {
                return Ok(Some(Condition {
                    test,
                    body_start,
                    other_start: end,
                    operands: 2,
                }));
            }
        }
        let other_start = if other_start == first_failure
            || other_start == cleanup
            || other_start == cleaned
            || self.skip_transparent(other_start, end) == cleaned
        {
            cleaned
        } else if both_repeat && body_start < other_start {
            other_start
        } else if self.version >= (3, 10) && self.same_terminal_branch(other_start, cleaned, end)? {
            // The compiler copied a terminal rejection into the cleanup path.
            if op == Op::POP_JUMP_IF_TRUE {
                cleaned
            } else {
                other_start
            }
        } else {
            return Ok(None);
        };
        Ok(Some(Condition {
            test,
            body_start,
            other_start: self.skip_ops(other_start, end, BRANCH_PADDING),
            operands: 2,
        }))
    }

    fn same_terminal_branch(&self, first: usize, second: usize, end: usize) -> DecodeResult<bool> {
        let start = first.min(second);
        let other = first.max(second);
        let tail = |range: Range<usize>| {
            self.instrs
                .get(range)
                .into_iter()
                .flatten()
                .enumerate()
                .filter(|(_, ins)| !transparent(ins.op_code))
        };
        for ((left, a), (right, b)) in tail(start..other).zip(tail(other..end)).take(MAX_DEPTH) {
            if !self.same_branch_tail(a, b)? {
                break;
            }
            if is_terminal(a.op_code) {
                let line = self.source_line_at(start + left);
                return Ok(line.is_some() && line == self.source_line_at(other + right));
            }
        }
        Ok(false)
    }

    pub(super) fn try_loop(
        &mut self,
        index: usize,
        end: usize,
        stack: &mut SymbolicStack,
    ) -> Recognition<Vec<Stmt>> {
        if let Some(region) = self.iterator_region(index, end) {
            if stack.count() > 0 {
                return self.decompile_for(region, end, stack);
            }
        }
        if let Some(result) = self.try_while(index, end, stack)? {
            return Ok(Some(result));
        }
        Ok(self
            .try_while_true(index, end, stack)?
            .map(|(statement, next)| (vec![statement], next)))
    }

    fn iterator_region(&self, index: usize, end: usize) -> Option<IteratorRegion> {
        let opcode = self.skip_ops(index, end, &[Op::EXTENDED_ARG]);
        if opcode >= end {
            return None;
        }
        let (header, binding, exhausted, is_async) = match self.op(opcode)? {
            // Back edges land on the EXTENDED_ARG, before the FOR_ITER itself.
            Op::FOR_ITER => (index, opcode + 1, self.target(opcode)?, false),
            Op::GET_AITER => {
                let header = self.skip_transparent(opcode + 1, end);
                let next = if self.op(header) == Some(Op::LEGACY_SETUP_FINALLY) {
                    header + 1
                } else {
                    header
                };
                if self.op(next) != Some(Op::GET_ANEXT) {
                    return None;
                }
                let exhausted = self.async_iteration_end(next, end)?;
                let binding = self.send_completion(next + 1, exhausted)?;
                (header, binding, exhausted, true)
            }
            _ => return None,
        };
        (header < binding && binding < exhausted && exhausted <= end).then_some(IteratorRegion {
            header,
            binding,
            exhausted,
            is_async,
        })
    }

    pub(super) fn async_iteration_end(&self, header: usize, end: usize) -> Option<usize> {
        let offset = self.instrs.get(header)?.offset;
        let handler = self
            .code
            .exception_table
            .iter()
            .find(|entry| entry.encloses(offset))
            .and_then(|entry| self.index_of(entry.target));
        if let Some(handler) =
            handler.filter(|&handler| self.op(handler) == Some(Op::END_ASYNC_FOR))
        {
            return Some(handler);
        }
        (header + 1..end).find(|&i| self.op(i) == Some(Op::END_ASYNC_FOR))
    }

    fn decompile_for(
        &mut self,
        region: IteratorRegion,
        end: usize,
        stack: &mut SymbolicStack,
    ) -> Recognition<Vec<Stmt>> {
        let IteratorRegion {
            header,
            binding,
            exhausted,
            is_async,
        } = region;
        let Some((target, start)) = self.parse_target(binding, exhausted, 0)? else {
            return Err(fail("unrecognized iteration target"));
        };
        let mut latch = exhausted;
        if let Some(last) = (start..exhausted).rev().find(|&i| {
            self.op(i).is_some_and(Op::is_relative_backward_jump)
                && self.target(i) == Some(header)
                && self.is_iterator_latch_tail(i, exhausted, is_async)
        }) {
            latch = last;
        }
        let mut normal_exit = self.skip_ops(exhausted, end, &[Op::END_FOR, Op::END_ASYNC_FOR]);
        if is_async && self.op(normal_exit) == Some(Op::JUMP_FORWARD) {
            normal_exit = self.resolve_forward_jump(normal_exit).min(end);
        }
        let outer_latch = (start..latch)
            .filter_map(|i| {
                self.target(i).filter(|&target| {
                    self.op(i).is_some_and(Op::is_relative_backward_jump)
                        && target < header
                        && self.active_loop_header(target)
                })
            })
            .max();
        let mut exit =
            outer_latch.unwrap_or_else(|| self.loop_exit(start..latch, normal_exit, end));
        let inlined = if outer_latch.is_none() && exit == normal_exit {
            self.iterator_break_resume(start..latch, normal_exit..end)
        } else {
            None
        };
        if let Some(resume) = inlined {
            exit = resume;
        }
        let moved_return = if !is_async && exit == normal_exit && inlined.is_none() {
            self.moved_iterator_return(start..exhausted, latch, normal_exit..end)
        } else {
            None
        };
        let iterator = Box::new(stack.pop()?);
        let body_end = if latch < exhausted
            && self
                .instrs
                .get(latch)
                .is_some_and(|ins| ins.is_jump_target && ins.starts_line.is_some())
        {
            latch + 1
        } else {
            latch
        };
        let active = LoopRegion {
            header,
            body: header,
            body_end,
            exit: Some(exit),
            break_at: moved_return.as_ref().map(|(marker, _)| *marker),
            iterator: true,
            inlined_break: inlined.is_some(),
            terminal_break: false,
        };
        let mut body = self.decompile_loop_body(start..body_end, active, stack)?;
        if matches!(body.last(), Some(Stmt::ContinueStmt)) {
            body.pop();
        }
        let next = if moved_return.is_some() {
            end
        } else if let Some(latch) = outer_latch {
            (normal_exit..end)
                .find(|&i| {
                    self.target(i) == Some(latch)
                        && self.op(i).is_some_and(Op::is_relative_backward_jump)
                })
                .unwrap_or_else(|| {
                    // The outer back edge itself is normally outside the
                    // body range. Its preceding statements are the inner else.
                    if self.target(end) == Some(latch) && self.op(end) == Some(Op::JUMP_BACKWARD) {
                        end
                    } else {
                        normal_exit
                    }
                })
        } else {
            exit
        };
        let mut else_body = self.decompile_range(normal_exit..next, &mut stack.clone())?;
        if moved_return.is_some() && !matches!(else_body.last(), Some(Stmt::ReturnStmt { .. })) {
            else_body.push(return_stmt(constant(None), false));
        }
        let mut statements = vec![Stmt::ForStmt {
            target: Box::new(target),
            iterator,
            body,
            else_body,
            is_async,
        }];
        if let Some((_, continuation)) = moved_return {
            statements.extend(self.decompile_range(continuation, &mut stack.clone())?);
        }
        Ok(Some((statements, next)))
    }

    fn moved_iterator_return(
        &self,
        body: Range<usize>,
        latch: usize,
        exhausted: Range<usize>,
    ) -> Option<(usize, Range<usize>)> {
        let mut normal = self.skip_transparent(exhausted.start, exhausted.end);
        if self.version == (3, 13) && self.op(normal) == Some(Op::POP_TOP) {
            normal += 1;
        }
        let normal_line = self.instrs.get(normal)?.starts_line?;
        let after = self.constant_return_end(normal, exhausted.end)?;
        if !self.is_implicit_none_return(normal..after)
            || self.skip_transparent(after, exhausted.end) != exhausted.end
        {
            return None;
        }

        // CPython can move the return after the loop beside the break's cleanup.
        // Its line still follows the exhausted path's return, even in that layout.
        body.clone().find_map(|marker| {
            let instruction = self.instrs.get(marker)?;
            if instruction.op_code != Op::POP_TOP || instruction.starts_line? >= normal_line {
                return None;
            }
            let limit = if marker < latch { latch } else { body.end };
            let mut start = self.skip_transparent(marker + 1, limit);
            if self.version >= (3, 15) && self.op(start) == Some(Op::POP_TOP) {
                start = self.skip_transparent(start + 1, limit);
            }
            let value = self.instrs.get(start)?;
            if start + 1 >= limit
                || value.starts_line? <= normal_line
                || !matches!(value.op_code, Op::LOAD_FAST | Op::LOAD_FAST_CHECK)
                || self.op(start + 1) != Some(Op::RETURN_VALUE)
                || self.skip_transparent(start + 2, limit) != limit
            {
                return None;
            }
            Some((marker, start..start + 2))
        })
    }

    fn is_iterator_latch_tail(&self, latch: usize, end: usize, is_async: bool) -> bool {
        let mut next = self.skip_transparent(latch + 1, end);
        while is_async && next < end && self.op(next) == Some(Op::CLEANUP_THROW) {
            next = self.skip_transparent(next + 1, end);
            if next < end && self.op(next).is_some_and(Op::is_relative_backward_jump) {
                if !self
                    .target(next)
                    .is_some_and(|target| target <= latch && self.op(target) == Some(Op::END_SEND))
                {
                    return false;
                }
                next = self.skip_transparent(next + 1, end);
            }
        }
        next == end
    }

    fn iterator_break_resume(
        &self,
        body: Range<usize>,
        continuation: Range<usize>,
    ) -> Option<usize> {
        for index in body.clone().filter(|&i| self.op(i) == Some(Op::POP_TOP)) {
            if let Some(resume) = continuation.clone().find(|&resume| {
                self.iterator_break_tail(index, body.end, resume, continuation.end)
                    .is_some()
            }) {
                return Some(resume);
            }
        }
        None
    }

    pub(super) fn inlined_iterator_break(&self, index: usize, end: usize) -> Option<usize> {
        let region = self.loops.last().filter(|region| region.inlined_break)?;
        let after = self.iterator_break_tail(index, end, region.exit?, self.instrs.len())?;
        Some(self.after_terminal(after - 1, end))
    }

    fn iterator_break_tail(
        &self,
        marker: usize,
        end: usize,
        resume: usize,
        limit: usize,
    ) -> Option<usize> {
        if self.op(marker) != Some(Op::POP_TOP) {
            return None;
        }
        let start = self.skip_transparent(marker + 1, end);
        let line = self.instrs.get(start)?.starts_line;
        if start >= end || self.instrs.get(resume)?.starts_line != line {
            return None;
        }
        if line.is_none() {
            return self.matching_none_return(start, end, resume, limit);
        }
        if self.instrs.get(marker)?.starts_line == line {
            return None;
        }
        let mut left = start;
        let mut right = resume;
        for _ in 0..MAX_DEPTH {
            if left >= end || right >= limit {
                break;
            }
            let a = self.instrs.get(left)?;
            let b = self.instrs.get(right)?;
            let fast = matches!(a.op_code, Op::LOAD_FAST | Op::LOAD_FAST_CHECK)
                && matches!(b.op_code, Op::LOAD_FAST | Op::LOAD_FAST_CHECK);
            if (a.op_code != b.op_code && !fast)
                || a.arg_repr != b.arg_repr
                || a.op_arg != b.op_arg
                || a.target_offset.is_some()
                || b.target_offset.is_some()
                || a.op_code == Op::PUSH_EXC_INFO
            {
                break;
            }
            if is_terminal(a.op_code) {
                return Some(left + 1);
            }
            left = self.skip_transparent(left + 1, end);
            right = self.skip_transparent(right + 1, limit);
        }
        None
    }

    fn loop_exit(&self, body: Range<usize>, normal_exit: usize, end: usize) -> usize {
        body.filter_map(|i| {
            self.target(i).filter(|&target| {
                self.op(i).is_some_and(is_jump) && target > normal_exit && target <= end
            })
        })
        .max()
        .unwrap_or(normal_exit)
    }

    fn active_loop_header(&self, target: usize) -> bool {
        self.loops
            .iter()
            .any(|region| target == region.header || target == region.body)
    }

    fn try_while(
        &mut self,
        index: usize,
        end: usize,
        stack: &mut SymbolicStack,
    ) -> Recognition<Vec<Stmt>> {
        if stack.count() == 0 || !self.op(index).is_some_and(Op::is_conditional_jump) {
            return Ok(None);
        }
        let Some(mut condition) = self.read_condition(index, end, stack)? else {
            return Ok(None);
        };
        if let Some(outer) = self.loops.last()
            && self.split_while_exit(index, end) == Some(outer.header)
        {
            condition = Condition {
                test: branch_test(
                    stack.peek(0)?.clone(),
                    self.instruction(index)?.op_code,
                    true,
                ),
                body_start: self.require_target(self.instruction(index)?)?,
                other_start: outer.header,
                operands: 1,
            };
        }
        let threaded = self.threaded_while(index, end, &condition);
        let exhausted = threaded.map_or(condition.other_start, |(latch, _)| latch + 1);
        if exhausted <= index + 1 || exhausted > end {
            return Ok(None);
        }
        let Some((latch, header, mut body_start)) = self.find_while_latch(index, exhausted) else {
            return Ok(None);
        };
        if condition.body_start <= latch
            && (threaded.is_some()
                || self.skip_transparent(condition.other_start, exhausted) == exhausted)
        {
            body_start = condition.body_start;
        }
        if body_start > latch || condition.body_start > latch {
            return Ok(None);
        }
        stack.pop_count(condition.operands)?;
        let exit = self.loop_exit(body_start..latch, exhausted, end);
        let inlined = self
            .inlined_loop_break(body_start..latch, exhausted..end)
            .or_else(|| {
                // The normal back edge can precede an inlined copy of the break's continuation.
                self.op(latch)
                    .filter(|&op| Op::is_relative_backward_jump(op))?;
                self.inlined_loop_break(latch + 1..exhausted, exhausted..end)
                    .filter(|&(marker, _)| {
                        marker == latch + 1
                            && self.instruction(marker).is_ok_and(|ins| ins.is_jump_target)
                    })
            });
        let (break_at, exit) = inlined.map_or((None, exit), |(marker, resume)| {
            (Some(marker), exit.max(resume))
        });
        let sunk = (break_at.is_none() && exit == exhausted && threaded.is_none())
            .then(|| self.sunk_while_break(body_start..latch, exhausted..end))
            .flatten();
        let loop_exit = sunk.as_ref().map_or(exit, |(marker, _)| *marker);
        let break_at = break_at
            .or_else(|| sunk.as_ref().map(|(marker, _)| *marker))
            .or_else(|| self.while_break_marker(latch, header, exhausted));
        let region = LoopRegion {
            header,
            body: body_start,
            body_end: latch,
            exit: Some(threaded.map_or(loop_exit, |(_, target)| target)),
            break_at,
            iterator: false,
            inlined_break: false,
            terminal_break: false,
        };
        let mut body = self.decompile_loop_body(body_start..latch, region, stack)?;
        if matches!(body.last(), Some(Stmt::ContinueStmt)) {
            body.pop();
        }
        let next = if sunk.is_some() { end } else { exit };
        let else_body = self.decompile_range(exhausted..next, &mut stack.clone())?;
        let mut statements = vec![Stmt::WhileStmt {
            condition: Box::new(condition.test),
            body,
            else_body,
        }];
        if let Some((_, continuation)) = sunk {
            statements.extend(self.decompile_range(continuation, &mut stack.clone())?);
        }
        Ok(Some((statements, next)))
    }

    fn threaded_while(
        &self,
        branch: usize,
        end: usize,
        condition: &Condition,
    ) -> Option<(usize, usize)> {
        // Both exhaustion and break of an inner while can be threaded to
        // the outer header. 3.14+ uses a separate jump for the false edge.
        let outer = self.loops.last()?;
        if !(matches!(self.version, (3, 8 | 9)) || self.version >= (3, 14))
            || condition.other_start != outer.header
            || end != outer.body_end
        {
            return None;
        }
        let latch = self.last_branch_instruction(condition.body_start..end)?;
        let header = self.target(latch)?;
        (self.op(latch) == Some(Op::JUMP_BACKWARD) && outer.header < header && header <= branch)
            .then_some((latch, outer.header))
    }

    fn split_while_exit(&self, branch: usize, end: usize) -> Option<usize> {
        if self.version < (3, 14) || self.op(branch) != Some(Op::POP_JUMP_IF_TRUE) {
            return None;
        }
        let jump = self.skip_transparent(branch + 1, end);
        let body = self.target(branch)?;
        (jump < body
            && body < end
            && self.op(jump) == Some(Op::JUMP_BACKWARD)
            && self.skip_transparent(jump + 1, body) == body)
            .then(|| self.target(jump))
            .flatten()
    }

    fn while_latch_threaded_to_inner(&self, branch: usize, end: usize) -> Option<usize> {
        if self.op(branch) != Some(Op::POP_JUMP_IF_FALSE) || self.version < (3, 14) {
            return None;
        }
        let last = self.last_branch_instruction(branch + 1..end)?;
        let inner = self.target(last)?;
        if self.op(last) != Some(Op::JUMP_BACKWARD) || !(branch < inner && inner < last) {
            return None;
        }
        let test = self.condition_operand_end(inner, last);
        let outer = self.split_while_exit(test, last)?;
        // There is no separate outer latch: the nested while's split pretest
        // sends exhaustion back to the outer pretest.
        (outer <= branch
            && !self.active_loop_header(outer)
            && self.condition_operand_end(outer, branch) == branch)
            .then_some(outer)
    }

    fn while_break_marker(&self, latch: usize, header: usize, exhausted: usize) -> Option<usize> {
        // 3.14+ can thread a break directly to a line marker after the latch,
        // leaving no jump instruction on that path.
        if self.version < (3, 14)
            || self.op(latch) != Some(Op::JUMP_BACKWARD)
            || self.target(latch) != Some(header)
        {
            return None;
        }
        let marker = self.skip_ops(latch + 1, exhausted, BRANCH_PADDING);
        self.instrs.get(marker).filter(|ins| {
            marker + 1 == exhausted
                && ins.op_code == Op::NOP
                && ins.is_jump_target
                && ins.starts_line.is_some()
        })?;
        Some(marker)
    }

    fn find_while_latch(&self, branch: usize, exhausted: usize) -> Option<(usize, usize, usize)> {
        if let Some(header) = self.while_latch_threaded_to_inner(branch, exhausted) {
            return Some((exhausted, header, branch + 1));
        }
        for latch in (branch + 1..exhausted).rev() {
            let ins = self.instrs.get(latch)?;
            let Some(target) = self
                .target(latch)
                .filter(|&target| target < latch && self.loop_jump(target).is_none())
            else {
                continue;
            };
            if Op::is_relative_backward_jump(ins.op_code) && target <= branch {
                return Some((latch, target, branch + 1));
            }
            if target <= branch
                || exhausted.saturating_sub(latch) > 5
                || self.op(self.skip_transparent(target, exhausted)) == Some(Op::FOR_ITER)
            {
                continue;
            }
            if !self.instrs.get(branch + 1..target)?.iter().all(|ins| {
                condition_operand(ins)
                    || (Op::is_conditional_jump(ins.op_code)
                        && self.index_of(ins.target_offset.unwrap_or(-1)).is_some_and(
                            |destination| {
                                destination == exhausted
                                    || (branch + 1..target).contains(&destination)
                            },
                        ))
            }) {
                continue;
            }
            if Op::is_conditional_jump(ins.op_code) {
                if let Some((header, start)) =
                    self.match_latch_operands(branch, latch, target, false)
                {
                    return Some((start, header, target));
                }
            } else if Op::is_relative_backward_jump(ins.op_code) {
                let test_branch = (target..latch)
                    .rev()
                    .find(|&i| !self.op(i).is_some_and(transparent))
                    .filter(|&i| self.op(i).is_some_and(Op::is_conditional_jump));
                let Some((test_branch, exit)) =
                    test_branch.and_then(|i| self.target(i).map(|exit| (i, exit)))
                else {
                    continue;
                };
                // The pretest and latch can have separate copies of the final
                // implicit return on 3.12–3.13.
                let duplicated_exit = matches!(self.version, (3, 12 | 13))
                    && exit == self.skip_transparent(latch + 1, exhausted)
                    && self
                        .matching_none_return(exit, exhausted, exhausted, self.instrs.len())
                        .is_some_and(|after| self.skip_transparent(after, exhausted) == exhausted);
                if (exit == exhausted || duplicated_exit)
                    && let Some((header, start)) =
                        self.match_latch_operands(branch, test_branch, target, duplicated_exit)
                {
                    return Some((start, header, target));
                }
            }
        }
        None
    }

    fn match_latch_operands(
        &self,
        branch: usize,
        bottom_branch: usize,
        body_start: usize,
        duplicated_exit: bool,
    ) -> Option<(usize, usize)> {
        let bottom_jumps_to_body = self.target(bottom_branch) == Some(body_start);
        // 3.12 and 3.13 lower a rotated `or` to an inverted forward test
        // that skips a separate back edge to the body.
        let split_backedge = |branch: usize| {
            if !matches!(self.version, (3, 12 | 13)) {
                return None;
            }
            let jump = self.skip_transparent(branch + 1, bottom_branch);
            (jump < bottom_branch
                && self.op(jump) == Some(Op::JUMP_BACKWARD)
                && self.target(jump) == Some(body_start)
                && self.target(branch) == Some(self.skip_transparent(jump + 1, bottom_branch)))
            .then_some(jump)
        };
        let top = self.instrs.get(..body_start)?.iter().enumerate().rev();
        let bottom = self
            .instrs
            .get(body_start..=bottom_branch)?
            .iter()
            .enumerate()
            .rev();
        let bottom = bottom.filter(|(offset, ins)| {
            let index = body_start + offset;
            !transparent(ins.op_code)
                && (ins.op_code != Op::JUMP_BACKWARD
                    || self
                        .last_branch_instruction(body_start..index)
                        .is_none_or(|branch| {
                            !self.op(branch).is_some_and(Op::is_conditional_jump)
                                || split_backedge(branch) != Some(index)
                        }))
        });
        let matches =
            top.filter(|(_, ins)| !transparent(ins.op_code))
                .zip(bottom)
                .enumerate()
                .take_while(|(position, ((a_index, a), (b_index, b)))| {
                    if Op::is_conditional_jump(a.op_code) {
                        if *position == 0 && bottom_jumps_to_body {
                            return opposite_branch(a.op_code, b.op_code);
                        }
                        if self.target(*a_index) == Some(body_start)
                            && split_backedge(body_start + b_index).is_some()
                        {
                            return opposite_branch(a.op_code, b.op_code);
                        }
                        return a.op_code == b.op_code
                            && ((*position == 0 && duplicated_exit)
                                || a.target_offset == b.target_offset
                                || self
                                    .target(*a_index)
                                    .and_then(|target| target.checked_sub(*a_index))
                                    .zip(self.target(body_start + b_index).and_then(|target| {
                                        target.checked_sub(body_start + b_index)
                                    }))
                                    .is_some_and(|(left, right)| left == right));
                    }
                    if a.op_code != b.op_code || a.arg_repr != b.arg_repr && !is_jump(a.op_code) {
                        return false;
                    }
                    if a.op_code == Op::JUMP_FORWARD {
                        // A ternary in the test has an internal jump to the
                        // value's join in each copy of the test.
                        let right = body_start + b_index;
                        return self
                            .target(*a_index)
                            .filter(|target| *target <= branch)
                            .and_then(|target| target.checked_sub(*a_index))
                            .zip(
                                self.target(right)
                                    .filter(|target| *target <= bottom_branch)
                                    .and_then(|target| target.checked_sub(right)),
                            )
                            .is_some_and(|(left, right)| left == right);
                    }
                    condition_operand(a)
                        || self.walrus_copy(*a_index, body_start)
                        || a_index
                            .checked_sub(1)
                            .is_some_and(|copy| self.walrus_copy(copy, body_start))
                });
        let (_, ((first, _), (other, _))) = matches.last()?;
        let prefixes = self
            .instrs
            .get(..first)?
            .iter()
            .rev()
            .take_while(|ins| ins.op_code == Op::EXTENDED_ARG)
            .count();
        (first < branch).then_some((first - prefixes, body_start + other))
    }

    fn inlined_loop_break(
        &self,
        body: Range<usize>,
        continuation: Range<usize>,
    ) -> Option<(usize, usize)> {
        let (marker, tail) = self.while_break_tail(body)?;
        let sequence = self.instrs.get(tail)?;
        continuation
            .clone()
            .find(|&candidate| {
                candidate
                    .checked_add(sequence.len())
                    .filter(|&end| end <= continuation.end)
                    .and_then(|end| self.instrs.get(candidate..end))
                    .is_some_and(|suffix| {
                        sequence.iter().zip(suffix).all(|(a, b)| {
                            a.op_code == b.op_code
                                && a.op_arg == b.op_arg
                                && a.arg_repr == b.arg_repr
                        })
                    })
            })
            .map(|resume| (marker, resume))
    }

    fn sunk_while_break(
        &self,
        mut body: Range<usize>,
        exhausted: Range<usize>,
    ) -> Option<(usize, Range<usize>)> {
        if self.version < (3, 10) {
            return None;
        }
        let normal = self.skip_transparent(exhausted.start, exhausted.end);
        let terminal = self.last_branch_instruction(normal..exhausted.end)?;
        if !self.op(terminal).is_some_and(is_terminal) || !self.branch_stays_in(exhausted.clone()) {
            return None;
        }
        // A terminating else suite makes the break the only path to the
        // continuation. CPython can move it to the break's line marker.
        let (marker, tail) = self.while_break_tail(body.clone()).or_else(|| {
            let (marker, tail) = self.while_break_tail(body.end + 1..exhausted.start)?;
            body.any(|i| self.target(i) == Some(marker))
                .then_some((marker, tail))
        })?;
        let normal_line = self.instrs.get(normal)?.starts_line?;
        let break_line = self.instrs.get(marker)?.starts_line?;
        let continuation_line = self.instrs.get(tail.start)?.starts_line?;
        (break_line < normal_line && self.source_line_at(terminal)? < continuation_line)
            .then_some((marker, tail))
    }

    fn while_break_tail(&self, body: Range<usize>) -> Option<(usize, Range<usize>)> {
        let terminal = body
            .clone()
            .rev()
            .find(|&i| self.op(i).is_some_and(|op| !transparent(op)))?;
        if !matches!(
            self.op(terminal),
            Some(Op::RETURN_VALUE | Op::RETURN_CONST | Op::RAISE_VARARGS)
        ) {
            return None;
        }
        let start = (body.start..terminal)
            .rev()
            .take_while(|&i| {
                self.instrs
                    .get(i)
                    .is_some_and(|ins| !transparent(ins.op_code) && condition_operand(ins))
            })
            .last()
            .unwrap_or(terminal);
        let marker = start
            .checked_sub(1)
            .filter(|&i| body.contains(&i) && self.op(i) == Some(Op::NOP))?;
        Some((marker, start..terminal + 1))
    }

    fn try_while_true(
        &mut self,
        index: usize,
        end: usize,
        stack: &SymbolicStack,
    ) -> Recognition<Stmt> {
        if !self.instruction(index)?.is_jump_target || self.active_loop_header(index) {
            return Ok(None);
        }
        let header = self.skip_ops(index, end, &[Op::EXTENDED_ARG]);
        if matches!(
            self.op(header),
            Some(Op::FOR_ITER | Op::GET_AITER | Op::GET_ANEXT | Op::SEND | Op::END_FOR)
        ) || self.op(header).is_some_and(Op::is_conditional_jump)
        {
            return Ok(None);
        }
        let latch = self.exception_loop_latch(index, end).or_else(|| {
            let mut backedges = (header + 1..end)
                .take_while(|&i| self.op(i) != Some(Op::PUSH_EXC_INFO))
                .filter(|&i| {
                    self.target(i) == Some(index)
                        && self.op(i).is_some_and(Op::is_relative_backward_jump)
                        && self.op(i - 1) != Some(Op::POP_EXCEPT)
                });
            let first = backedges.next()?;
            if self.op(header) == Some(Op::NOP) && self.version >= (3, 14) {
                // A split conditional in the body can jump back to this
                // marker before the actual latch.
                let branch = self.last_branch_instruction(header..first);
                if branch.is_some_and(|branch| self.split_while_exit(branch, end) == Some(index)) {
                    return backedges.last().or(Some(first));
                }
            }
            Some(first)
        });
        let Some(latch) = latch else {
            return Ok(None);
        };
        let test_line = self.instrs.get(header).and_then(|ins| ins.starts_line);
        for i in header..latch {
            let op = self.instruction(i)?.op_code;
            if Op::is_conditional_jump(op) {
                if self.target(i).is_some_and(|target| {
                    target >= latch
                        || (self.version < (3, 10)
                            && self
                                .loops
                                .last()
                                .is_some_and(|outer| target == outer.header)
                            && self.source_line_at(i) == test_line)
                }) || (self.source_line_at(i) == test_line
                    && self
                        .loops
                        .last()
                        .is_some_and(|outer| self.split_while_exit(i, latch) == Some(outer.header)))
                {
                    return Ok(None);
                }
                if test_line.is_none() || self.op(header) == Some(Op::NOP) {
                    break;
                }
                if self
                    .instrs
                    .get(i + 1)
                    .and_then(|ins| ins.starts_line)
                    .is_some_and(|line| Some(line) != test_line)
                {
                    break;
                }
            }
            if op == Op::PUSH_EXC_INFO {
                return Ok(None);
            }
            if (is_store(op)
                || matches!(
                    op,
                    Op::STORE_ATTR
                        | Op::STORE_SUBSCR
                        | Op::RETURN_VALUE
                        | Op::RETURN_CONST
                        | Op::RAISE_VARARGS
                ))
                && !(i > header
                    && (self.is_copy_top(i - 1)
                        || matches!(
                            self.op(i - 1),
                            Some(Op::LEGACY_DUP_TOP | Op::LEGACY_DUP_TOP_TWO)
                        )))
            {
                break;
            }
        }
        let exit = self.loop_exit(index..latch, latch + 1, end);
        let cleanup = self.skip_transparent(latch + 1, end);
        let terminal_break = self.version >= (3, 10)
            && self.code.name == "<module>"
            && end == self.instrs.len()
            && exit == latch + 1
            && (cleanup == end
                || (self.version >= (3, 12)
                    && self.instrs.get(cleanup).is_some_and(|ins| {
                        self.code
                            .exception_table
                            .iter()
                            .any(|entry| entry.target == ins.offset)
                    })
                    && self.is_comprehension_cleanup(cleanup..end)));
        let region = LoopRegion {
            header: index,
            body: index,
            body_end: latch,
            exit: Some(exit),
            break_at: None,
            iterator: false,
            inlined_break: false,
            terminal_break,
        };
        let body = self.decompile_loop_body(index..latch, region, stack)?;
        Ok(Some((
            Stmt::WhileStmt {
                condition: Box::new(constant(Some(Value::Bool(true)))),
                body,
                else_body: vec![],
            },
            if terminal_break { end } else { exit },
        )))
    }

    fn decompile_loop_body(
        &mut self,
        body: Range<usize>,
        region: LoopRegion,
        stack: &SymbolicStack,
    ) -> DecodeResult<Vec<Stmt>> {
        self.loops.push(region);
        let result = self.decompile_range(body, &mut stack.clone());
        self.loops.pop();
        result
    }
}

fn condition_expression(
    decisions: &BTreeMap<usize, Decision>,
    start: usize,
    yes: usize,
    no: usize,
    depth: usize,
) -> Option<Expr> {
    if depth >= MAX_DEPTH {
        return None;
    }
    let Decision {
        test,
        taken,
        fallthrough,
    } = decisions.get(&start)?;
    let (taken, fallthrough) = (*taken, *fallthrough);
    let recurse = |start| condition_expression(decisions, start, yes, no, depth + 1);
    match (taken, fallthrough) {
        (t, f) if t == yes && f == no => Some(test.clone()),
        (t, f) if t == no && f == yes => Some(invert(test.clone())),
        (t, f) if t == yes => Some(combine_bool("or", test.clone(), recurse(f)?)),
        (t, f) if f == no => Some(combine_bool("and", test.clone(), recurse(t)?)),
        (t, f) if t == no => Some(combine_bool("and", invert(test.clone()), recurse(f)?)),
        (t, f) if f == yes => Some(combine_bool("or", invert(test.clone()), recurse(t)?)),
        (t, f) => {
            if let Some(second) = decisions.get(&t) {
                if second.fallthrough == f && second.taken == yes {
                    return Some(combine_bool(
                        "or",
                        combine_bool("and", test.clone(), second.test.clone()),
                        recurse(f)?,
                    ));
                }
                if second.taken == f && second.fallthrough == yes {
                    return Some(combine_bool(
                        "or",
                        combine_bool("and", test.clone(), invert(second.test.clone())),
                        recurse(f)?,
                    ));
                }
            }
            if let Some(second) = decisions.get(&f) {
                if second.fallthrough == t && second.taken == yes {
                    return Some(combine_bool(
                        "or",
                        combine_bool("and", invert(test.clone()), second.test.clone()),
                        recurse(t)?,
                    ));
                }
                if second.taken == t && second.fallthrough == yes {
                    return Some(combine_bool(
                        "or",
                        combine_bool("and", invert(test.clone()), invert(second.test.clone())),
                        recurse(t)?,
                    ));
                }
            }
            let ends_at_branches = |i| {
                decisions.get(&i).is_some_and(|arm| {
                    let destinations = [arm.taken, arm.fallthrough];
                    destinations.contains(&yes) && destinations.contains(&no)
                })
            };
            if f < t && ends_at_branches(f) && ends_at_branches(t) {
                return Some(ternary(invert(test.clone()), recurse(f)?, recurse(t)?));
            }
            None
        }
    }
}

pub(super) fn branch_test(value: Expr, op: i32, taken: bool) -> Expr {
    match op {
        Op::POP_JUMP_IF_NONE => compare(value, if taken { "is" } else { "is not" }, constant(None)),
        Op::POP_JUMP_IF_NOT_NONE => {
            compare(value, if taken { "is not" } else { "is" }, constant(None))
        }
        Op::POP_JUMP_IF_TRUE if taken => value,
        Op::POP_JUMP_IF_FALSE if !taken => value,
        _ => invert(value),
    }
}

pub(super) fn invert(value: Expr) -> Expr {
    match value {
        Expr::UnaryExpr { op, operand } if op == "not" => *operand,
        Expr::CompareExpr {
            left,
            mut comparators,
        } if comparators.len() == 1 => {
            if let Some((op, _)) = comparators.first_mut() {
                let inverse = match op.as_str() {
                    "is" => "is not",
                    "is not" => "is",
                    "in" => "not in",
                    "not in" => "in",
                    _ => "",
                };
                if !inverse.is_empty() {
                    inverse.clone_into(op);
                    return Expr::CompareExpr { left, comparators };
                }
            }
            unary("not", Expr::CompareExpr { left, comparators })
        }
        value => unary("not", value),
    }
}

pub(super) fn combine_bool(op: &str, left: Expr, right: Expr) -> Expr {
    let mut values = Vec::new();
    for value in [left, right] {
        match value {
            Expr::BoolOpExpr {
                op: inner,
                values: items,
            } if inner == op => values.extend(items),
            value => values.push(value),
        }
    }
    Expr::BoolOpExpr {
        op: op.to_owned(),
        values,
    }
}

fn bool_operator(op: Option<i32>) -> &'static str {
    if op == Some(Op::POP_JUMP_IF_TRUE) {
        "or"
    } else {
        "and"
    }
}

fn if_stmt(condition: Expr, then_body: Vec<Stmt>, else_body: Vec<Stmt>) -> Stmt {
    Stmt::IfStmt {
        condition: Box::new(condition),
        then_body,
        else_body,
    }
}

fn ternary(condition: Expr, if_true: Expr, if_false: Expr) -> Expr {
    Expr::TernaryExpr {
        condition: Box::new(condition),
        if_true: Box::new(if_true),
        if_false: Box::new(if_false),
    }
}

fn is_assertion_load(ins: &Instruction) -> bool {
    ins.op_code == Op::LOAD_ASSERTION_ERROR
        || (matches!(ins.op_code, Op::LOAD_NAME | Op::LOAD_GLOBAL)
            && call_operand(ins).0 == "AssertionError")
}

fn transparent(op: i32) -> bool {
    matches!(op, Op::NOP | Op::NOT_TAKEN | Op::EXTENDED_ARG | Op::CACHE)
}

fn is_terminal(op: i32) -> bool {
    matches!(op, Op::RETURN_VALUE | Op::RETURN_CONST | Op::RAISE_VARARGS)
}

fn is_compare(op: i32) -> bool {
    matches!(op, Op::COMPARE_OP | Op::IS_OP | Op::CONTAINS_OP)
}

fn opposite_branch(a: i32, b: i32) -> bool {
    matches!(
        (a, b),
        (Op::POP_JUMP_IF_FALSE, Op::POP_JUMP_IF_TRUE)
            | (Op::POP_JUMP_IF_TRUE, Op::POP_JUMP_IF_FALSE)
            | (Op::POP_JUMP_IF_NONE, Op::POP_JUMP_IF_NOT_NONE)
            | (Op::POP_JUMP_IF_NOT_NONE, Op::POP_JUMP_IF_NONE)
    )
}

fn condition_operand(ins: &Instruction) -> bool {
    transparent(ins.op_code)
        || matches!(
            ins.op_code,
            Op::LOAD_CONST
                | Op::LOAD_FAST
                | Op::LOAD_FAST_CHECK
                | Op::LOAD_NAME
                | Op::LOAD_GLOBAL
                | Op::LOAD_DEREF
                | Op::LEGACY_LOAD_CLASSDEREF
                | Op::LOAD_ATTR
                | Op::PUSH_NULL
                | Op::BINARY_SUBSCR
                | Op::BINARY_SLICE
                | Op::BUILD_SLICE
                | Op::BINARY_OP
                | Op::UNARY_POSITIVE
                | Op::UNARY_NEGATIVE
                | Op::UNARY_NOT
                | Op::TO_BOOL
                | Op::UNARY_INVERT
                | Op::COMPARE_OP
                | Op::IS_OP
                | Op::CONTAINS_OP
                | Op::MAKE_FUNCTION
                | Op::CALL
                | Op::KW_NAMES
                | Op::LEGACY_CALL_FUNCTION_KW
                | Op::CALL_FUNCTION_EX
        )
}
