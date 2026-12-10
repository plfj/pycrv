//! Exception table regions, legacy exception blocks, and context managers.

use std::{
    cmp::Ordering,
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use super::structural_decompiler::{
    DecodeResult, MAX_DEPTH, Recognition, StructuralDecompiler, constant, fail, is_jump, is_store,
    operand_text, return_stmt,
};
use super::symbolic_stack::SymbolicStack;
use crate::ast::ast_nodes::{ExceptClause, ExprNode as Expr, StmtNode as Stmt, WithItem};
use crate::model::op_codes::OpCodes as Op;
use crate::verification::bytecode_comparer::BytecodeComparer;

const PADDING: &[i32] = &[Op::NOP, Op::NOT_TAKEN, Op::EXTENDED_ARG, Op::CACHE];
const EXIT_PADDING: &[i32] = &[
    Op::NOP,
    Op::NOT_TAKEN,
    Op::EXTENDED_ARG,
    Op::CACHE,
    Op::POP_TOP,
];

#[derive(Clone, Copy)]
struct ExceptionRegion {
    handler: usize,
    body_end: usize,
}

#[derive(Clone, Copy)]
enum ExitKind {
    ValueReturn,
    ConstantReturn,
    Break,
    Continue,
}

#[derive(Clone, Copy)]
pub(super) struct FinallyExit {
    completion: usize,
    after: usize,
    kind: ExitKind,
}

pub(super) type FinallyExits = BTreeMap<usize, FinallyExit>;

struct FinallyCopy {
    after: usize,
    overrides_return: bool,
    duplicated_return: Option<FinallyExit>,
    shared_tail_body: Option<Range<usize>>,
}

struct FinallyLayer {
    handler: usize,
    exceptional: Range<usize>,
    normal: Option<FinallyCopy>,
}

struct TerminalFinallyChain {
    protected: Range<usize>,
    layers: Vec<FinallyLayer>,
    exit: FinallyExit,
    next: usize,
}

#[derive(Clone, Copy)]
struct WithHeader {
    binding: usize,
    legacy_handler: Option<usize>,
    is_async: bool,
}

#[derive(Clone, Copy)]
struct WithCleanup {
    start: usize,
    after: usize,
}

struct Handlers {
    clauses: Vec<ExceptClause>,
    resume: Option<usize>,
    inlined_returns: Vec<(usize, Range<usize>)>,
    star_return: Option<Range<usize>>,
    loop_backedges: Vec<(usize, usize)>,
    end: usize,
}

enum HandlerContinuation {
    Jump(usize),
    InlinedReturn(Range<usize>),
    ImplicitLoopBackedge(usize),
}

struct HandlerHeader {
    exception_type: Option<Expr>,
    variable_name: Option<String>,
    start: usize,
    next: Option<usize>,
    is_star: bool,
}

impl StructuralDecompiler<'_> {
    pub(super) fn try_unprotected_finally(
        &mut self,
        index: usize,
        end: usize,
        stack: &SymbolicStack,
    ) -> Recognition<Vec<Stmt>> {
        if self.version < (3, 11) || self.op(index) != Some(Op::NOP) {
            return Ok(None);
        }
        let first = self.skip_transparent(index, end);
        let unprotected = self.unprotected_finally_layout(first, end);
        if self.op(index + 1) == Some(Op::NOP)
            && let Some(chain) = self.modern_terminal_finally_chain(
                first,
                end,
                unprotected.as_ref().map(|(handler, ..)| *handler),
            )
        {
            return self.read_terminal_finally_chain(chain, stack).map(Some);
        }
        let Some((handler, after, exceptional, copy)) = unprotected else {
            return Ok(None);
        };
        let mut body = Vec::new();
        let mut trailing = None;
        let next = if let Some(exit) = copy.duplicated_return {
            if self.code.name != "<module>" {
                body.push(self.finally_exit_statement(exit, &mut stack.clone())?);
            }
            after
        } else if copy.after == handler {
            if let Some(value) = self.discarded_finally_literal()? {
                body.push(return_stmt(value, false));
            }
            after
        } else if let Some(exit) = self.constant_finally_return(first, &copy, handler, false) {
            if self.skip_transparent(exit.after, handler) != handler {
                return Ok(None);
            }
            body.push(self.finally_exit_statement(exit, &mut stack.clone())?);
            after
        } else if exceptional.is_empty()
            && first == index + 2
            && self.op(index + 1) == Some(Op::NOP)
            && self.constant_return_end(first, handler) == Some(handler)
        {
            // An empty finally with a literal return in the try leaves a NOP
            // for the return's unwind and no jump around the dispatch.
            self.read_explicit_return(first..handler, &mut stack.clone(), &mut body)?;
            after
        } else if let Some(join) = self.target(copy.after).filter(|&join| {
            self.op(copy.after) == Some(Op::JUMP_FORWARD) && after <= join && join <= end
        }) {
            join
        } else if let Some(tail) = self.inlined_handler_return(copy.after, handler) {
            if self.skip_transparent(tail.end, handler) != handler {
                return Ok(None);
            }
            if !self.is_implicit_none_return(tail.clone()) {
                trailing = Some(tail);
            }
            after
        } else {
            return Ok(None);
        };
        self.active_handlers.insert(handler);
        let finally = self.read_finally_body(exceptional, Some(&copy), stack);
        self.active_handlers.remove(&handler);
        let mut statements = vec![attach_finally(body, finally?)];
        if let Some(tail) = trailing {
            statements.extend(self.decompile_range(tail, &mut stack.clone())?);
        }
        Ok(Some((statements, next)))
    }

    fn unprotected_finally_layout(
        &self,
        first: usize,
        end: usize,
    ) -> Option<(usize, usize, Range<usize>, FinallyCopy)> {
        // A pass or literal return can leave an exceptional copy that no instruction
        // targets. A handler inside the normal copy can precede that dispatch.
        let targets: BTreeSet<_> = self
            .code
            .exception_table
            .iter()
            .map(|entry| entry.target)
            .collect();
        (first + 1..end).find_map(|handler| {
            let ins = self.instrs.get(handler)?;
            if ins.op_code != Op::PUSH_EXC_INFO
                || targets.contains(&ins.offset)
                || self.active_handlers.contains(&handler)
            {
                return None;
            }
            let cleanup = self.handler_limit(handler);
            let after = self.skip_handler_end(cleanup);
            if after == cleanup || after > end {
                return None;
            }
            let exceptional = self.finally_range(handler);
            let copy = self
                .match_finally_copy(first, handler, exceptional.clone(), false)
                .or_else(|| {
                    self.match_duplicated_finally_return(first..handler, exceptional.clone(), false)
                })?;
            Some((handler, after, exceptional, copy))
        })
    }

    fn modern_terminal_finally_chain(
        &self,
        start: usize,
        end: usize,
        unprotected_handler: Option<usize>,
    ) -> Option<TerminalFinallyChain> {
        let region = if let Some(handler) = unprotected_handler {
            ExceptionRegion {
                handler,
                body_end: start,
            }
        } else {
            self.direct_exception_region(start, end)?
        };
        let mut parent = Some(self.handler_parent(region.handler)?);
        let mut handler = region.handler;
        let mut normal = region.body_end;
        let mut layers = Vec::new();
        // A return can run several normal finalizer copies back-to-back. Each
        // exceptional copy reraises through its cleanup into the next handler.
        for _ in 0..MAX_DEPTH {
            if self.active_handlers.contains(&handler) || self.is_except_handler(handler) {
                return None;
            }
            let exceptional = self.finally_range(handler);
            let copy =
                self.match_finally_copy(normal, region.handler, exceptional.clone(), false)?;
            if copy.overrides_return {
                return None;
            }
            normal = copy.after;
            let cleanup = self.handler_limit(handler);
            let after = self.skip_handler_end(cleanup);
            if after == cleanup || after > end {
                return None;
            }
            layers.push(FinallyLayer {
                handler,
                exceptional,
                normal: Some(copy),
            });
            let Some(next_handler) = parent else {
                return self.terminal_finally_plan(
                    start..region.body_end,
                    layers,
                    normal,
                    region.handler,
                    after,
                );
            };
            if next_handler != after {
                return None;
            }
            handler = next_handler;
            parent = self.handler_parent(handler);
        }
        None
    }

    fn terminal_finally_plan(
        &self,
        protected: Range<usize>,
        layers: Vec<FinallyLayer>,
        completion: usize,
        handler: usize,
        next: usize,
    ) -> Option<TerminalFinallyChain> {
        if self.code.name == "<module>"
            || self.is_class_body()
            || protected.clone().any(|index| {
                self.target(index)
                    .is_some_and(|target| !protected.contains(&target))
            })
        {
            return None;
        }
        let completion = self.skip_transparent(completion, handler);
        let (after, kind) = if let Some(after) = self.constant_return_end(completion, handler) {
            self.instrs.get(completion)?.arg_val.as_ref()?;
            (after, ExitKind::ConstantReturn)
        } else if !protected.is_empty() && self.op(completion) == Some(Op::RETURN_VALUE) {
            (completion + 1, ExitKind::ValueReturn)
        } else {
            return None;
        };
        (self.skip_transparent(after, handler) == handler).then_some(TerminalFinallyChain {
            protected,
            layers,
            exit: FinallyExit {
                completion,
                after,
                kind,
            },
            next,
        })
    }

    fn read_terminal_finally_chain(
        &mut self,
        chain: TerminalFinallyChain,
        stack: &SymbolicStack,
    ) -> DecodeResult<(Vec<Stmt>, usize)> {
        let mut body_stack = stack.clone();
        for layer in &chain.layers {
            self.active_handlers.insert(layer.handler);
        }
        let result = (|| {
            let mut body = self.decompile_range(chain.protected, &mut body_stack)?;
            if matches!(chain.exit.kind, ExitKind::ValueReturn)
                && body_stack.count() <= stack.count()
            {
                return Err(fail("nested finalizers lost their pending return value"));
            }
            body.push(self.finally_exit_statement(chain.exit, &mut body_stack)?);
            for layer in &chain.layers {
                let exceptional = layer.exceptional.clone();
                let finally = if self.version < (3, 11) {
                    self.read_finally_range(exceptional, true, stack)?
                } else {
                    self.read_finally_body(exceptional, layer.normal.as_ref(), stack)?
                };
                body = vec![attach_finally(body, finally)];
            }
            Ok((body, chain.next))
        })();
        for layer in &chain.layers {
            self.active_handlers.remove(&layer.handler);
        }
        result
    }

    pub(super) fn skip_inline_exit_cleanup(&self, index: usize, end: usize) -> Option<usize> {
        let returned = self.skip_iterator_return_cleanup(index, end);
        if returned != index {
            return Some(returned);
        }
        if let Some(next) = self.skip_iterator_break_cleanup(index, end) {
            return Some(next);
        }
        if self.op(index) == Some(Op::LEGACY_POP_BLOCK) {
            let next = self.skip_transparent(index + 1, end);
            if next < end && self.op(next).is_some_and(is_abrupt_exit) {
                return Some(next);
            }
        }
        if self.with_depth == 0
            || !matches!(
                self.op(index),
                Some(Op::LOAD_CONST | Op::SWAP | Op::LEGACY_POP_BLOCK | Op::LEGACY_ROT_TWO)
            )
        {
            return None;
        }
        let mut next = index;
        while let Some(cleanup) = self
            .with_cleanup(next, end, false)
            .or_else(|| self.with_cleanup(next, end, true))
        {
            next = self.skip_transparent(cleanup.after, end);
        }
        if next == index {
            return None;
        }
        if self.active_finally_exit(next, end).is_some() {
            return Some(next);
        }
        let next = self.skip_iterator_return_cleanup(next, end);
        if self.inlined_iterator_break(next, end).is_some() {
            return Some(next);
        }
        let next = self.skip_ops(next, end, EXIT_PADDING);
        (next < end
            && (self.op(next).is_some_and(is_abrupt_exit)
                || self.constant_return_end(next, end).is_some()))
        .then_some(next)
    }

    pub(super) fn try_exception_region(
        &mut self,
        index: usize,
        end: usize,
        stack: &SymbolicStack,
    ) -> Recognition<Vec<Stmt>> {
        let Some(region) = self.exception_region(index, end) else {
            return Ok(None);
        };
        if !self.active_handlers.insert(region.handler) {
            return Ok(None);
        }
        let result = if self.is_except_handler(region.handler) {
            self.decompile_modern_except(index, end, region, stack)
        } else {
            self.decompile_modern_finally(index, end, region, stack)
                .map(|(statement, next)| (vec![statement], next))
        };
        self.active_handlers.remove(&region.handler);
        result.map(Some)
    }

    pub(super) fn try_empty_except(
        &mut self,
        index: usize,
        end: usize,
        stack: &SymbolicStack,
    ) -> Recognition<Vec<Stmt>> {
        let (start, expected_handler) = match self.op(index) {
            Some(Op::NOP) => (index + 1, None),
            // When -O removes the entire try suite, 3.11 can leave just
            // the jump over the unprotected dispatch.
            Some(Op::JUMP_FORWARD)
                if self.version == (3, 11) && self.op(index + 1) == Some(Op::PUSH_EXC_INFO) =>
            {
                (index, Some(index + 1))
            }
            _ => return Ok(None),
        };
        let Some((handler, normal, next)) = self.empty_except_layout(start, end, expected_handler)
        else {
            return Ok(None);
        };
        self.active_handlers.insert(handler);
        let result = self.decompile_empty_except(handler, normal, next, end, stack);
        self.active_handlers.remove(&handler);
        result.map(Some)
    }

    fn empty_except_layout(
        &self,
        start: usize,
        end: usize,
        expected_handler: Option<usize>,
    ) -> Option<(usize, Range<usize>, usize)> {
        // An empty try leaves the dispatch's own cleanup entries, but nothing targets
        // the dispatch itself. It follows a normal jump or an out-of-line terminal path.
        let first = self.skip_transparent(start, end);
        for entry in &self.code.exception_table {
            let Some(handler) = self.index_of(entry.start) else {
                continue;
            };
            if handler <= start
                || expected_handler.is_some_and(|expected| handler != expected)
                || self.op(handler) != Some(Op::PUSH_EXC_INFO)
                || self.active_handlers.contains(&handler)
            {
                continue;
            }
            let limit = self.handler_limit(handler);
            let after = self.skip_handler_end(limit);
            let dispatch =
                self.skip_star_dispatch_prelude(self.skip_transparent(handler + 1, limit), limit);
            if limit == after
                || !self.looks_like_except(dispatch, limit, false)
                || self
                    .code
                    .exception_table
                    .iter()
                    .any(|candidate| candidate.target == entry.start)
            {
                continue;
            }
            let previous = (start..handler)
                .rev()
                .find(|&i| !self.op(i).is_some_and(|op| PADDING.contains(&op)))?;
            let joins = || {
                self.handler_continuations(handler).filter_map(|i| {
                    self.op(i).filter(|&op| is_jump(op))?;
                    self.target(i)
                })
            };
            if previous < end && self.op(previous) == Some(Op::JUMP_FORWARD) {
                if let Some(join) = self
                    .target(previous)
                    .filter(|&join| after <= join && join <= end)
                {
                    // Some versions place an else suite after the skipped dispatch.
                    let success = if previous == first {
                        let exit = joins()
                            .filter(|&exit| join <= exit && exit <= end)
                            .min()
                            .unwrap_or(join);
                        join..exit
                    } else {
                        start..previous
                    };
                    let next = join.max(success.end);
                    return Some((handler, success, next));
                }
            }
            if let Some(join) = joins()
                .filter(|&join| start <= join && join <= end && join < handler)
                .min()
            {
                return Some((handler, start..join, join));
            }
            if handler <= end
                && joins().next().is_none()
                && self
                    .op(previous)
                    .is_some_and(|op| is_return(op) || op == Op::RAISE_VARARGS)
            {
                return Some((handler, start..handler, after.min(end)));
            }
        }
        None
    }

    fn decompile_empty_except(
        &mut self,
        handler: usize,
        mut normal: Range<usize>,
        mut next: usize,
        end: usize,
        stack: &SymbolicStack,
    ) -> DecodeResult<(Vec<Stmt>, usize)> {
        let finally = self.handler_parent(handler).filter(|&finally| {
            !self.active_handlers.contains(&finally) && !self.is_except_handler(finally)
        });
        let exceptional = finally.map(|handler| self.finally_range(handler));
        let mut body = Vec::new();
        let pending = exceptional.as_ref().and_then(|range| {
            let copy = self.match_finally_copy(normal.start, normal.end, range.clone(), false)?;
            self.constant_finally_return(normal.start, &copy, normal.end, false)
                .filter(|exit| self.skip_transparent(exit.after, normal.end) == normal.end)
        });
        if let Some(exit) = pending {
            body.push(self.finally_exit_statement(exit, &mut stack.clone())?);
            normal.start = normal.end;
        }
        let mut handlers = self.read_handlers(
            handler + 1,
            self.handler_limit(handler),
            false,
            stack,
            Some(&normal),
            exceptional.as_ref(),
        )?;
        let trailing =
            self.restore_handler_returns(&mut handlers, &mut normal, &body, 0..0, stack)?;
        if let Some(finally) = finally {
            self.active_handlers.insert(finally);
        }
        let else_body = self.decompile_range(normal, &mut stack.clone());
        if let Some(finally) = finally {
            self.active_handlers.remove(&finally);
        }
        let mut else_body = else_body?;
        let normal_return = handlers.resume.is_none()
            && matches!(else_body.as_slice(),
                [Stmt::ReturnStmt { value: Some(value), .. }] if matches!(value.as_ref(), Expr::ConstantExpr { value: Some(_) })
            )
            && handlers.clauses.iter().all(|clause| {
                matches!(
                    clause.body.last(),
                    Some(Stmt::ReturnStmt { .. } | Stmt::RaiseStmt { .. })
                )
            });
        let continuation = if normal_return { else_body.pop() } else { None };
        let finally_body = if let Some(finally) = finally {
            let (body, resume) = self.read_connected_finally(finally, next, end, stack)?;
            next = resume;
            if next == finally {
                next = self.skip_handler_end(self.handler_limit(finally)).min(end);
            }
            Some(body)
        } else {
            None
        };
        let mut statements = vec![try_stmt(body, handlers.clauses, else_body, finally_body)];
        statements.extend(continuation);
        if let Some(tail) = trailing {
            if !self.is_implicit_none_return(tail.clone()) {
                statements.extend(self.decompile_range(tail, &mut stack.clone())?);
            }
        }
        Ok((statements, next))
    }

    pub(super) fn is_implicit_none_return(&self, range: Range<usize>) -> bool {
        self.constant_return_end(range.start, range.end) == Some(range.end)
            && (self.is_none_load(range.start)
                || self
                    .instrs
                    .get(range.start)
                    .is_some_and(|ins| ins.op_code == Op::RETURN_CONST && ins.arg_val.is_none()))
    }

    pub(super) fn exception_loop_latch(&self, header: usize, end: usize) -> Option<usize> {
        let back_to_header =
            |index| self.op(index) == Some(Op::JUMP_BACKWARD) && self.target(index) == Some(header);
        if matches!(self.version, (3, 8 | 9)) && self.op(header) == Some(Op::LEGACY_SETUP_FINALLY) {
            let handler = self.target(header).filter(|&i| header + 1 < i && i < end)?;
            let latch = (handler..end).rev().find(|&i| back_to_header(i))?;
            let after = self.skip_transparent(latch + 1, end);
            return (back_to_header(handler - 1)
                && self.looks_like_except(handler, latch, true)
                && (after == end || self.is_implicit_none_return(after..end)))
            .then_some(latch);
        }
        if self.version != (3, 11) || self.op(header) != Some(Op::NOP) {
            return None;
        }
        let start = self.skip_transparent(header + 1, end);
        let region = self.direct_exception_region(start, end)?;
        let normal = region.body_end;
        let latch = self.skip_handler_end(self.handler_limit(region.handler));
        (normal < region.handler
            && latch < end
            && self.op(normal) == Some(Op::JUMP_FORWARD)
            && self.target(normal) == Some(latch)
            && back_to_header(latch))
        .then_some(latch)
    }

    pub(super) fn matching_none_return(
        &self,
        start: usize,
        end: usize,
        resume: usize,
        limit: usize,
    ) -> Option<usize> {
        let after = self.constant_return_end(start, end)?;
        (self.is_implicit_none_return(start..after)
            && self.same_inline_return(start, after, resume, limit))
        .then_some(after)
    }

    fn exception_region(&self, index: usize, end: usize) -> Option<ExceptionRegion> {
        if self.op(index) == Some(Op::NOP) {
            let start = self.skip_transparent(index, end);
            if let Some(mut child) = self.direct_exception_region(start, end) {
                let normal = start..child.handler;
                let mut enclosing = None;
                for _ in 0..MAX_DEPTH {
                    let Some(parent) = self.enclosing_except_region(child, &normal, end) else {
                        break;
                    };
                    enclosing = Some(parent);
                    child = parent;
                }
                if enclosing.is_some() {
                    return enclosing;
                }
                if let Some(parent) = self.handler_parent(child.handler).filter(|&parent| {
                    !self.active_handlers.contains(&parent) && !self.is_except_handler(parent)
                }) {
                    if !self.is_except_handler(child.handler) {
                        if let Some(region) =
                            self.enclosing_finally_region(start, child, parent, end)
                        {
                            return Some(region);
                        }
                    }
                    if let Some(join) =
                        self.handler_join(child.handler, child.body_end..end.min(parent))
                    {
                        // Out-of-line dispatch edges do not extend the normal try body.
                        let limit = if join < child.handler {
                            end.min(child.handler)
                        } else {
                            end
                        };
                        if let Some(body_end) = self
                            .exception_body_end(start, limit, parent)
                            .filter(|&last| join < last)
                        {
                            return Some(ExceptionRegion {
                                handler: parent,
                                body_end,
                            });
                        }
                    }
                }
            }
        }
        self.direct_exception_region(index, end)
    }

    fn direct_exception_region(&self, index: usize, end: usize) -> Option<ExceptionRegion> {
        let offset = self.instrs.get(index)?.offset;
        self.code
            .exception_table
            .iter()
            .filter_map(|entry| {
                if entry.start != offset || entry.end <= entry.start {
                    return None;
                }
                let handler = self.index_of(entry.target)?;
                if handler <= index
                    || self.active_handlers.contains(&handler)
                    || self.op(handler) != Some(Op::PUSH_EXC_INFO)
                    || self.op(self.skip_transparent(handler + 1, self.instrs.len()))
                        == Some(Op::WITH_EXCEPT_START)
                {
                    return None;
                }
                let body_end = self.exception_body_end(index, end, handler)?;
                (body_end > index).then_some(ExceptionRegion { handler, body_end })
            })
            .max_by_key(|region| (region.body_end, region.handler))
    }

    fn exception_body_end(&self, start: usize, end: usize, handler: usize) -> Option<usize> {
        let offset = self.instrs.get(start)?.offset;
        let target = self.instrs.get(handler)?.offset;
        let end = if self.version >= (3, 12) {
            // The protected propagation edges from out-of-line await/with
            // cleanup belong to the try but do not extend its normal suite.
            (start.saturating_add(1)..end.min(handler))
                .find(|&i| {
                    self.op(i - 1).is_some_and(is_abrupt_exit)
                        && self.after_await_propagation(i, end).is_some()
                })
                .unwrap_or(end)
        } else {
            end
        };
        self.code
            .exception_table
            .iter()
            .filter(|entry| entry.target == target && entry.start >= offset && entry.end <= target)
            .filter_map(|entry| {
                let first = self.index_of(entry.start)?;
                let last = self.index_of(entry.end)?;
                // A child's out-of-line COPY/POP_EXCEPT/RERAISE propagates to the parent,
                // but it does not extend the parent's normal try body.
                (first < last
                    && last <= end
                    && self.skip_handler_end(first) != last
                    && (self.version < (3, 12) || !self.is_comprehension_cleanup(first..last)))
                .then_some(last)
            })
            .max()
    }

    fn after_await_propagation(&self, index: usize, end: usize) -> Option<usize> {
        if index >= end || self.op(index) != Some(Op::CLEANUP_THROW) {
            return None;
        }
        let jump = self.skip_transparent(index + 1, end);
        (jump < end
            && self.op(jump).is_some_and(Op::is_relative_backward_jump)
            && self
                .target(jump)
                .is_some_and(|target| target < index && self.op(target) == Some(Op::END_SEND)))
        .then(|| self.skip_transparent(jump + 1, end))
    }

    fn enclosing_except_region(
        &self,
        child: ExceptionRegion,
        normal: &Range<usize>,
        end: usize,
    ) -> Option<ExceptionRegion> {
        // When dispatches are out of line, the outer except may be reached only through
        // the inner try's cleanup. The handlers' continuations bound the normal code.
        let parent = self.handler_parent(child.handler)?;
        if self.active_handlers.contains(&parent) {
            return None;
        }
        let (handler, child_finally) =
            if self.is_except_handler(child.handler) && !self.is_except_handler(parent) {
                (self.handler_parent(parent)?, Some(parent))
            } else {
                (parent, None)
            };
        if self.active_handlers.contains(&handler) || !self.is_except_handler(handler) {
            return None;
        }
        let Some((child_join, join)) = self
            .handler_join(child.handler, child.body_end..normal.end)
            .and_then(|child_join| {
                self.handler_join(handler, child_join..normal.end)
                    .map(|join| (child_join, join))
            })
        else {
            // Before dispatches moved out of line, the child's continuation follows
            // its cleanup. The parent can protect just the child's propagation edges.
            let limit = end.min(handler);
            let dispatch_end = self.skip_handler_end(self.handler_limit(child.handler));
            let success = self.skip_transparent(child.body_end, child.handler);
            let mut child_join = if success < child.handler
                && self.op(success) == Some(Op::JUMP_FORWARD)
                && self.target(success) == Some(dispatch_end)
                && dispatch_end <= limit
            {
                dispatch_end
            } else if let Some(join) = self.handler_join(child.handler, dispatch_end..limit) {
                join
            } else if child_finally.is_none()
                && dispatch_end == handler
                && dispatch_end <= end
                && self.has_no_child_join(child, handler)
            {
                // A terminating child can have only an exceptional edge
                // to its parent, with no normal join.
                dispatch_end
            } else {
                return None;
            };
            if let Some(finally) = child_finally {
                child_join =
                    self.after_finally_copy(child_join, limit, self.finally_range(finally))?;
                if child_join < self.skip_handler_end(self.handler_limit(finally)) {
                    return None;
                }
            }
            let body_end = self
                .exception_body_end(normal.start, limit, handler)
                .map_or(child_join, |last| last.max(child_join));
            return Some(ExceptionRegion { handler, body_end });
        };
        if child_join > end {
            return None;
        }
        let limit = join.min(end);
        let body_end = if let Some(body_end) = self.exception_body_end(normal.start, limit, handler)
        {
            body_end
        } else if let Some(finally) = child_finally {
            self.after_finally_copy(child_join, limit, self.finally_range(finally))?
        } else {
            child_join
        };
        (body_end >= child_join).then_some(ExceptionRegion { handler, body_end })
    }

    fn has_no_child_join(&self, child: ExceptionRegion, handler: usize) -> bool {
        let cleanup = self.handler_limit(child.handler);
        let continuations_return = || {
            self.handler_continuations(child.handler)
                .all(|next| self.inlined_handler_return(next, cleanup).is_some())
        };
        if child.body_end == child.handler
            && child.body_end.checked_sub(1).is_some_and(|last| {
                self.op(last) == Some(Op::RAISE_VARARGS)
                    || (self.op(last) == Some(Op::RERAISE) && self.arg(last) == Some(1))
            })
            && continuations_return()
        {
            return true;
        }
        self.version >= (3, 12)
            && (self.has_shared_star_return(child.handler, handler)
                || (child.body_end < child.handler
                    && continuations_return()
                    && self.inlined_handler_return(child.body_end, child.handler)
                        == Some(child.body_end..child.handler))
                || (self.is_implicit_none_return(child.body_end..child.handler)
                    && self.handler_continuations(child.handler).any(|next| {
                        self.matching_none_return(next, handler, child.body_end, child.handler)
                            .is_some()
                    })))
    }

    fn enclosing_finally_region(
        &self,
        start: usize,
        child: ExceptionRegion,
        handler: usize,
        end: usize,
    ) -> Option<ExceptionRegion> {
        let exceptional = self.finally_range(child.handler);
        let copy =
            self.match_finally_copy(child.body_end, child.handler.min(end), exceptional, false)?;
        let join = self.follow_finally_jump(copy.after, end);
        if join >= handler || join <= child.body_end || join > end {
            return None;
        }
        let limit = if join < child.handler {
            child.handler
        } else {
            handler
        }
        .min(end);
        let body_end = self
            .exception_body_end(start, limit, handler)
            .map_or(join, |last| last.max(join));
        Some(ExceptionRegion { handler, body_end })
    }

    fn handler_parent(&self, handler: usize) -> Option<usize> {
        let cleanup = self.handler_limit(handler);
        let reraise = self.skip_handler_end(cleanup).checked_sub(1)?;
        if reraise < cleanup {
            return None;
        }
        let offset = self.instrs.get(reraise)?.offset;
        self.code.exception_table.iter().find_map(|entry| {
            if entry.last_i || !entry.encloses(offset) {
                return None;
            }
            let target = self.index_of(entry.target)?;
            (target > reraise
                && self.op(target) == Some(Op::PUSH_EXC_INFO)
                && self.op(self.skip_transparent(target + 1, self.instrs.len()))
                    != Some(Op::WITH_EXCEPT_START))
            .then_some(target)
        })
    }

    fn handler_continuations(&self, handler: usize) -> impl Iterator<Item = usize> + '_ {
        let limit = self.handler_limit(handler);
        let offsets = self
            .instrs
            .get(handler)
            .zip(self.instrs.get(limit))
            .map(|(start, cleanup)| (start.offset, cleanup.offset));
        self.code.exception_table.iter().filter_map(move |entry| {
            let (start, cleanup) = offsets?;
            if entry.start < start || entry.end >= cleanup || entry.target > cleanup {
                return None;
            }
            let pop = self.index_of(entry.end)?;
            if self.op(pop) != Some(Op::POP_EXCEPT) {
                return None;
            }
            if entry.target != cleanup {
                let target = self.index_of(entry.target).filter(|&target| pop < target)?;
                let after = self.skip_cleanup_variable(target, limit, None);
                if after == target || self.op(after) != Some(Op::RERAISE) {
                    return None;
                }
            }
            let next = self.skip_cleanup_variable(pop + 1, limit, None);
            (next < limit).then_some(next)
        })
    }

    fn handler_join(&self, handler: usize, normal: Range<usize>) -> Option<usize> {
        let join = self
            .handler_continuations(handler)
            .filter(|&next| self.op(next).is_some_and(is_jump))
            .filter_map(|next| self.target(next))
            .filter(|target| normal.contains(target))
            .min();
        if join.is_some() || self.code.name != "<module>" {
            return join;
        }
        // A module can end with separate implicit returns on the normal and caught paths.
        let returns_none = |i: usize| {
            self.instrs
                .get(i)
                .is_some_and(|ins| ins.op_code == Op::RETURN_CONST && ins.arg_val.is_none())
        };
        if !self.handler_continuations(handler).any(returns_none) {
            return None;
        }
        let finally = self
            .handler_parent(handler)
            .filter(|&parent| !self.is_except_handler(parent))?;
        let target = self.instrs.get(finally)?.offset;
        self.code
            .exception_table
            .iter()
            .filter(|entry| entry.target == target)
            .filter_map(|entry| self.index_of(entry.end))
            .find(|&end| {
                normal.contains(&end)
                    && returns_none(end)
                    && self.op(self.skip_transparent(end + 1, self.instrs.len()))
                        == Some(Op::PUSH_EXC_INFO)
            })
    }

    fn handler_limit(&self, handler: usize) -> usize {
        let Some(offset) = self.instrs.get(handler).map(|ins| ins.offset) else {
            return self.instrs.len();
        };
        self.code
            .exception_table
            .iter()
            .filter(|entry| entry.encloses(offset))
            .filter_map(|entry| self.index_of(entry.target))
            .find(|&target| target > handler && self.op(target) == Some(Op::COPY))
            .unwrap_or(self.instrs.len())
    }

    fn is_except_handler(&self, handler: usize) -> bool {
        let limit = self.handler_limit(handler);
        let start = self.skip_transparent(handler + 1, limit);
        if self.op(start) == Some(Op::POP_TOP) && self.op(start + 1) == Some(Op::POP_EXCEPT) {
            // A finalizer with an immediate constant return discards its exception
            // before loading the constant. A bare handler can have the same prefix;
            // require a matching normal copy at a protected boundary.
            if let Some(after) = self.constant_return_end(start + 2, limit) {
                let target = self.instrs.get(handler).map(|ins| ins.offset);
                if self.code.exception_table.iter().any(|entry| {
                    Some(entry.target) == target
                        && self.index_of(entry.end).is_some_and(|end| {
                            let end = self.skip_ops(end, handler, EXIT_PADDING);
                            self.same_inline_return(start + 2, after, end, handler)
                        })
                }) {
                    return false;
                }
            }
        }
        self.looks_like_except(start, limit, false)
    }

    fn looks_like_except(&self, start: usize, end: usize, legacy: bool) -> bool {
        let start = self.skip_transparent(start, end);
        match self.op(start) {
            Some(Op::POP_TOP) => true,
            Some(Op::LEGACY_DUP_TOP) if legacy => {
                self.exception_match(start + 1, end, true).is_some()
            }
            Some(_) if !legacy => self.exception_match(start, end, false).is_some(),
            _ => false,
        }
    }

    fn exception_match(&self, start: usize, end: usize, legacy: bool) -> Option<usize> {
        for index in start..end {
            let ins = self.instrs.get(index)?;
            let op = ins.op_code;
            let matches = if legacy {
                op == Op::LEGACY_JUMP_IF_NOT_EXC_MATCH
                    || (op == Op::COMPARE_OP && ins.arg_repr.as_deref() == Some("exception match"))
            } else {
                matches!(op, Op::CHECK_EXC_MATCH | Op::CHECK_EG_MATCH)
            };
            if matches {
                return Some(index);
            }
            if matches!(
                op,
                Op::POP_TOP
                    | Op::POP_EXCEPT
                    | Op::RERAISE
                    | Op::LEGACY_END_FINALLY
                    | Op::RETURN_VALUE
                    | Op::RETURN_CONST
                    | Op::PUSH_EXC_INFO
            ) || is_store(op)
                || is_jump(op)
            {
                break;
            }
        }
        None
    }

    fn decompile_modern_except(
        &mut self,
        index: usize,
        end: usize,
        region: ExceptionRegion,
        stack: &SymbolicStack,
    ) -> DecodeResult<(Vec<Stmt>, usize)> {
        let ExceptionRegion { handler, body_end } = region;
        let finalizer = self.handler_parent(handler).filter(|&parent| {
            !self.active_handlers.contains(&parent) && !self.is_except_handler(parent)
        });
        let exceptional = finalizer.map(|parent| self.finally_range(parent));
        let limit = handler.min(end);
        let normal_return =
            self.inlined_handler_return(self.skip_transparent(body_end, limit), limit);
        let mut handlers = self.read_handlers(
            handler + 1,
            self.handler_limit(handler),
            false,
            stack,
            normal_return.as_ref(),
            exceptional.as_ref(),
        )?;
        let (normal_exit, success_end) =
            self.except_normal_completion(region, end, finalizer.is_some(), &mut handlers)?;
        // In 3.11 the normal jump can go past an except* dispatch to an
        // else suite that the handled path skips on its way to the finalizer.
        let out_of_line_else = normal_exit.zip(handlers.resume).and_then(|(start, join)| {
            (self.version == (3, 11)
                && success_end == body_end
                && handlers.clauses.iter().any(|clause| clause.is_star)
                && handlers.end <= start
                && start < join
                && join <= end)
                .then_some(start..join)
        });
        let trailing_success = (self.version >= (3, 12)
            && normal_exit.is_none()
            && finalizer.is_none()
            && handlers.resume.is_none()
            && handlers.inlined_returns.is_empty()
            && success_end > body_end
            && self.op(success_end - 1).is_some_and(is_return)
            && handlers.clauses.iter().all(|clause| {
                matches!(
                    clause.body.last(),
                    Some(Stmt::ReturnStmt { .. } | Stmt::RaiseStmt { .. })
                )
            })
            && self.success_follows_handlers(body_end..success_end, handler..handlers.end))
        .then_some(body_end..success_end);
        let resume = out_of_line_else
            .as_ref()
            .map(|suite| suite.end)
            .or(normal_exit)
            .or(handlers.resume);
        let mut protected_stack = stack.clone();
        let completion = self.skip_transparent(body_end, limit);
        let shared_return = normal_return.as_ref().is_some_and(|normal| {
            handlers
                .inlined_returns
                .iter()
                .any(|(_, tail)| self.same_return_from_line(tail.clone(), normal.start, normal.end))
        });
        let keep_return = trailing_success.is_none()
            && !shared_return
            && completion < limit
            && self.op(completion).is_some_and(is_return);
        let protected_end = if keep_return {
            completion + 1
        } else {
            body_end
        };
        let mut body = self.decompile_range(index..protected_end, &mut protected_stack)?;
        let explicit_none = !keep_return
            && self.explicit_try_none_return(body_end..success_end, handler, handlers.end, end);
        if explicit_none {
            self.read_explicit_return(body_end..success_end, &mut protected_stack, &mut body)?;
        }
        let pending = exceptional
            .as_ref()
            .and_then(|range| self.match_finally_copy(body_end, handler, range.clone(), false))
            .and_then(|copy| {
                self.constant_finally_return(body_end, &copy, handler, false)
                    .or_else(|| {
                        self.pending_finally_return(&copy, handler)
                            .filter(|_| protected_stack.count() > stack.count())
                    })
            });
        if let Some(exit) = pending {
            body.push(self.finally_exit_statement(exit, &mut protected_stack)?);
        }
        let mut else_range = out_of_line_else.unwrap_or_else(|| {
            body_end
                ..if keep_return || explicit_none || pending.is_some() || trailing_success.is_some()
                {
                    body_end
                } else {
                    success_end
                }
        });
        let mut next = resume.unwrap_or(handlers.end);
        // A handler can jump back to the normal copy of the finalizer, before its own dispatch.
        let completion_boundary = if next < handler { handlers.end } else { next };
        let finally_region = self.connected_finally(body_end, handler, completion_boundary);
        if let Some(finally) = finally_region {
            self.active_handlers.insert(finally);
        }
        let completion = (|| -> DecodeResult<_> {
            let trailing = self.restore_handler_returns(
                &mut handlers,
                &mut else_range,
                &body,
                index..body_end,
                stack,
            )?;
            let else_body = self.decompile_range(else_range, &mut stack.clone())?;
            Ok((else_body, trailing))
        })();
        if let Some(finally) = finally_region {
            self.active_handlers.remove(&finally);
        }
        let (mut else_body, trailing) = completion?;
        if else_body.is_empty() {
            else_body = self.synthesize_dead_else(&body, &handlers.clauses)?;
            if else_body.is_empty() && matches!(body.last(), Some(Stmt::RaiseStmt { .. })) {
                else_body = self.dead_except_else(index..body_end, handler..handlers.end)?;
            }
        }
        let finally_body = if let Some(finally) = finally_region {
            let (body, resume) = self.read_connected_finally(finally, next, end, stack)?;
            next = resume;
            Some(body)
        } else {
            None
        };
        let mut statements = vec![try_stmt(body, handlers.clauses, else_body, finally_body)];
        if let Some(tail) = trailing.or(trailing_success)
            && !self.enclosing_handler_returns(handler, tail.clone())
            && !self.handler_parent(handler).is_some_and(|parent| {
                self.active_handlers.contains(&parent)
                    && self.has_shared_star_return(handler, parent)
            })
        {
            statements.extend(self.decompile_range(tail, &mut stack.clone())?);
        }
        Ok((statements, next.min(end)))
    }

    fn enclosing_handler_returns(&self, mut handler: usize, tail: Range<usize>) -> bool {
        // A nested dispatch can inline the continuation of the enclosing try.
        // Follow propagation to the enclosing dispatch that also returns it.
        let start = self.skip_transparent(tail.start, tail.end);
        let Some(line) = self.instrs.get(start).and_then(|ins| ins.starts_line) else {
            return false;
        };
        for _ in 0..MAX_DEPTH {
            let Some(parent) = self.handler_parent(handler).filter(|parent| {
                self.active_handlers.contains(parent)
                    && self
                        .source_line_at(*parent + 1)
                        .is_some_and(|clause| line > clause)
            }) else {
                break;
            };
            let end = self.handler_limit(parent);
            if self
                .handler_continuations(parent)
                .any(|next| self.same_return_from_line(start..tail.end, next, end))
            {
                return true;
            }
            handler = parent;
        }
        false
    }

    fn except_normal_completion(
        &self,
        region: ExceptionRegion,
        end: usize,
        has_finalizer: bool,
        handlers: &mut Handlers,
    ) -> DecodeResult<(Option<usize>, usize)> {
        let ExceptionRegion { handler, body_end } = region;
        if let Some(join) = handlers
            .resume
            .filter(|&join| join >= body_end && join < handler)
        {
            return Ok((None, join));
        }
        if self.version >= (3, 12)
            && handler >= end
            && !has_finalizer
            && self
                .loops
                .last()
                .is_some_and(|region| region.iterator && region.body_end == end)
            && !handlers.clauses.is_empty()
            && handlers.clauses.iter().all(|clause| {
                matches!(
                    clause.body.last(),
                    Some(Stmt::ContinueStmt | Stmt::BreakStmt)
                )
            })
        {
            // The dispatch is after the loop. The normal suffix runs up to the
            // latch, and only belongs to an explicit `else` if codegen visited
            // it before the handler.
            for &(clause, _) in &handlers.loop_backedges {
                if let Some(clause) = handlers.clauses.get_mut(clause) {
                    clause.body.pop();
                }
            }
            return if self.suite_order(body_end..end, handler..handlers.end) == Some(Ordering::Less)
            {
                Ok((Some(end), end))
            } else {
                Ok((Some(body_end), body_end))
            };
        }
        self.normal_try_completion(body_end, handler.min(end), handler)
    }

    fn explicit_try_none_return(
        &self,
        success: Range<usize>,
        handler: usize,
        dispatch_end: usize,
        end: usize,
    ) -> bool {
        // A literal None can be outside the protected range even when the
        // return statement belongs to the try suite.
        matches!(self.version, (3, 11 | 14 | 15))
            && self.code.name != "<module>"
            && self.is_implicit_none_return(success.clone())
            && self
                .instrs
                .get(success.start)
                .and_then(|ins| ins.starts_line)
                .zip(self.source_line_at(handler + 1))
                .map_or_else(
                    || {
                        // A branch beyond the dispatch distinguishes this
                        // 3.11 early exit from the function's implicit return.
                        self.version == (3, 11)
                            && dispatch_end == end
                            && self.instrs.get(end).is_some_and(|ins| ins.is_jump_target)
                    },
                    |(line, clause)| line < clause,
                )
    }

    fn normal_try_completion(
        &self,
        body_end: usize,
        limit: usize,
        handler: usize,
    ) -> DecodeResult<(Option<usize>, usize)> {
        let mut last_target = body_end;
        for index in body_end..limit {
            let ins = self.instruction(index)?;
            if ins.op_code == Op::JUMP_FORWARD {
                let target = self.require_target(ins)?;
                if target > handler || self.loop_jump(target).is_some() {
                    return Ok((Some(target), index));
                }
            }
            // An out-of-line handler can follow the returns of both arms of
            // a conditional expression. Keep the complete successful path.
            if self.version >= (3, 12)
                && let Some(target) = self.target(index).filter(|&target| target < limit)
            {
                last_target = last_target.max(target);
            }
            if index >= last_target && is_return(ins.op_code) {
                return Ok((None, index + 1));
            }
        }
        Ok((None, body_end))
    }

    pub(super) fn terminal_except_join(&self, suite: Range<usize>, end: usize) -> Option<usize> {
        // The last visible instruction of the suite is the handler's reraise.
        // Its successful path can still jump over the enclosing `else` suite.
        self.code.exception_table.iter().find_map(|entry| {
            let protected = self.index_of(entry.start)?;
            let normal = self.index_of(entry.end)?;
            let handler = self.index_of(entry.target)?;
            if entry.last_i
                || !suite.contains(&protected)
                || protected >= normal
                || normal >= handler
                || handler >= suite.end
                || !self.is_except_handler(handler)
                || self.skip_handler_end(self.handler_limit(handler)) != suite.end
            {
                return None;
            }
            let normal = self.skip_transparent(normal, handler);
            let join = self.target(normal)?;
            (self.op(normal) == Some(Op::JUMP_FORWARD)
                && suite.end < join
                && join <= end
                && self.loop_jump(join).is_none())
            .then_some(join)
        })
    }

    fn success_follows_handlers(&self, success: Range<usize>, dispatch: Range<usize>) -> bool {
        let first = self.skip_transparent(success.start, success.end);
        let lines = self
            .instrs
            .get(first)
            .and_then(|ins| ins.starts_line)
            .zip(self.source_line_at(dispatch.start + 1));
        let order = self.suite_order(success.clone(), dispatch);
        match lines {
            Some((line, handler)) => line > handler && order != Some(Ordering::Less),
            None => match order {
                Some(order) => order == Ordering::Greater,
                // In 3.14 a try continuation can use owning local loads at
                // its join, even for receivers and callables usually borrowed
                // in the unjoined else suite. Use this when lines are stripped.
                None => {
                    self.version == (3, 14)
                        && self.source_line_at(success.start).is_none()
                        && self
                            .instrs
                            .get(success.start)
                            .is_some_and(|ins| ins.op_name == "LOAD_FAST")
                        && matches!(
                            self.op(success.start + 1),
                            Some(Op::LOAD_ATTR | Op::PUSH_NULL)
                        )
                }
            },
        }
    }

    fn connected_finally(&self, body_end: usize, handler: usize, normal: usize) -> Option<usize> {
        if let Some(parent) = self.handler_parent(handler) {
            return (!self.active_handlers.contains(&parent) && !self.is_except_handler(parent))
                .then_some(parent);
        }
        let offset = self.instrs.get(body_end)?.offset;
        let handler_offset = self.instrs.get(handler)?.offset;
        let completion = self.instrs.get(normal)?.offset;
        self.code.exception_table.iter().find_map(|entry| {
            if entry.start < offset || entry.start > completion || entry.end > completion {
                return None;
            }
            let final_handler = self.index_of(entry.target)?;
            if self.active_handlers.contains(&final_handler)
                || self.op(final_handler) != Some(Op::PUSH_EXC_INFO)
                || final_handler <= handler
                || self.op(final_handler + 1) == Some(Op::WITH_EXCEPT_START)
                || self.is_except_handler(final_handler)
                || !self.code.exception_table.iter().any(|candidate| {
                    candidate.target == entry.target && candidate.start > handler_offset
                })
            {
                return None;
            }
            Some(final_handler)
        })
    }

    fn decompile_modern_finally(
        &mut self,
        index: usize,
        end: usize,
        region: ExceptionRegion,
        stack: &SymbolicStack,
    ) -> DecodeResult<(Stmt, usize)> {
        let ExceptionRegion {
            handler,
            mut body_end,
        } = region;
        let exceptional = self.finally_range(handler);
        let handler_offset = self.instruction(handler)?.offset;
        let mut boundaries: Vec<_> = self
            .code
            .exception_table
            .iter()
            .filter(|entry| entry.target == handler_offset)
            .filter_map(|entry| self.index_of(entry.end))
            .collect();
        let limit = handler.min(end);
        let mut normal = self.match_finally_copy(body_end, limit, exceptional.clone(), false);
        if normal.is_none()
            && let Some((boundary, copy)) = self.finally_around_dispatch(
                index..body_end,
                limit,
                handler,
                &boundaries,
                &exceptional,
            )
        {
            body_end = boundary;
            normal = Some(copy);
        }
        if normal.is_none() && body_end == handler {
            // The last protected instructions can belong to a manager's out-of-line
            // suppression path. Look for the normal finalizer before that dispatch.
            if let Some((boundary, copy)) = boundaries.iter().rev().copied().find_map(|boundary| {
                let copy = self.match_finally_copy(boundary, limit, exceptional.clone(), false)?;
                (boundary < limit
                    && self
                        .constant_finally_return(boundary, &copy, limit, true)
                        .is_none())
                .then_some((boundary, copy))
            }) {
                body_end = boundary;
                normal = Some(copy);
            }
        }
        // Loading a return literal does not need a protected range. A branch
        // can therefore jump past an inlined return into an unprotected copy.
        if let Some((boundary, copy)) = (index..body_end)
            .rev()
            .filter(|&i| self.op(i).is_some_and(Op::is_conditional_jump))
            .filter_map(|i| self.target(i))
            .filter(|&target| body_end < target && target < limit)
            .take(MAX_DEPTH)
            .find_map(|target| {
                let early = normal.as_ref().and_then(|copy| {
                    self.constant_finally_return(body_end, copy, target, true)
                        .filter(|exit| self.skip_transparent(exit.after, target) == target)
                });
                if early.is_none() {
                    self.match_duplicated_finally_return(
                        body_end..target,
                        exceptional.clone(),
                        false,
                    )?;
                }
                let copy = self
                    .match_finally_copy(target, limit, exceptional.clone(), false)
                    .or_else(|| {
                        self.match_duplicated_finally_return(
                            target..limit,
                            exceptional.clone(),
                            false,
                        )
                    })?;
                Some((target, copy))
            })
        {
            boundaries.push(body_end);
            body_end = boundary;
            normal = Some(copy);
        }
        let normal = normal.or_else(|| {
            self.match_duplicated_finally_return(body_end..limit, exceptional.clone(), false)
        });
        let finally_body = self.read_finally_body(exceptional.clone(), normal.as_ref(), stack)?;
        let copies = self.inlined_finally_returns(
            boundaries.into_iter(),
            index..body_end,
            &exceptional,
            false,
        );
        let mut body_stack = stack.clone();
        let mut body =
            self.decompile_with_finally_exits(index..body_end, &mut body_stack, copies)?;
        let mut next = body_end;
        if let Some(copy) = normal {
            next = copy.after;
            if let Some(exit) = copy
                .duplicated_return
                .or_else(|| self.constant_finally_return(body_end, &copy, limit, false))
            {
                if self.code.name != "<module>" {
                    body.push(self.finally_exit_statement(exit, &mut body_stack)?);
                }
                next = next.max(exit.after);
            } else if let Some(exit) = self
                .pending_finally_return(&copy, limit)
                .or_else(|| {
                    (self.with_depth > 0 && copy.after == end && end < handler)
                        .then(|| self.pending_context_return(end, handler))
                        .flatten()
                })
                .filter(|_| body_stack.count() > stack.count())
            {
                body.push(self.finally_exit_statement(exit, &mut body_stack)?);
                next = exit.after;
            }
            next = self.follow_finally_jump(next, end);
        }
        if self.version >= (3, 12) && next < handler && handler <= end {
            let mut after = next;
            for _ in next..handler {
                let Some(cleanup_end) = self.after_await_propagation(after, handler) else {
                    break;
                };
                after = cleanup_end;
            }
            if after == handler {
                next = handler;
            }
        }
        if next == handler {
            next = self.skip_handler_end(self.handler_limit(handler));
        }
        Ok((attach_finally(body, finally_body), next.min(end)))
    }

    fn finally_around_dispatch(
        &self,
        protected: Range<usize>,
        limit: usize,
        handler: usize,
        boundaries: &[usize],
        exceptional: &Range<usize>,
    ) -> Option<(usize, FinallyCopy)> {
        let children = protected
            .clone()
            .rev()
            .filter(|&i| self.op(i) == Some(Op::PUSH_EXC_INFO));
        for child in children.take(MAX_DEPTH) {
            if self.handler_parent(child) != Some(handler) {
                continue;
            }
            let after_child = self.skip_handler_end(self.handler_limit(child));
            if protected.end < after_child
                && after_child < limit
                && boundaries.contains(&after_child)
                && let Some(copy) =
                    self.match_finally_copy(after_child, limit, exceptional.clone(), false)
            {
                // An in-line child dispatch is part of the protected suite,
                // including the cleanup that reraises into this finalizer.
                return Some((after_child, copy));
            }
            let normal_boundaries = boundaries
                .iter()
                .rev()
                .filter(|&&i| protected.start < i && i < child);
            for &boundary in normal_boundaries.take(MAX_DEPTH) {
                let Some(copy) =
                    self.match_finally_copy(boundary, child, exceptional.clone(), false)
                else {
                    continue;
                };
                // An out-of-line child can follow the normal finalizer and its
                // continuation. The protected POP_EXCEPT belongs to the child.
                if self
                    .constant_finally_return(boundary, &copy, child, true)
                    .is_none()
                    && self
                        .inlined_handler_return(copy.after, child)
                        .is_some_and(|tail| self.skip_transparent(tail.end, child) == child)
                {
                    return Some((boundary, copy));
                }
            }
        }
        None
    }

    fn read_finally_body(
        &mut self,
        exceptional: Range<usize>,
        normal: Option<&FinallyCopy>,
        stack: &SymbolicStack,
    ) -> DecodeResult<Vec<Stmt>> {
        if let Some(body) = normal.and_then(|copy| copy.shared_tail_body.clone()) {
            self.decompile_range(body, &mut stack.clone())
        } else {
            self.read_finally_range(exceptional, false, stack)
        }
    }

    fn read_connected_finally(
        &mut self,
        handler: usize,
        normal: usize,
        end: usize,
        stack: &SymbolicStack,
    ) -> DecodeResult<(Vec<Stmt>, usize)> {
        let exceptional = self.finally_range(handler);
        let next = self.after_finally_copy(normal, end, exceptional.clone());
        let copy = if next.is_none() && self.version >= (3, 14) {
            self.match_finally_copy(normal, end, exceptional.clone(), false)
                .filter(|copy| copy.shared_tail_body.is_some())
        } else {
            None
        };
        let next = next
            .or_else(|| {
                copy.as_ref()
                    .map(|copy| self.follow_finally_jump(copy.after, end))
            })
            .unwrap_or(normal);
        let body = self.read_finally_body(exceptional, copy.as_ref(), stack)?;
        Ok((body, next))
    }

    fn finally_range(&self, handler: usize) -> Range<usize> {
        let limit = self.handler_limit(handler);
        let start = handler + 1;
        let end = (start..limit)
            .rev()
            .find(|&i| self.op(i).is_some_and(|op| !PADDING.contains(&op)))
            .filter(|&i| self.op(i) == Some(Op::RERAISE) && self.arg(i).unwrap_or_default() == 0)
            .unwrap_or(limit);
        start..end
    }

    fn legacy_finally_range(&self, start: usize, end: usize) -> Option<(Range<usize>, usize)> {
        let mut farthest = start;
        for index in start..end {
            if let Some(target) = self.target(index).filter(|&target| {
                index < target && target < end && self.loop_jump(target).is_none()
            }) {
                farthest = farthest.max(target);
            }
            if index >= farthest {
                match self.op(index)? {
                    Op::RERAISE | Op::LEGACY_END_FINALLY => return Some((start..index, index + 1)),
                    Op::RETURN_VALUE | Op::RETURN_CONST | Op::RAISE_VARARGS => {
                        return Some((start..index + 1, index + 1));
                    }
                    _ => {}
                }
            }
        }
        None
    }

    fn read_finally_range(
        &mut self,
        range: Range<usize>,
        legacy: bool,
        stack: &SymbolicStack,
    ) -> DecodeResult<Vec<Stmt>> {
        let exits = range
            .clone()
            .filter_map(|index| {
                self.exceptional_finally_exit(index, range.end, legacy)
                    .map(|exit| (index, exit))
            })
            .collect();
        self.decompile_with_finally_exits(range, &mut stack.clone(), exits)
    }

    fn decompile_with_finally_exits(
        &mut self,
        range: Range<usize>,
        stack: &mut SymbolicStack,
        exits: FinallyExits,
    ) -> DecodeResult<Vec<Stmt>> {
        self.finally_exits.push(exits);
        let result = self.decompile_range(range, stack);
        self.finally_exits.pop();
        result
    }

    pub(super) fn try_finally_exit(
        &self,
        index: usize,
        end: usize,
        stack: &mut SymbolicStack,
    ) -> Recognition<Stmt> {
        let Some(exit) = self.active_finally_exit(index, end) else {
            return Ok(None);
        };
        Ok(Some((
            self.finally_exit_statement(exit, stack)?,
            exit.after,
        )))
    }

    fn active_finally_exit(&self, index: usize, end: usize) -> Option<FinallyExit> {
        self.finally_exits
            .iter()
            .rev()
            .find_map(|exits| exits.get(&index).copied().filter(|exit| exit.after <= end))
    }

    fn finally_exit_statement(
        &self,
        exit: FinallyExit,
        stack: &mut SymbolicStack,
    ) -> DecodeResult<Stmt> {
        Ok(match exit.kind {
            ExitKind::ValueReturn => return_stmt(stack.pop()?, false),
            ExitKind::ConstantReturn => {
                let ins = self.instruction(exit.completion)?;
                return_stmt(
                    constant(ins.arg_val.clone()),
                    ins.op_code == Op::RETURN_CONST,
                )
            }
            ExitKind::Break => Stmt::BreakStmt,
            ExitKind::Continue => Stmt::ContinueStmt,
        })
    }

    fn exceptional_finally_exit(
        &self,
        index: usize,
        end: usize,
        legacy: bool,
    ) -> Option<FinallyExit> {
        if legacy && self.version == (3, 8) {
            return self.legacy_pop_finally_return(index, end);
        }
        let value_pattern: &[(i32, Option<i32>)] = if legacy {
            &[
                (Op::LEGACY_ROT_FOUR, None),
                (Op::POP_TOP, None),
                (Op::POP_TOP, None),
                (Op::POP_TOP, None),
                (Op::LEGACY_ROT_FOUR, None),
                (Op::POP_EXCEPT, None),
            ]
        } else {
            &[
                (Op::SWAP, Some(2)),
                (Op::POP_TOP, None),
                (Op::SWAP, Some(2)),
                (Op::POP_EXCEPT, None),
            ]
        };
        if let Some(after) = self.match_ops(index, end, value_pattern) {
            let completion = self.skip_iterator_return_cleanup(after, end);
            return (completion < end && self.op(completion) == Some(Op::RETURN_VALUE)).then_some(
                FinallyExit {
                    completion,
                    after: completion + 1,
                    kind: ExitKind::ValueReturn,
                },
            );
        }
        let pop_pattern: &[(i32, Option<i32>)] = if legacy {
            &[(Op::POP_TOP, None); 3]
        } else {
            &[(Op::POP_TOP, None)]
        };
        let pop_except = self.match_ops(index, end, pop_pattern)?;
        if pop_except >= end || self.op(pop_except) != Some(Op::POP_EXCEPT) {
            return None;
        }
        let after = self.skip_transparent(pop_except + 1, end);
        let completion = if self.loops.last().is_some_and(|region| region.iterator) {
            self.skip_ops(after, end, EXIT_PADDING)
        } else {
            after
        };
        if completion >= end {
            return None;
        }
        if self.op(completion).is_some_and(is_jump) {
            let kind = match self.loop_jump(self.target(completion)?)? {
                Stmt::BreakStmt => ExitKind::Break,
                _ => ExitKind::Continue,
            };
            return Some(FinallyExit {
                completion,
                after: completion + 1,
                kind,
            });
        }
        let tail = self.constant_return_end(completion, end)?;
        let kind = if completion > after
            && self
                .loops
                .last()
                .and_then(|region| region.exit)
                .is_some_and(|resume| {
                    self.same_inline_return(completion, tail, resume, self.instrs.len())
                }) {
            ExitKind::Break
        } else {
            ExitKind::ConstantReturn
        };
        Some(FinallyExit {
            completion,
            after: tail,
            kind,
        })
    }

    fn legacy_pop_finally_return(&self, start: usize, end: usize) -> Option<FinallyExit> {
        let ins = self.instrs.get(start)?;
        if ins.op_name != "POP_FINALLY" {
            return None;
        }
        let (completion, after, kind) = match ins.op_arg? {
            0 => {
                let completion = self.match_ops(start + 1, end, &[(Op::POP_TOP, None)])?;
                let after = self.constant_return_end(completion, end)?;
                (completion, after, ExitKind::ConstantReturn)
            }
            1 => {
                let completion = self.match_ops(
                    start + 1,
                    end,
                    &[(Op::LEGACY_ROT_TWO, None), (Op::POP_TOP, None)],
                )?;
                let completion = self.skip_iterator_return_cleanup(completion, end);
                if completion >= end || self.op(completion) != Some(Op::RETURN_VALUE) {
                    return None;
                }
                (completion, completion + 1, ExitKind::ValueReturn)
            }
            _ => return None,
        };
        Some(FinallyExit {
            completion,
            after,
            kind,
        })
    }

    fn match_ops(&self, mut index: usize, end: usize, ops: &[(i32, Option<i32>)]) -> Option<usize> {
        for &(op, arg) in ops {
            if index >= end
                || self.op(index) != Some(op)
                || arg.is_some_and(|arg| self.arg(index) != Some(arg))
            {
                return None;
            }
            index = self.skip_transparent(index + 1, end);
        }
        Some(index)
    }

    fn match_finally_copy(
        &self,
        normal: usize,
        limit: usize,
        exceptional: Range<usize>,
        legacy: bool,
    ) -> Option<FinallyCopy> {
        self.match_finally_paths(normal..limit, exceptional, legacy, false)
    }

    fn match_duplicated_finally_return(
        &self,
        normal: Range<usize>,
        mut exceptional: Range<usize>,
        legacy: bool,
    ) -> Option<FinallyCopy> {
        if self.version < (3, 10) {
            return None;
        }
        if self.op(exceptional.end) == Some(Op::RERAISE)
            && self.arg(exceptional.end).unwrap_or_default() == 0
        {
            exceptional.end += 1;
        }
        let limit = normal.end;
        let copy = self.match_finally_paths(normal, exceptional, legacy, true)?;
        (copy.after == limit && copy.duplicated_return.is_some()).then_some(copy)
    }

    fn match_finally_paths(
        &self,
        normal: Range<usize>,
        exceptional: Range<usize>,
        legacy: bool,
        match_duplicated_return: bool,
    ) -> Option<FinallyCopy> {
        let limit = normal.end;
        let mut next = self.skip_transparent(normal.start, limit);
        let mut other = self.skip_transparent(exceptional.start, exceptional.end);
        let mut overrides_return = false;
        let mut duplicated_return: Option<FinallyExit> = None;
        let mut shared_tail_end = None;
        let mut offsets = BTreeMap::new();
        let mut jumps = Vec::new();
        while other < exceptional.end {
            offsets.insert(other, next);
            if let Some(exit) = self.exceptional_finally_exit(other, exceptional.end, legacy) {
                let (completion, discarded) =
                    self.normal_finally_exit(next, limit, exit, legacy)?;
                overrides_return |= discarded;
                next = completion;
                other = exit.after;
            } else {
                let actual = self.instrs.get(next).filter(|_| next < limit)?;
                let expected = self.instrs.get(other)?;
                if match_duplicated_return
                    && expected.op_code == Op::RERAISE
                    && expected.op_arg.unwrap_or_default() == 0
                {
                    // Some finalizers end each normal arm with the pending literal.
                    // Each corresponding exceptional arm resumes the active exception.
                    if let Some(after) = self.constant_return_end(next, limit) {
                        if !(actual.starts_line.is_none()
                            || (self.code.name == "<module>" && actual.arg_val.is_none()))
                        {
                            return None;
                        }
                        if let Some(previous) = duplicated_return {
                            if !self.same_inline_return(
                                next,
                                after,
                                previous.completion,
                                previous.after,
                            ) {
                                return None;
                            }
                        } else {
                            duplicated_return = Some(FinallyExit {
                                completion: next,
                                after,
                                kind: ExitKind::ConstantReturn,
                            });
                        }
                        next = self.skip_transparent(after, limit);
                        other = self.skip_transparent(other + 1, exceptional.end);
                        continue;
                    }
                }
                let resumes_pending = actual.op_code == Op::RETURN_VALUE
                    && ((is_jump(expected.op_code) && self.target(other) == Some(exceptional.end))
                        || (expected.op_code == Op::RERAISE
                            && !expected.is_jump_target
                            && expected.op_arg.unwrap_or_default() == 0));
                if resumes_pending {
                    overrides_return = true;
                } else if actual.op_code != expected.op_code {
                    // The exceptional await resumes through its local throw
                    // cleanup; the normal copy can place that block out of line.
                    if self.version >= (3, 12)
                        && expected.op_code == Op::CLEANUP_THROW
                        && actual.op_code == Op::END_SEND
                        && self.op(other + 1) == Some(Op::END_SEND)
                    {
                        other += 1;
                        continue;
                    }
                    if legacy || self.version < (3, 14) || shared_tail_end.is_some() {
                        return None;
                    }
                    let (resume, tail_end) =
                        self.match_finally_shared_tail(next, limit, other..exceptional.end)?;
                    shared_tail_end = Some(tail_end);
                    next = self.skip_transparent(next + 1, limit);
                    other = resume;
                    continue;
                } else if let Some(target) = self.target(other) {
                    jumps.push((target, self.target(next)?));
                } else if actual.arg_repr != expected.arg_repr {
                    return None;
                }
                next += 1;
                other += 1;
            }
            next = self.skip_transparent(next, limit);
            other = self.skip_transparent(other, exceptional.end);
        }
        let ends_with_raise = exceptional
            .clone()
            .rev()
            .find(|&index| self.op(index).is_some_and(|op| !PADDING.contains(&op)))
            .is_some_and(|index| self.op(index) == Some(Op::RAISE_VARARGS));
        overrides_return |= ends_with_raise
            && !jumps.iter().any(|&(target, _)| {
                self.skip_transparent(target, exceptional.end) == exceptional.end
            });
        offsets.insert(exceptional.end, next);
        for (target, normal_target) in jumps {
            let expected = self.skip_transparent(target, exceptional.end);
            let actual = self.skip_transparent(normal_target, limit);
            if offsets.get(&expected).copied().unwrap_or(expected) != actual {
                return None;
            }
        }
        if shared_tail_end.is_some_and(|tail_end| tail_end != next) {
            return None;
        }
        Some(FinallyCopy {
            after: next,
            overrides_return,
            duplicated_return,
            shared_tail_body: shared_tail_end.map(|_| normal.start..next),
        })
    }

    fn match_finally_shared_tail(
        &self,
        jump: usize,
        limit: usize,
        exceptional: Range<usize>,
    ) -> Option<(usize, usize)> {
        // A normal finalizer can join both arms of a conditional expression before
        // its final store or call. The exceptional copy can inline that shared
        // suffix into each arm and end both arms with RERAISE 0.
        if self.op(jump) != Some(Op::JUMP_FORWARD)
            || self.op(exceptional.end) != Some(Op::RERAISE)
            || self.arg(exceptional.end) != Some(0)
        {
            return None;
        }
        let fallthrough = self.skip_transparent(jump + 1, limit);
        let join = self
            .target(jump)
            .filter(|&join| fallthrough < join && join < limit)?;
        let mut actual = self.skip_transparent(join, limit);
        let mut other = exceptional.start;
        for _ in 0..MAX_DEPTH {
            if other >= exceptional.end {
                break;
            }
            let expected = self.instrs.get(other)?;
            if expected.op_code == Op::RERAISE && expected.op_arg == Some(0) {
                let resume = self.skip_transparent(other + 1, exceptional.end);
                return (resume < exceptional.end && actual > join && !expected.is_jump_target)
                    .then_some((resume, actual));
            }
            let ins = self.instrs.get(actual).filter(|_| actual < limit)?;
            if ins.op_code != expected.op_code
                || ins.op_arg != expected.op_arg
                || ins.arg_repr != expected.arg_repr
                || expected.target_offset.is_some()
                || !BytecodeComparer::values_equal(
                    ins.arg_val.as_ref(),
                    expected.arg_val.as_ref(),
                    0,
                )
                .is_ok_and(|equal| equal)
            {
                break;
            }
            actual = self.skip_transparent(actual + 1, limit);
            other = self.skip_transparent(other + 1, exceptional.end);
        }
        None
    }

    fn normal_finally_exit(
        &self,
        mut index: usize,
        end: usize,
        exceptional: FinallyExit,
        legacy: bool,
    ) -> Option<(usize, bool)> {
        let mut pops = 0;
        if matches!(exceptional.kind, ExitKind::ValueReturn) {
            let swap = if legacy {
                (Op::LEGACY_ROT_TWO, None)
            } else {
                (Op::SWAP, Some(2))
            };
            while let Some(next) = self.match_ops(index, end, &[swap, (Op::POP_TOP, None)]) {
                index = next;
                pops += 1;
            }
        } else {
            while index < end && self.op(index) == Some(Op::POP_TOP) {
                index = self.skip_transparent(index + 1, end);
                pops += 1;
            }
        }
        let iterators = match exceptional.kind {
            ExitKind::Break => usize::from(self.loops.last().is_some_and(|region| region.iterator)),
            ExitKind::Continue => 0,
            _ => self.loops.iter().filter(|region| region.iterator).count(),
        };
        if pops > iterators + 1 {
            return None;
        }
        let actual = self.instrs.get(index).filter(|_| index < end)?;
        let expected = self.instrs.get(exceptional.completion)?;
        let after = if is_jump(expected.op_code) {
            if !is_jump(actual.op_code) || self.target(index) != self.target(exceptional.completion)
            {
                return None;
            }
            index + 1
        } else {
            let length = exceptional.after - exceptional.completion;
            let after = index.checked_add(length)?;
            if !self.same_inline_return(index, after, exceptional.completion, exceptional.after)
                || after > end
            {
                return None;
            }
            after
        };
        Some((after, pops > iterators))
    }

    fn pending_finally_return(&self, copy: &FinallyCopy, limit: usize) -> Option<FinallyExit> {
        let completion = self.skip_iterator_return_cleanup(copy.after, limit);
        let after = if completion < limit && self.op(completion) == Some(Op::RETURN_VALUE) {
            completion + 1
        } else if copy.overrides_return {
            copy.after
        } else {
            return None;
        };
        Some(FinallyExit {
            completion,
            after,
            kind: ExitKind::ValueReturn,
        })
    }

    fn pending_context_return(&self, start: usize, limit: usize) -> Option<FinallyExit> {
        let mut cursor = start;
        for _ in 0..MAX_DEPTH {
            // With a value still on the stack, each manager first moves its
            // exit callable past that value. The caller consumes the cleanup.
            let rotate = if self.op(cursor) == Some(Op::LEGACY_POP_BLOCK) {
                self.skip_transparent(cursor + 1, limit)
            } else {
                cursor
            };
            if !matches!(self.op(rotate), Some(Op::SWAP | Op::LEGACY_ROT_TWO)) {
                return None;
            }
            let cleanup = self
                .with_cleanup(cursor, limit, true)
                .or_else(|| self.with_cleanup(cursor, limit, false))?;
            cursor = self.skip_transparent(cleanup.after, limit);
            let completion = self.skip_iterator_return_cleanup(cursor, limit);
            if completion < limit && self.op(completion) == Some(Op::RETURN_VALUE) {
                return Some(FinallyExit {
                    completion,
                    after: completion + 1,
                    kind: ExitKind::ValueReturn,
                });
            }
        }
        None
    }

    fn constant_finally_return(
        &self,
        boundary: usize,
        copy: &FinallyCopy,
        limit: usize,
        inlined: bool,
    ) -> Option<FinallyExit> {
        let completion = copy.after;
        let after = self.constant_return_end(completion, limit)?;
        let ins = self.instrs.get(completion)?;
        if self.code.name == "<module>" || ins.op_name == "LOAD_COMMON_CONSTANT" {
            return None;
        }
        // Pending literals are loaded after cleanup, on the original return line
        // through 3.9 and without a new source line in later versions.
        let is_pending = if self.version == (3, 9) {
            let line = self.source_line_at(boundary);
            line.is_some() && line == self.source_line_at(completion)
        } else {
            ins.starts_line.is_none() && (inlined || ins.arg_val.is_some())
        };
        is_pending.then_some(FinallyExit {
            completion,
            after,
            kind: ExitKind::ConstantReturn,
        })
    }

    fn inlined_finally_returns(
        &self,
        boundaries: impl Iterator<Item = usize>,
        range: Range<usize>,
        exceptional: &Range<usize>,
        legacy: bool,
    ) -> FinallyExits {
        let boundaries = boundaries
            .filter(|i| range.contains(i))
            .collect::<BTreeSet<_>>();
        let mut boundaries = boundaries.into_iter().peekable();
        let mut exits = BTreeMap::new();
        while let Some(index) = boundaries.next() {
            let start = index + usize::from(legacy);
            let exit = self
                .match_finally_copy(start, range.end, exceptional.clone(), legacy)
                .and_then(|copy| {
                    self.active_finally_exit(copy.after, range.end)
                        .or_else(|| self.constant_finally_return(index, &copy, range.end, true))
                        .or_else(|| {
                            legacy
                                .then(|| {
                                    self.legacy_empty_finally_return(
                                        start,
                                        copy.after,
                                        range.end,
                                        exceptional,
                                    )
                                })
                                .flatten()
                        })
                        .or_else(|| self.pending_finally_return(&copy, range.end))
                        .or_else(|| self.pending_finally_loop_jump(copy.after, range.end))
                })
                .or_else(|| {
                    (legacy
                        && self.op(start) == Some(Op::LEGACY_CALL_FINALLY)
                        && self.target(start) == Some(exceptional.start))
                    .then(|| self.skip_transparent(start + 1, range.end))
                    .and_then(|after| self.pending_finally_loop_jump(after, range.end))
                })
                .or_else(|| {
                    legacy
                        .then(|| {
                            self.legacy_call_finally_return(
                                start,
                                exceptional.start,
                                range.end,
                                false,
                            )
                        })
                        .flatten()
                })
                .or_else(|| {
                    let limit = boundaries.peek().copied().unwrap_or(range.end);
                    let copy = self.match_duplicated_finally_return(
                        start..limit,
                        exceptional.clone(),
                        legacy,
                    )?;
                    let mut exit = copy.duplicated_return?;
                    exit.after = copy.after;
                    Some(exit)
                });
            if let Some(exit) = exit.filter(|exit| exit.after > index) {
                exits.insert(index, exit);
            }
        }
        exits
    }

    fn pending_finally_loop_jump(&self, start: usize, end: usize) -> Option<FinallyExit> {
        let completion = self
            .skip_iterator_break_cleanup(start, end)
            .unwrap_or(start);
        if completion >= end || !self.op(completion).is_some_and(is_jump) {
            return None;
        }
        let kind = match self.loop_jump(self.target(completion)?)? {
            Stmt::BreakStmt => ExitKind::Break,
            Stmt::ContinueStmt => ExitKind::Continue,
            _ => return None,
        };
        Some(FinallyExit {
            completion,
            after: completion + 1,
            kind,
        })
    }

    fn after_finally_copy(
        &self,
        normal: usize,
        limit: usize,
        exceptional: Range<usize>,
    ) -> Option<usize> {
        let mut index = normal;
        for other in exceptional {
            let other = self.instrs.get(other)?;
            if PADDING.contains(&other.op_code) {
                continue;
            }
            index = self.skip_transparent(index, limit);
            let ins = self.instrs.get(index)?;
            if index >= limit || ins.op_code != other.op_code || ins.arg_repr != other.arg_repr {
                return None;
            }
            index += 1;
        }
        Some(self.follow_finally_jump(index, limit))
    }

    fn follow_finally_jump(&self, index: usize, limit: usize) -> usize {
        let next = self.skip_transparent(index, limit);
        if next < limit && self.op(next) == Some(Op::JUMP_FORWARD) {
            if let Some(resume) = self
                .target(next)
                .filter(|&resume| self.loop_jump(resume).is_none() && resume > next)
            {
                return resume.min(limit);
            }
        }
        next
    }

    fn skip_handler_end(&self, index: usize) -> usize {
        if self.op(index) == Some(Op::COPY)
            && self.op(index + 1) == Some(Op::POP_EXCEPT)
            && self.op(index + 2) == Some(Op::RERAISE)
        {
            index + 3
        } else {
            index
        }
    }

    fn read_handlers(
        &mut self,
        start: usize,
        end: usize,
        legacy: bool,
        stack: &SymbolicStack,
        normal: Option<&Range<usize>>,
        finalizer: Option<&Range<usize>>,
    ) -> DecodeResult<Handlers> {
        let mut index = self.skip_transparent(start, end);
        index = self.skip_star_dispatch_prelude(index, end);
        let mut result = Handlers {
            clauses: Vec::new(),
            resume: None,
            inlined_returns: Vec::new(),
            star_return: None,
            loop_backedges: Vec::new(),
            end: self.skip_handler_end(end),
        };
        while index < end {
            let Some(header) = self.read_handler_header(index, end, legacy)? else {
                if legacy && matches!(self.op(index), Some(Op::RERAISE | Op::LEGACY_END_FINALLY)) {
                    result.end = index + 1;
                }
                break;
            };
            let bound = header.next.unwrap_or(end);
            let (body, continuation, after) =
                self.read_handler_body(&header, bound, legacy, stack, normal, finalizer)?;
            match continuation {
                Some(HandlerContinuation::Jump(resume)) => {
                    result.resume = Some(
                        result
                            .resume
                            .map_or(resume, |previous| previous.min(resume)),
                    );
                }
                Some(HandlerContinuation::InlinedReturn(tail)) => {
                    result.inlined_returns.push((result.clauses.len(), tail));
                }
                Some(HandlerContinuation::ImplicitLoopBackedge(target)) => {
                    result.loop_backedges.push((result.clauses.len(), target));
                }
                None => {}
            }
            result.clauses.push(ExceptClause {
                exception_type: header.exception_type,
                variable_name: header.variable_name,
                body,
                is_star: header.is_star,
            });
            if let Some(next) = header.next {
                index = self.skip_transparent(next, end);
                if header.is_star && self.op(index) == Some(Op::POP_TOP) {
                    index = self.skip_transparent(index + 1, end);
                }
            } else {
                if legacy {
                    result.end = after;
                }
                break;
            }
        }
        if result.clauses.last().is_some_and(|clause| clause.is_star) {
            if finalizer.is_none() {
                result.star_return = self.star_handler_return(index, end);
            }
            if let Some(pop) = (index..end).find(|&i| self.op(i) == Some(Op::POP_EXCEPT)) {
                let after = self.skip_transparent(pop + 1, end);
                if self.op(after).is_some_and(is_jump) {
                    result.resume = self.target(after);
                }
            }
        }
        if result.clauses.is_empty() {
            return Err(fail("unrecognized exception dispatch"));
        }
        Ok(result)
    }

    fn restore_handler_returns(
        &mut self,
        handlers: &mut Handlers,
        normal: &mut Range<usize>,
        protected: &[Stmt],
        protected_range: Range<usize>,
        stack: &SymbolicStack,
    ) -> DecodeResult<Option<Range<usize>>> {
        if let Some(tail) = handlers.star_return.take() {
            if let Some(start) = self.handler_return_suffix(normal.clone(), tail.clone())? {
                normal.end = start;
            }
            return Ok(Some(tail));
        }
        let tails = std::mem::take(&mut handlers.inlined_returns);
        let terminates = |body: &[Stmt]| {
            matches!(
                body.last(),
                Some(
                    Stmt::RaiseStmt { .. }
                        | Stmt::ReturnStmt { .. }
                        | Stmt::BreakStmt
                        | Stmt::ContinueStmt
                )
            )
        };
        let mut with_tail = tails.iter().map(|(index, _)| *index).peekable();
        let all_paths_return = handlers.resume.is_none()
            && handlers.clauses.iter().enumerate().all(|(index, handler)| {
                with_tail.next_if_eq(&index).is_some() || terminates(&handler.body)
            });
        if let Some((_, first)) = tails.first().filter(|_| all_paths_return) {
            // A shared continuation can be duplicated in the successful path and in each clause.
            let normal_terminal = terminates(protected)
                || (normal.start < normal.end && self.op(normal.end - 1).is_some_and(is_return))
                || (matches!(protected.last(), Some(Stmt::TryStmt { .. }))
                    && self.has_return_copy(first.clone(), protected_range));
            let common_start = self
                .handler_return_suffix(normal.clone(), first.clone())?
                .or_else(|| normal_terminal.then_some(normal.end));
            if let Some(start) = common_start {
                let mut shared = true;
                for (_, tail) in tails.iter().skip(1) {
                    if self.handler_return_suffix(tail.clone(), first.clone())? != Some(tail.start)
                    {
                        shared = false;
                        break;
                    }
                }
                if shared {
                    normal.end = start;
                    return Ok(Some(first.clone()));
                }
            }
        }
        for (index, tail) in tails {
            let clause = handlers
                .clauses
                .get_mut(index)
                .ok_or_else(|| fail("exception continuation has no clause"))?;
            clause
                .body
                .extend(self.decompile_range(tail, &mut stack.clone())?);
        }
        Ok(None)
    }

    fn has_return_copy(&self, tail: Range<usize>, range: Range<usize>) -> bool {
        let end = range.end;
        range
            .into_iter()
            .any(|index| self.same_return_from_line(tail.clone(), index, end))
    }

    fn same_return_from_line(&self, tail: Range<usize>, other: usize, end: usize) -> bool {
        self.instrs
            .get(tail.start)
            .and_then(|ins| ins.starts_line)
            .is_some_and(|line| {
                self.instrs.get(other).and_then(|ins| ins.starts_line) == Some(line)
                    && self.same_inline_return(tail.start, tail.end, other, end)
            })
    }

    fn handler_return_suffix(
        &self,
        range: Range<usize>,
        tail: Range<usize>,
    ) -> DecodeResult<Option<usize>> {
        let instructions = self
            .instrs
            .get(range.clone())
            .ok_or_else(|| fail("exception continuation range out of bounds"))?;
        let tail = self
            .instrs
            .get(tail)
            .ok_or_else(|| fail("inlined exception continuation out of bounds"))?;
        let mut candidate = instructions
            .iter()
            .enumerate()
            .rev()
            .filter(|(_, ins)| !PADDING.contains(&ins.op_code));
        let mut start = range.end;
        for expected in tail
            .iter()
            .rev()
            .filter(|ins| !PADDING.contains(&ins.op_code))
        {
            let Some((index, actual)) = candidate.next() else {
                return Ok(None);
            };
            if actual.op_code != expected.op_code
                || actual.op_arg != expected.op_arg
                || actual.arg_repr != expected.arg_repr
                || !BytecodeComparer::values_equal(
                    actual.arg_val.as_ref(),
                    expected.arg_val.as_ref(),
                    0,
                )?
            {
                return Ok(None);
            }
            start = range.start + index;
        }
        Ok(Some(start))
    }

    fn star_handler_return(&self, start: usize, end: usize) -> Option<Range<usize>> {
        if self.version < (3, 12) {
            return None;
        }
        // After merging the exception group, the no-reraise path can carry
        // an inlined copy of the return that follows the entire try statement.
        let prepare = (start..end)
            .rev()
            .find(|&i| self.op(i) == Some(Op::CALL_INTRINSIC_2) && self.arg(i) == Some(1))?;
        let copy = self.skip_transparent(prepare + 1, end);
        let branch = self.skip_transparent(copy + 1, end);
        if self.op(copy) != Some(Op::COPY)
            || self.arg(copy) != Some(1)
            || self.op(branch) != Some(Op::POP_JUMP_IF_NOT_NONE)
        {
            return None;
        }
        let discard = self.skip_transparent(branch + 1, end);
        let restore = self.skip_transparent(discard + 1, end);
        let reraise = self
            .target(branch)
            .filter(|&target| restore < target && target < end)?;
        let swap = self.skip_transparent(reraise, end);
        let pop = self.skip_transparent(swap + 1, end);
        let raise = self.skip_transparent(pop + 1, end);
        if self.op(discard) != Some(Op::POP_TOP)
            || self.op(restore) != Some(Op::POP_EXCEPT)
            || self.op(swap) != Some(Op::SWAP)
            || self.arg(swap) != Some(2)
            || self.op(pop) != Some(Op::POP_EXCEPT)
            || self.op(raise) != Some(Op::RERAISE)
            || self.arg(raise) != Some(0)
            || self.skip_transparent(raise + 1, end) != end
        {
            return None;
        }
        let tail =
            self.inlined_handler_return(self.skip_transparent(restore + 1, reraise), reraise)?;
        (self.skip_transparent(tail.end, reraise) == reraise).then_some(tail)
    }

    fn has_shared_star_return(&self, child: usize, parent: usize) -> bool {
        let limit = self.handler_limit(child);
        if self.skip_handler_end(limit) != parent {
            return false;
        }
        self.star_handler_return(child + 1, limit)
            .zip(self.star_handler_return(parent + 1, self.handler_limit(parent)))
            .is_some_and(|(inner, outer)| {
                inner.len() == outer.len()
                    && self.same_inline_return(inner.start, inner.end, outer.start, outer.end)
            })
    }

    fn skip_star_dispatch_prelude(&self, index: usize, end: usize) -> usize {
        let take = |cursor, op, arg| {
            let cursor = self.skip_transparent(cursor, end);
            (cursor < end && self.op(cursor) == Some(op) && self.arg(cursor) == Some(arg))
                .then_some(cursor + 1)
        };
        let next = take(index, Op::BUILD_LIST, 0)
            .and_then(|next| take(next, Op::COPY, 2))
            .or_else(|| {
                let next = take(index, Op::COPY, 1)?;
                let next = take(next, Op::BUILD_LIST, 0)?;
                take(next, Op::SWAP, 2)
            });
        next.map_or(index, |next| self.skip_transparent(next, end))
    }

    fn read_handler_header(
        &mut self,
        index: usize,
        end: usize,
        legacy: bool,
    ) -> DecodeResult<Option<HandlerHeader>> {
        let (exception_type, mut start, next, is_star) = if self.op(index) == Some(Op::POP_TOP) {
            (None, index, None, false)
        } else {
            if legacy && self.op(index) != Some(Op::LEGACY_DUP_TOP) {
                return Ok(None);
            }
            let type_start = index + usize::from(legacy);
            let Some(check) = self.exception_match(type_start, end, legacy) else {
                return Ok(None);
            };
            let exception_type = self
                .evaluate_expression(type_start..check)?
                .ok_or_else(|| fail("exception type is not a single expression"))?;
            let is_star = self.op(check) == Some(Op::CHECK_EG_MATCH);
            let mut jump = check;
            if self.op(check) != Some(Op::LEGACY_JUMP_IF_NOT_EXC_MATCH) {
                jump = self.skip_transparent(check + 1, end);
                if is_star && self.is_copy_top(jump) {
                    jump = self.skip_transparent(jump + 1, end);
                }
                if !matches!(
                    self.op(jump),
                    Some(Op::POP_JUMP_IF_FALSE | Op::POP_JUMP_IF_NONE)
                ) {
                    return Ok(None);
                }
            }
            let next = self.require_target(self.instruction(jump)?)?;
            if next <= jump || next > end {
                return Err(fail("exception clause skip is outside its dispatch"));
            }
            (
                Some(exception_type),
                self.skip_transparent(jump + 1, end),
                Some(next),
                is_star,
            )
        };
        let mut variable_name = None;
        if legacy {
            let pop_count = (start..end)
                .take(3)
                .take_while(|&i| self.op(i) == Some(Op::POP_TOP))
                .count();
            if pop_count == 0 {
                return Ok(None);
            }
            start += pop_count;
            if pop_count < 3 && self.op(start).is_some_and(is_store) {
                variable_name = Some(operand_text(self.instruction(start)?));
                start = self.skip_ops(start + 1, end, &[Op::POP_TOP]);
            }
        } else if self.op(start).is_some_and(is_store) {
            variable_name = Some(operand_text(self.instruction(start)?));
            start += 1;
        } else if self.op(start) == Some(Op::POP_TOP) {
            start += 1;
        }
        Ok(Some(HandlerHeader {
            exception_type,
            variable_name,
            start,
            next,
            is_star,
        }))
    }

    fn read_handler_body(
        &mut self,
        header: &HandlerHeader,
        mut bound: usize,
        legacy: bool,
        outer_stack: &SymbolicStack,
        normal: Option<&Range<usize>>,
        finalizer: Option<&Range<usize>>,
    ) -> DecodeResult<(Vec<Stmt>, Option<HandlerContinuation>, usize)> {
        let mut start = header.start;
        if start > bound {
            return Err(fail("exception handler body starts after its end"));
        }
        let clause_end = bound;
        let mut binding_finally = None;
        if legacy
            && header.variable_name.is_some()
            && self.op(start) == Some(Op::LEGACY_SETUP_FINALLY)
        {
            let target = self.require_target(self.instruction(start)?)?;
            if target > start && target <= bound {
                start += 1;
                bound = target;
                if self.version == (3, 8) {
                    binding_finally = Some(target);
                }
            }
        }
        if header.is_star {
            let end = self.star_clause_end(start, bound);
            let body = self.decompile_range(start..end, &mut outer_stack.clone())?;
            return Ok((body, None, end));
        }
        let (stop, exits) = self.handler_branch_exits(start, bound, legacy, header, finalizer);
        let popped_exception = stop < bound && self.op(stop) == Some(Op::POP_EXCEPT);
        let body_end = if popped_exception {
            self.before_exception_pop(start, stop)
        } else {
            self.exception_binding_cleanup(start, stop, header.variable_name.as_deref())
                .unwrap_or(stop)
        };
        let mut stack = outer_stack.clone();
        let mut body = self.decompile_with_finally_exits(start..body_end, &mut stack, exits)?;
        let mut next = self.skip_cleanup_variable(
            stop + usize::from(popped_exception),
            bound,
            header.variable_name.as_deref(),
        );
        if let Some(cleanup) = binding_finally {
            if popped_exception
                && next < bound
                && self.op(next) == Some(Op::LEGACY_CALL_FINALLY)
                && self.target(next) == Some(cleanup)
            {
                // An explicit exit invokes the binding cleanup before its jump or return.
                next = self.skip_transparent(next + 1, bound);
            } else if stop == bound {
                // Normal completion leaves the exception after clearing the binding.
                let marker = self.skip_cleanup_variable(
                    cleanup,
                    clause_end,
                    header.variable_name.as_deref(),
                );
                if marker > cleanup
                    && marker + 1 < clause_end
                    && self.op(marker) == Some(Op::LEGACY_END_FINALLY)
                    && self.op(marker + 1) == Some(Op::POP_EXCEPT)
                {
                    bound = clause_end;
                    next = self.skip_transparent(marker + 2, bound);
                }
            }
        }
        if popped_exception {
            next = self.skip_handler_exit_cleanup(
                next,
                bound,
                legacy,
                stack.count() > outer_stack.count(),
            );
        }
        let mut continuation = None;
        if next < bound {
            let pending = finalizer
                .filter(|_| popped_exception)
                .and_then(|range| self.match_finally_copy(next, bound, range.clone(), legacy))
                .and_then(|copy| {
                    // A clause that runs the finalizer before its next dispatch, rather
                    // than jumping to the normal copy, can also be returning None.
                    self.constant_finally_return(next, &copy, bound, self.version >= (3, 14))
                        .or_else(|| {
                            self.pending_finally_return(&copy, bound)
                                .filter(|_| stack.count() > outer_stack.count())
                        })
                });
            if let Some((stmt, after)) = self.try_finally_exit(next, bound, &mut stack)? {
                body.push(stmt);
                next = after;
            } else if let Some(exit) = pending {
                body.push(self.finally_exit_statement(exit, &mut stack)?);
                next = exit.after;
            } else if self.op(next).is_some_and(is_jump) {
                let target = self.require_target(self.instruction(next)?)?;
                if let Some(stmt) = self.loop_jump(target) {
                    if matches!(stmt, Stmt::ContinueStmt)
                        && if legacy {
                            self.instruction(next)?.starts_line.is_none()
                                && !matches!(
                                    self.op(self.skip_transparent(next + 1, bound)),
                                    Some(Op::LEGACY_POP_BLOCK | Op::POP_EXCEPT)
                                )
                        } else {
                            popped_exception && self.instruction(stop)?.starts_line.is_none()
                        }
                    {
                        continuation = Some(HandlerContinuation::ImplicitLoopBackedge(target));
                    }
                    body.push(stmt);
                } else {
                    continuation = Some(HandlerContinuation::Jump(target));
                }
                next += 1;
            } else if let Some(tail) = normal
                .filter(|_| popped_exception && stack.count() == outer_stack.count())
                .and_then(|_| self.constant_return_end(next, bound).map(|end| next..end))
                .filter(|tail| {
                    normal.is_some_and(|normal| {
                        self.handler_return_suffix(normal.clone(), tail.clone())
                            .is_ok_and(|start| start.is_some())
                            && (legacy
                                || self.same_return_from_line(
                                    tail.clone(),
                                    normal.start,
                                    normal.end,
                                ))
                    })
                })
            {
                next = tail.end;
                continuation = Some(HandlerContinuation::InlinedReturn(tail));
            } else if let Some(after) =
                self.read_handler_return(next..bound, &mut stack, outer_stack.count(), &mut body)?
            {
                next = after;
            } else if popped_exception
                && stack.count() == outer_stack.count()
                && let Some(tail) = self.inlined_handler_return(next, bound)
            {
                next = tail.end;
                continuation = Some(HandlerContinuation::InlinedReturn(tail));
            }
        }
        Ok((body, continuation, next))
    }

    fn read_handler_return(
        &mut self,
        range: Range<usize>,
        stack: &mut SymbolicStack,
        stack_floor: usize,
        body: &mut Vec<Stmt>,
    ) -> DecodeResult<Option<usize>> {
        let mut next = range.start;
        let returned = self.skip_transparent(next + 1, range.end);
        if self.op(next) == Some(Op::LOAD_CONST)
            && returned < range.end
            && self.op(returned) == Some(Op::RETURN_VALUE)
        {
            self.execute_instruction(next, stack, body)?;
            next = returned;
        }
        let ins = self.instruction(next)?;
        if !is_return(ins.op_code) {
            return Ok(None);
        }
        if self.code.name != "<module>" {
            let from_return_const = ins.op_code == Op::RETURN_CONST;
            let value = if from_return_const {
                Some(constant(ins.arg_val.clone()))
            } else if stack.count() > stack_floor {
                Some(stack.pop()?)
            } else {
                None
            };
            body.push(Stmt::ReturnStmt {
                value: value.map(Box::new),
                from_return_const,
            });
        }
        Ok(Some(next + 1))
    }

    fn exception_binding_cleanup(
        &self,
        start: usize,
        stop: usize,
        name: Option<&str>,
    ) -> Option<usize> {
        // A raising clause has no POP_EXCEPT on its successful dispatch path.
        // Its out-of-line binding cleanup still ends with RERAISE 1.
        let name = name?;
        if self.op(stop) != Some(Op::RERAISE) || self.arg(stop) != Some(1) {
            return None;
        }
        let first = self.instrs.get(start)?.offset;
        self.code.exception_table.iter().find_map(|entry| {
            let cleanup = self.index_of(entry.target)?;
            (entry.last_i
                && entry.start >= first
                && entry.end <= entry.target
                && start < cleanup
                && cleanup < stop
                && self.skip_cleanup_variable(cleanup, stop + 1, Some(name)) == stop)
                .then_some(cleanup)
        })
    }

    fn skip_handler_exit_cleanup(
        &self,
        start: usize,
        bound: usize,
        legacy: bool,
        carries_value: bool,
    ) -> usize {
        let next = self
            .skip_iterator_break_cleanup(start, bound)
            .unwrap_or(start);
        if carries_value {
            let rotate = if legacy {
                (Op::LEGACY_ROT_FOUR, None)
            } else {
                (Op::SWAP, Some(2))
            };
            let mut cursor = next;
            for _ in 0..MAX_DEPTH {
                if legacy && self.version == (3, 10) {
                    // Leaving an enclosing bound handler first pops the block
                    // that protects its exception variable.
                    cursor = self.skip_ops(cursor, bound, &[Op::LEGACY_POP_BLOCK]);
                }
                let Some(pop) = self.match_ops(cursor, bound, &[rotate, (Op::POP_EXCEPT, None)])
                else {
                    break;
                };
                cursor = self.skip_cleanup_variable(pop, bound, None);
                if cursor < bound && self.op(cursor) == Some(Op::RETURN_VALUE) {
                    return cursor;
                }
            }
        }
        let completion = self.skip_ops(next, bound, &[Op::POP_EXCEPT]);
        if completion > next && self.constant_return_end(completion, bound).is_some() {
            // A constant return can unwind several nested except clauses.
            return completion;
        }
        if legacy && self.op(next) == Some(Op::LEGACY_POP_BLOCK) {
            let completion = self.skip_ops(next, bound, &[Op::LEGACY_POP_BLOCK]);
            let completion = self.skip_transparent(completion, bound);
            if self.constant_return_end(completion, bound).is_some() {
                return completion;
            }
        }
        next
    }

    fn before_exception_pop(&self, start: usize, mut pop: usize) -> usize {
        while pop > start
            && matches!(
                self.op(pop - 1),
                Some(Op::SWAP | Op::LEGACY_ROT_FOUR | Op::LEGACY_ROT_TWO | Op::LEGACY_POP_BLOCK)
            )
        {
            pop -= 1;
        }
        pop
    }

    fn handler_branch_exits(
        &self,
        start: usize,
        bound: usize,
        legacy: bool,
        header: &HandlerHeader,
        finalizer: Option<&Range<usize>>,
    ) -> (usize, FinallyExits) {
        let mut exits = FinallyExits::new();
        let mut cursor = start;
        loop {
            let pop = self.handler_body_stop(cursor, bound, legacy);
            if pop >= bound || self.op(pop) != Some(Op::POP_EXCEPT) {
                return (pop, exits);
            }
            let next = self.skip_cleanup_variable(pop + 1, bound, header.variable_name.as_deref());
            let exit = self.active_finally_exit(next, bound).or_else(|| {
                let copy = self.match_finally_copy(next, bound, finalizer?.clone(), legacy)?;
                self.constant_finally_return(next, &copy, bound, true)
                    .or_else(|| self.pending_finally_return(&copy, bound))
            });
            let Some(exit) = exit.filter(|exit| {
                (cursor..pop).any(|i| {
                    self.op(i).is_some_and(Op::is_conditional_jump)
                        && self
                            .target(i)
                            .is_some_and(|target| exit.after <= target && target < bound)
                })
            }) else {
                // Keep reading if the loop can exhaust after an early return
                // has already popped this exception on a different path.
                if let Some(after) = self
                    .constant_return_end(next, bound)
                    .or_else(|| {
                        (next < bound && self.op(next) == Some(Op::RETURN_VALUE))
                            .then_some(next + 1)
                    })
                    .filter(|&after| {
                        (cursor..pop).any(|i| {
                            self.op(i) == Some(Op::FOR_ITER)
                                && self
                                    .target(i)
                                    .is_some_and(|target| after <= target && target < bound)
                        })
                    })
                {
                    cursor = after;
                    continue;
                }
                return (pop, exits);
            };
            exits.insert(self.before_exception_pop(cursor, pop), exit);
            cursor = exit.after;
        }
    }

    fn inlined_handler_return(&self, start: usize, bound: usize) -> Option<Range<usize>> {
        // The optimizer can place a shared continuation directly after POP_EXCEPT
        // and the binding cleanup. Its return expression is evaluated outside the handler.
        for index in start..bound {
            let ins = self.instrs.get(index)?;
            if (index > start && ins.is_jump_target)
                || ins.target_offset.is_some()
                || matches!(
                    ins.op_code,
                    Op::PUSH_EXC_INFO
                        | Op::POP_EXCEPT
                        | Op::RAISE_VARARGS
                        | Op::RERAISE
                        | Op::LEGACY_END_FINALLY
                )
                || self
                    .code
                    .exception_table
                    .iter()
                    .any(|entry| entry.target == ins.offset)
            {
                break;
            }
            if is_return(ins.op_code) {
                return Some(start..index + 1);
            }
        }
        None
    }

    fn handler_body_stop(&self, start: usize, end: usize, legacy: bool) -> usize {
        let mut nested = 0usize;
        let mut i = start;
        while i < end {
            let child_end = match self.op(i) {
                Some(Op::PUSH_EXC_INFO) if !legacy => {
                    let limit = self.handler_limit(i);
                    let after = self.skip_handler_end(limit);
                    (limit < after && after <= end).then_some(after)
                }
                Some(Op::LEGACY_SETUP_FINALLY) if legacy => self.legacy_child_except_join(i, end),
                _ => None,
            };
            if let Some(after) = child_end {
                i = after;
                continue;
            }
            match self.op(i) {
                Some(Op::PUSH_EXC_INFO) => nested += 1,
                Some(Op::LEGACY_SETUP_FINALLY | Op::LEGACY_SETUP_WITH) if legacy => nested += 1,
                Some(Op::POP_EXCEPT | Op::RERAISE | Op::LEGACY_END_FINALLY) if nested == 0 => {
                    return i;
                }
                Some(Op::POP_EXCEPT | Op::LEGACY_POP_BLOCK) => nested = nested.saturating_sub(1),
                _ => {}
            }
            i += 1;
        }
        end
    }

    fn legacy_child_except_join(&self, setup: usize, end: usize) -> Option<usize> {
        // A normally completing child jumps from its POP_BLOCK over the
        // whole dispatch, including the binding cleanup and final reraise.
        let handler = self.target(setup)?;
        if handler <= setup + 1 || handler >= end {
            return None;
        }
        let jump = handler - 1;
        if let Some(join) = self.target(jump)
            && self.op(jump) == Some(Op::JUMP_FORWARD)
            && self.op(jump - 1) == Some(Op::LEGACY_POP_BLOCK)
            && handler < join
            && join <= end
            && self.looks_like_except(handler, join, true)
        {
            return Some(join);
        }
        self.legacy_terminal_dispatch_end(setup, handler, end)
    }

    fn legacy_terminal_dispatch_end(
        &self,
        setup: usize,
        handler: usize,
        end: usize,
    ) -> Option<usize> {
        if self.version != (3, 10) {
            return None;
        }
        let pops = self.legacy_pop_blocks(setup + 1, handler);
        match self.op(handler.checked_sub(1)?) {
            Some(Op::RAISE_VARARGS) if pops.is_empty() => {}
            Some(Op::RETURN_VALUE) => {
                let pop = pops.last().copied()?;
                let start = self.skip_ops(pop + 1, handler, &[Op::POP_EXCEPT]);
                if self.inlined_handler_return(start, handler)?.end != handler {
                    return None;
                }
            }
            _ => return None,
        }
        // Follow rejected clauses to their dispatch's own RERAISE, rather
        // than treating a POP_EXCEPT in the success path as the parent exit.
        let mut clause = handler;
        for _ in 0..MAX_DEPTH {
            if clause >= end {
                break;
            }
            if self.op(clause) == Some(Op::RERAISE) && self.arg(clause) == Some(0) {
                return (clause > handler).then_some(clause + 1);
            }
            if self.op(clause) != Some(Op::LEGACY_DUP_TOP) {
                break;
            }
            clause = self
                .target(self.exception_match(clause + 1, end, true)?)
                .filter(|&target| target > clause)?;
        }
        None
    }

    fn star_clause_end(&self, start: usize, end: usize) -> usize {
        let offset = self.instrs.get(start).map(|ins| ins.offset);
        let protected = self
            .code
            .exception_table
            .iter()
            .find(|entry| Some(entry.start) == offset && entry.depth >= 4)
            .and_then(|entry| self.index_of(entry.end))
            .filter(|&target| target <= end);
        protected.unwrap_or_else(|| {
            (start..end)
                .find(|&i| {
                    self.op(i) == Some(Op::LIST_APPEND)
                        || (self.op(i) == Some(Op::JUMP_FORWARD)
                            && self.target(i).is_some_and(|target| target >= end))
                })
                .unwrap_or(end)
        })
    }

    fn skip_cleanup_variable(&self, index: usize, end: usize, name: Option<&str>) -> usize {
        let index = self.skip_transparent(index, end);
        if index + 2 >= end
            || !self.is_none_load(index)
            || !self.op(index + 1).is_some_and(is_store)
            || !matches!(
                self.op(index + 2),
                Some(Op::DELETE_NAME | Op::DELETE_FAST | Op::DELETE_DEREF | Op::DELETE_GLOBAL)
            )
        {
            return index;
        }
        let stored = self.instrs.get(index + 1).map(operand_text);
        let deleted = self.instrs.get(index + 2).map(operand_text);
        if stored == deleted && name.is_none_or(|name| stored.as_deref() == Some(name)) {
            self.skip_transparent(index + 3, end)
        } else {
            index
        }
    }

    pub(super) fn try_except_return(
        &self,
        index: usize,
        end: usize,
        stack: &mut SymbolicStack,
    ) -> Recognition<Stmt> {
        if self.code.name == "<module>" {
            return Ok(None);
        }
        let before = if matches!(self.op(index), Some(Op::SWAP | Op::LEGACY_ROT_FOUR)) {
            self.skip_transparent(index + 1, end)
        } else {
            index
        };
        if before >= end || self.op(before) != Some(Op::POP_EXCEPT) {
            return Ok(None);
        }
        let after = self.skip_cleanup_variable(before + 1, end, None);
        if after >= end {
            return Ok(None);
        }
        match self.op(after) {
            Some(Op::RETURN_CONST) => Ok(Some((
                return_stmt(
                    constant(self.instruction(after)?.arg_val.clone()),
                    before != index,
                ),
                after + 1,
            ))),
            Some(Op::RETURN_VALUE) => {
                let value = if stack.count() > 0 {
                    Some(Box::new(stack.pop()?))
                } else {
                    None
                };
                Ok(Some((
                    Stmt::ReturnStmt {
                        value,
                        from_return_const: false,
                    },
                    after + 1,
                )))
            }
            _ => Ok(None),
        }
    }

    pub(super) fn try_legacy_try(
        &mut self,
        index: usize,
        end: usize,
        stack: &SymbolicStack,
    ) -> Recognition<Vec<Stmt>> {
        if self.version == (3, 8)
            && self.is_none_load(index)
            && self.op(index + 1) == Some(Op::LEGACY_SETUP_FINALLY)
        {
            let setup = index + 1;
            let handler = self.require_target(self.instruction(setup)?)?;
            if setup < handler
                && handler < end
                && let Some(finalizer) = self.legacy_padded_finally_range(handler, end)
            {
                return self
                    .read_legacy_try(setup, handler, end, stack, Some(finalizer))
                    .map(Some);
            }
        }
        if self.op(index) != Some(Op::LEGACY_SETUP_FINALLY) {
            return Ok(None);
        }
        let handler = self.require_target(self.instruction(index)?)?;
        if handler <= index || handler > end {
            return Ok(None);
        }
        if self.op(index + 1) == Some(Op::LEGACY_SETUP_FINALLY)
            && let Some(chain) = self.legacy_terminal_finally_chain(index, end)
        {
            return self.read_terminal_finally_chain(chain, stack).map(Some);
        }
        self.read_legacy_try(index, handler, end, stack, None)
            .map(Some)
    }

    fn legacy_padded_finally_range(
        &self,
        start: usize,
        end: usize,
    ) -> Option<(Range<usize>, usize)> {
        let (_, after) = self.legacy_finally_range(start, end)?;
        let close = if self.op(after - 1) == Some(Op::LEGACY_END_FINALLY) {
            after - 1
        } else {
            self.skip_transparent(after, end)
        };
        // 3.8 reserves a stack slot before SETUP_FINALLY when the finalizer
        // can return. POP_FINALLY and the trailing POP_TOP discard that slot.
        (close + 1 < end
            && self.op(close) == Some(Op::LEGACY_END_FINALLY)
            && self.op(close + 1) == Some(Op::POP_TOP)
            && (start..close).any(|i| self.legacy_pop_finally_return(i, close).is_some()))
        .then_some((start..close, close + 2))
    }

    fn read_legacy_try(
        &mut self,
        index: usize,
        handler: usize,
        end: usize,
        stack: &SymbolicStack,
        padded: Option<(Range<usize>, usize)>,
    ) -> DecodeResult<(Vec<Stmt>, usize)> {
        let mut pops = self.legacy_pop_blocks(index + 1, handler);
        if self.with_depth > 0 {
            while pops
                .last()
                .is_some_and(|&pop| self.pending_context_return(pop, handler).is_some())
            {
                pops.pop();
            }
        }
        let pop = pops.last().copied();
        let body_end = pop.unwrap_or(handler);
        let normal = self.skip_transparent(pop.map_or(handler, |pop| pop + 1), handler);
        if padded.is_none()
            && self.looks_like_except(handler, end, true)
            && !self.legacy_constant_finalizer(normal, handler, end)
        {
            let (body_end, normal) =
                if self.legacy_except_wraps_terminal_dispatch(index + 1, handler, &pops) {
                    (handler, handler)
                } else {
                    (body_end, normal)
                };
            self.active_handlers.insert(handler);
            let result =
                self.decompile_legacy_except(index + 1..body_end, normal..handler, end, stack);
            self.active_handlers.remove(&handler);
            return result;
        }
        let has_slot = padded.is_some();
        let (exceptional, handler_end) = padded
            .or_else(|| self.legacy_finally_range(handler, end))
            .ok_or_else(|| fail("legacy finally has no end marker"))?;
        let finally = self.read_finally_range(exceptional.clone(), true, stack)?;
        let copy = self
            .match_finally_copy(normal, handler, exceptional.clone(), true)
            .or_else(|| {
                self.match_duplicated_finally_return(normal..handler, exceptional.clone(), true)
            });
        let pending = copy
            .as_ref()
            .and_then(|copy| {
                copy.duplicated_return
                    .filter(|_| self.code.name != "<module>")
                    .or_else(|| self.constant_finally_return(body_end, copy, handler, false))
                    .or_else(|| {
                        self.legacy_empty_finally_return(
                            body_end + 1,
                            copy.after,
                            handler,
                            &exceptional,
                        )
                    })
                    .or_else(|| self.pending_finally_return(copy, handler))
                    .or_else(|| {
                        (self.with_depth > 0)
                            .then(|| self.pending_context_return(copy.after, handler))
                            .flatten()
                    })
            })
            .or_else(|| self.legacy_call_finally_return(normal, handler, handler, has_slot));
        let after_copy = copy
            .as_ref()
            .map(|copy| self.follow_finally_jump(copy.after, handler));
        let trailing = after_copy
            .filter(|_| pending.is_none())
            .filter(|&next| !self.op(next).is_some_and(is_return))
            .and_then(|next| self.inlined_handler_return(next, handler));
        let mut protected_end = body_end;
        if let Some(exit) = pending {
            let tail = self.skip_transparent(exit.after, handler);
            if self.op(tail) == Some(Op::RERAISE)
                && self.skip_transparent(tail + 1, handler) == handler
                && (index + 1..body_end).any(|i| {
                    self.op(i) == Some(Op::LEGACY_SETUP_FINALLY)
                        && self
                            .target(i)
                            .is_some_and(|start| i < start && start < body_end)
                })
            {
                // The final POP_BLOCK belongs to a return inside a child handler.
                protected_end = handler;
            }
        }
        if let Some(tail) = &trailing {
            // The nested try's normal and exceptional paths can each have a copy of the finalizer.
            for &previous in pops.iter().rev().skip(1) {
                let previous_tail = self
                    .after_finally_copy(previous + 1, protected_end, exceptional.clone())
                    .and_then(|start| self.inlined_handler_return(start, protected_end));
                let Some(previous_tail) = previous_tail else {
                    break;
                };
                let matching_copy = self.instruction(previous)?.is_jump_target
                    || (self.version == (3, 10)
                        && self.same_return_from_line(previous_tail.clone(), tail.start, tail.end));
                if !matching_copy
                    || self.handler_return_suffix(previous_tail.clone(), tail.clone())?
                        != Some(previous_tail.start)
                {
                    break;
                }
                protected_end = previous;
            }
        }
        let copies = self.inlined_finally_returns(
            pops.iter().copied(),
            index + 1..protected_end,
            &exceptional,
            true,
        );
        let mut body_stack = stack.clone();
        let mut body =
            self.decompile_with_finally_exits(index + 1..protected_end, &mut body_stack, copies)?;
        let returned = pending.filter(|exit| {
            protected_end <= body_end
                && (matches!(exit.kind, ExitKind::ConstantReturn)
                    || body_stack.count() > stack.count())
        });
        if let Some(exit) = returned {
            body.push(self.finally_exit_statement(exit, &mut body_stack)?);
        }
        let next = if let Some(next) = after_copy {
            if returned.is_some() {
                handler_end
            } else if next == handler
                && protected_end == index + 1
                && matches!(
                    finally.last(),
                    Some(Stmt::ReturnStmt { .. } | Stmt::RaiseStmt { .. })
                )
            {
                if let Some(value) = self.discarded_finally_literal()? {
                    body.push(return_stmt(value, false));
                }
                handler_end
            } else {
                self.target(next)
                    .filter(|&target| self.op(next) == Some(Op::JUMP_FORWARD) && target > handler)
                    .unwrap_or(handler_end)
            }
        } else {
            handler_end
        };
        let mut statements = vec![attach_finally(body, finally)];
        if let Some(tail) = trailing {
            statements.extend(self.decompile_range(tail, &mut body_stack)?);
        }
        Ok((statements, next.min(end)))
    }

    fn legacy_call_finally_return(
        &self,
        normal: usize,
        handler: usize,
        limit: usize,
        has_slot: bool,
    ) -> Option<FinallyExit> {
        if self.code.name == "<module>" {
            return None;
        }
        let call = if has_slot {
            self.match_ops(
                normal,
                limit,
                &[(Op::LEGACY_ROT_TWO, None), (Op::POP_TOP, None)],
            )
            .unwrap_or(normal)
        } else {
            normal
        };
        if self.op(call) != Some(Op::LEGACY_CALL_FINALLY) || self.target(call) != Some(handler) {
            return None;
        }
        if call >= limit {
            return None;
        }
        let mut completion = self.skip_transparent(call + 1, limit);
        if has_slot && self.op(completion) == Some(Op::POP_TOP) {
            completion = self.skip_transparent(completion + 1, limit);
        }
        if let Some(after) = self.constant_return_end(completion, limit) {
            return Some(FinallyExit {
                completion,
                after,
                kind: ExitKind::ConstantReturn,
            });
        }
        if self.with_depth > 0
            && let Some(exit) = self.pending_context_return(completion, limit)
        {
            return Some(exit);
        }
        let completion = self.skip_iterator_return_cleanup(completion, limit);
        (completion < limit && self.op(completion) == Some(Op::RETURN_VALUE)).then_some(
            FinallyExit {
                completion,
                after: completion + 1,
                kind: ExitKind::ValueReturn,
            },
        )
    }

    fn legacy_empty_finally_return(
        &self,
        start: usize,
        completion: usize,
        limit: usize,
        exceptional: &Range<usize>,
    ) -> Option<FinallyExit> {
        // In 3.10 an empty finalizer labels the pending return with its own
        // line. On fallthrough it instead leaves a NOP before the next suite.
        if self.version != (3, 10) || !exceptional.is_empty() || start != completion {
            return None;
        }
        Some(FinallyExit {
            completion,
            after: self.constant_return_end(completion, limit)?,
            kind: ExitKind::ConstantReturn,
        })
    }

    fn legacy_terminal_finally_chain(
        &self,
        mut start: usize,
        end: usize,
    ) -> Option<TerminalFinallyChain> {
        let mut layers = Vec::new();
        let mut upper = end;
        let mut next = end;
        for _ in 0..MAX_DEPTH {
            if self.op(start) != Some(Op::LEGACY_SETUP_FINALLY) {
                break;
            }
            let handler = self
                .target(start)
                .filter(|&handler| start < handler && handler < upper)?;
            if self.looks_like_except(handler, upper, true) {
                return None;
            }
            let (exceptional, after) = self.legacy_finally_range(handler, upper)?;
            if !matches!(
                self.op(exceptional.end),
                Some(Op::RERAISE | Op::LEGACY_END_FINALLY)
            ) {
                return None;
            }
            if layers.is_empty() {
                next = after;
            }
            layers.push(FinallyLayer {
                handler,
                exceptional,
                normal: None,
            });
            upper = handler;
            start += 1;
        }
        if layers.len() < 2 || self.op(start) == Some(Op::LEGACY_SETUP_FINALLY) {
            return None;
        }
        let handler = upper;
        let body_end = self.legacy_pop_blocks(start, handler).first().copied()?;
        let mut normal = body_end;
        layers.reverse();
        for layer in &layers {
            normal = self.match_ops(normal, handler, &[(Op::LEGACY_POP_BLOCK, None)])?;
            if self.version == (3, 8) {
                if self.op(normal) != Some(Op::LEGACY_CALL_FINALLY)
                    || self.target(normal) != Some(layer.handler)
                {
                    return None;
                }
                normal = self.skip_transparent(normal + 1, handler);
            } else {
                let copy =
                    self.match_finally_copy(normal, handler, layer.exceptional.clone(), true)?;
                if copy.overrides_return {
                    return None;
                }
                normal = copy.after;
            }
        }
        self.terminal_finally_plan(start..body_end, layers, normal, handler, next)
    }

    fn legacy_except_wraps_terminal_dispatch(
        &self,
        start: usize,
        handler: usize,
        pops: &[usize],
    ) -> bool {
        if self.op(start) == Some(Op::LEGACY_SETUP_FINALLY)
            && self.target(start).is_some_and(|child| {
                start < child
                    && child < handler
                    && self.legacy_terminal_dispatch_end(start, child, handler) == Some(handler)
            })
        {
            // A child whose successful path inlines the enclosing return
            // can still dispatch exceptions after that POP_BLOCK.
            return true;
        }
        let [.., normal, caught] = *pops else {
            return false;
        };
        if self.version != (3, 10)
            || normal.checked_sub(1).and_then(|i| self.op(i)) != Some(Op::LEGACY_POP_BLOCK)
            || caught.checked_sub(1).and_then(|i| self.op(i)) != Some(Op::POP_EXCEPT)
        {
            return false;
        }
        let normal_return = self.skip_transparent(normal + 1, handler);
        let caught_return = self.skip_transparent(caught + 1, handler);
        let Some(after) = self.matching_none_return(caught_return, handler, normal_return, caught)
        else {
            return false;
        };
        // Both arms of the inner try unwind the outer block before returning.
        // The outer protected range includes the whole inner dispatch.
        self.op(after) == Some(Op::RERAISE)
            && self.skip_transparent(after + 1, handler) == handler
            && (start..normal).any(|i| {
                self.op(i) == Some(Op::LEGACY_SETUP_FINALLY)
                    && self.target(i).is_some_and(|child| {
                        normal < child
                            && child < caught
                            && self.looks_like_except(child, after, true)
                    })
            })
    }

    fn decompile_legacy_except(
        &mut self,
        protected: Range<usize>,
        success: Range<usize>,
        end: usize,
        stack: &SymbolicStack,
    ) -> DecodeResult<(Vec<Stmt>, usize)> {
        let normal = success.start;
        let handler = success.end;
        let normal_jump = (normal < handler && self.op(normal) == Some(Op::JUMP_FORWARD))
            .then(|| self.target(normal))
            .flatten();
        let clauses_end = normal_jump
            .filter(|&target| handler < target && target <= end)
            .unwrap_or(end);
        let normal_tail = normal_jump
            .filter(|&resume| resume < end)
            .map(|resume| {
                self.normal_try_completion(resume, end, end)
                    .map(|(_, finish)| resume..finish)
            })
            .transpose()?
            .or_else(|| {
                (self.version == (3, 10))
                    .then(|| self.inlined_handler_return(normal, handler))
                    .flatten()
            });
        let mut handlers = self.read_handlers(
            handler,
            clauses_end,
            true,
            stack,
            normal_tail.as_ref(),
            None,
        )?;
        let resume = normal_jump.or(handlers.resume).unwrap_or(handlers.end);
        let loop_target = self
            .loops
            .last()
            .filter(|region| end == region.body_end)
            .and_then(|region| {
                let jump = if let Some(else_start) = normal_jump {
                    if handlers.resume.is_some() || !(handlers.end..end).contains(&else_start) {
                        return None;
                    }
                    end
                } else if resume == end && self.skip_transparent(normal + 1, handler) == handler {
                    normal
                } else {
                    return None;
                };
                (self.op(jump) == Some(Op::JUMP_BACKWARD)
                    && self.target(jump) == Some(region.header))
                .then_some(region.header)
            });
        let mut loop_else = None;
        if let Some(target) = loop_target {
            // Handlers can skip the success-only suite and go directly to the loop header.
            for &(clause, destination) in &handlers.loop_backedges {
                if destination == target {
                    if let Some(clause) = handlers.clauses.get_mut(clause) {
                        clause.body.pop();
                        loop_else = normal_jump.map(|_| end);
                    }
                }
            }
        }
        let (protected_end, mut else_range) = if normal_jump.is_some() {
            let else_end = handlers
                .resume
                .filter(|&exit| exit > resume)
                .or(loop_else)
                .or_else(|| {
                    (handlers.resume.is_none()
                        && self.legacy_module_finally_else(handler..resume, end))
                    .then_some(end)
                })
                .or_else(|| {
                    (self.version < (3, 10) && handlers.resume.is_none())
                        .then(|| self.active_finally_exit(resume, end))
                        .flatten()
                        .map(|exit| exit.after)
                })
                .or_else(|| {
                    let range = normal_tail.as_ref()?;
                    let shared = handlers.inlined_returns.iter().any(|(_, tail)| {
                        self.handler_return_suffix(range.clone(), tail.clone())
                            .is_ok_and(|start| start.is_some())
                    });
                    let terminal_else = matches!(self.version, (3, 8 | 9))
                        && handlers.resume.is_none()
                        && range.end > range.start
                        && self.is_implicit_none_return(range.end..end)
                        && self
                            .instrs
                            .get(range.end)
                            .is_some_and(|ins| !ins.is_jump_target && ins.starts_line.is_none());
                    (shared || terminal_else).then_some(range.end)
                })
                .unwrap_or(resume)
                .min(end);
            // A nested try can complete at the enclosing branch's join.
            // The intervening sibling suite does not belong to this try.
            (protected.end, resume.min(end)..else_end)
        } else if self.op(normal).is_some_and(is_return) {
            (normal + 1, resume..resume)
        } else if loop_target.is_some() {
            (protected.end, resume..resume)
        } else {
            (protected.end, success)
        };
        let mut body_stack = stack.clone();
        let mut body = self.decompile_range(protected.start..protected_end, &mut body_stack)?;
        if self.version == (3, 10)
            && normal == protected.end + 1
            && self.op(protected.end) == Some(Op::LEGACY_POP_BLOCK)
            && self.instruction(protected.end)?.starts_line.is_none()
            && self
                .instrs
                .get(normal)
                .is_some_and(|ins| ins.starts_line.is_some())
            && self.active_finally_exit(normal, handler).is_some()
        {
            // The child completed before the return started to unwind its
            // parent. This pending exit belongs to the child's else suite.
        } else if let Some((stmt, _)) = self.try_finally_exit(normal, handler, &mut body_stack)? {
            body.push(stmt);
            else_range = normal..normal;
        } else if self.code.name != "<module>"
            && self.op(protected.end) == Some(Op::LEGACY_POP_BLOCK)
            && self.is_implicit_none_return(else_range.clone())
            && self.instruction(protected.end)?.starts_line.is_some()
            && self.instruction(normal)?.starts_line.is_none()
        {
            self.read_explicit_return(else_range, &mut body_stack, &mut body)?;
            else_range = normal..normal;
        }
        let next = if normal_jump.is_some() {
            else_range.end
        } else {
            resume
        };
        self.trim_enclosing_legacy_return(handler, &mut else_range);
        let trailing =
            self.restore_handler_returns(&mut handlers, &mut else_range, &body, protected, stack)?;
        let trailing = trailing
            .or_else(|| self.take_nested_legacy_return(handler..handlers.end, &mut else_range));
        let empty_loop_else = loop_else == Some(else_range.end)
            && !else_range.is_empty()
            && self.skip_transparent(else_range.start, else_range.end) == else_range.end;
        let else_body = if empty_loop_else {
            vec![Stmt::PassStmt]
        } else {
            self.decompile_range(else_range, &mut stack.clone())?
        };
        let mut statements = vec![try_stmt(body, handlers.clauses, else_body, None)];
        if let Some(tail) = trailing {
            statements.extend(self.decompile_range(tail, &mut stack.clone())?);
        }
        Ok((statements, next.min(end)))
    }

    fn take_nested_legacy_return(
        &self,
        dispatch: Range<usize>,
        success: &mut Range<usize>,
    ) -> Option<Range<usize>> {
        if self.version != (3, 10) {
            return None;
        }
        // A nested handler can unwind the parent before reaching the same
        // continuation as the parent's successful path.
        let tail = self.inlined_handler_return(success.start, success.end)?;
        if self.skip_transparent(tail.end, success.end) != success.end
            || !self.has_return_copy(tail.clone(), dispatch)
        {
            return None;
        }
        success.end = success.start;
        Some(tail)
    }

    fn trim_enclosing_legacy_return(&self, handler: usize, success: &mut Range<usize>) {
        if self.version != (3, 10) || self.active_handlers.len() < 2 || Range::is_empty(success) {
            return;
        }
        let tail = self.skip_ops(
            success.start,
            success.end,
            &[Op::LEGACY_POP_BLOCK, Op::POP_EXCEPT],
        );
        // The parent POP_BLOCK can precede the success range when both
        // nested try suites end before the return expression is evaluated.
        let unwinds_parent = tail > success.start
            || success.start.checked_sub(2).is_some_and(|pop| {
                self.op(pop) == Some(Op::LEGACY_POP_BLOCK)
                    && self.op(pop + 1) == Some(Op::LEGACY_POP_BLOCK)
            });
        if !unwinds_parent {
            return;
        }
        let Some(returned) = self.inlined_handler_return(tail, success.end) else {
            return;
        };
        if self.active_handlers.iter().copied().any(|parent| {
            let copies = if parent < handler {
                0..parent
            } else {
                parent..self.instrs.len()
            };
            parent != handler && self.has_return_copy(returned.clone(), copies)
        }) {
            success.end = success.start;
        } else if self.op(success.start) == Some(Op::POP_EXCEPT)
            && self.constant_return_end(tail, success.end) == Some(returned.end)
            && self.skip_transparent(returned.end, success.end) == success.end
        {
            // This return belongs to the child. Skip the parent's exception
            // pop so the success suite reaches the constant load.
            success.start = tail;
        }
    }

    fn legacy_module_finally_else(&self, dispatch: Range<usize>, end: usize) -> bool {
        if self.version != (3, 10)
            || self.code.name != "<module>"
            || dispatch.end >= end
            || self.op(end) != Some(Op::LEGACY_POP_BLOCK)
        {
            return false;
        }
        let normal = self.skip_transparent(end + 1, self.instrs.len());
        dispatch.clone().any(|i| {
            if self.op(i) != Some(Op::POP_EXCEPT) {
                return false;
            }
            let pop = self.skip_cleanup_variable(i + 1, dispatch.end, None);
            if self.op(pop) != Some(Op::LEGACY_POP_BLOCK) {
                return false;
            }
            let completion = self.skip_transparent(pop + 1, dispatch.end);
            self.matching_none_return(completion, dispatch.end, normal, self.instrs.len())
                .is_some()
        })
    }

    fn legacy_constant_finalizer(&self, normal: usize, handler: usize, end: usize) -> bool {
        let Some(exit) = self.exceptional_finally_exit(handler, end, true) else {
            return false;
        };
        matches!(exit.kind, ExitKind::ConstantReturn)
            && self
                .normal_finally_exit(normal, handler, exit, true)
                .is_some_and(|(_, discards)| {
                    let line = |index| self.source_line_at(index);
                    discards || (line(normal).is_some() && line(normal) == line(exit.completion))
                })
    }

    fn legacy_pop_blocks(&self, start: usize, end: usize) -> Vec<usize> {
        let mut handlers = Vec::new();
        let mut pops = Vec::new();
        for index in start..end {
            // An abrupt exit may have removed the nested block's POP_BLOCK.
            while handlers.last().is_some_and(|&handler| handler <= index) {
                handlers.pop();
            }
            match self.op(index) {
                Some(Op::LEGACY_SETUP_FINALLY | Op::LEGACY_SETUP_WITH) => {
                    if let Some(handler) = self.target(index).filter(|&handler| handler > index) {
                        handlers.push(handler);
                    }
                }
                Some(Op::LEGACY_POP_BLOCK) if handlers.is_empty() => {
                    if !self
                        .finally_exits
                        .iter()
                        .any(|exits| exits.contains_key(&index))
                    {
                        pops.push(index);
                    }
                }
                Some(Op::LEGACY_POP_BLOCK) => {
                    handlers.pop();
                }
                _ => {}
            }
        }
        pops
    }

    pub(super) fn try_with(
        &mut self,
        index: usize,
        end: usize,
        stack: &mut SymbolicStack,
    ) -> Recognition<Stmt> {
        if stack.count() == 0 {
            return Ok(None);
        }
        let Some(header) = self.with_header(index, end) else {
            return Ok(None);
        };
        let Some((items, start, handler)) = self.with_items(index, end, header, stack)? else {
            return Ok(None);
        };
        let limit = handler.min(end);
        let normal = self.with_handler_resume(handler, end, header);
        let cleanup = self
            .find_with_cleanup(start, limit, normal, header, handler, items.len())
            .filter(|cleanup| !self.legacy_context_return_in_finally(start, *cleanup, limit));
        let body_end = cleanup.map_or(limit, |cleanup| cleanup.start);
        let mut body_stack = stack.clone();
        body_stack.pop()?;
        let old_count = body_stack.count();
        self.with_depth += 1;
        let body = self.decompile_range(start..body_end, &mut body_stack);
        self.with_depth -= 1;
        let mut body = body?;
        let mut next = if let Some(cleanup) = cleanup.filter(|cleanup| cleanup.after > limit) {
            cleanup.after
        } else if let Some(cleanup) = cleanup {
            let after = self.skip_transparent(cleanup.after, limit);
            let resumes = normal.is_some_and(|resume| {
                resume <= limit && self.skip_transparent(resume, limit) == after
            });
            let (unwound, return_limit) = if self.with_depth > 0 && !resumes {
                let mut unwind = after;
                while let Some(outer) = self
                    .with_cleanup(unwind, handler, header.is_async)
                    .or_else(|| self.with_cleanup(unwind, handler, !header.is_async))
                {
                    unwind = self.skip_transparent(outer.after, handler);
                }
                (unwind, handler)
            } else {
                (after, limit)
            };
            let completion = self.skip_iterator_return_cleanup(unwound, return_limit);
            let returning = (completion < return_limit
                && self.op(completion) == Some(Op::RETURN_VALUE)
                && body_stack.count() > old_count)
                .then_some(completion + 1)
                .or_else(|| {
                    let tail = self.constant_return_end(completion, return_limit)?;
                    normal.filter(|&resume| {
                        resume != completion
                            && !self.same_inline_return(completion, tail, resume, end)
                    })?;
                    Some(tail)
                });
            if let Some(tail) = returning {
                if self.code.name != "<module>" {
                    self.read_explicit_return(completion..tail, &mut body_stack, &mut body)?;
                }
                match normal {
                    Some(resume) if resume > index => resume,
                    Some(resume) if self.loop_jump(resume).is_some() => end,
                    _ => tail,
                }
            } else if self.op(after).is_some_and(is_jump) {
                let target = self.require_target(self.instruction(after)?)?;
                if let Some(stmt) = self.loop_jump(target) {
                    if matches!(stmt, Stmt::BreakStmt) {
                        body.push(stmt);
                    }
                    normal.filter(|&normal| normal > index).unwrap_or(end)
                } else {
                    target
                }
            } else {
                normal
                    .filter(|&resume| {
                        header.legacy_handler.is_some()
                            && resume > handler
                            && self.same_inline_return(after, handler, resume, end)
                    })
                    .unwrap_or(after)
            }
        } else {
            normal.filter(|&resume| resume > index).unwrap_or(limit)
        };
        if next == handler {
            next = normal
                .filter(|&resume| resume > index)
                .unwrap_or(self.skip_handler_end(self.handler_limit(handler)));
        }
        stack.pop()?;
        Ok(Some((
            Stmt::WithStmt {
                items,
                body,
                is_async: header.is_async,
            },
            next.min(end),
        )))
    }

    fn legacy_context_return_in_finally(
        &self,
        start: usize,
        cleanup: WithCleanup,
        limit: usize,
    ) -> bool {
        if self.version >= (3, 11) {
            return false;
        }
        let Some(exit) = self.pending_context_return(cleanup.start, limit) else {
            return false;
        };
        let dispatch = self.skip_transparent(exit.after, limit);
        // The cleanup belongs to the return inside the nested try. Its
        // finalizer follows that return, still inside the context manager.
        dispatch < limit
            && (start..cleanup.start).any(|i| {
                self.op(i) == Some(Op::LEGACY_SETUP_FINALLY) && self.target(i) == Some(dispatch)
            })
            && self.legacy_finally_range(dispatch, limit).is_some()
    }

    fn with_header(&self, index: usize, end: usize) -> Option<WithHeader> {
        let op = self.op(index)?;
        let (mut binding, mut legacy_handler, is_async) = match op {
            Op::LEGACY_SETUP_WITH => (index + 1, Some(self.target(index)?), false),
            Op::BEFORE_WITH | Op::BEFORE_ASYNC_WITH => {
                (index + 1, None, op == Op::BEFORE_ASYNC_WITH)
            }
            Op::COPY
                if self.is_copy_top(index)
                    && index + 5 < end
                    && self.op(index + 1) == Some(Op::LOAD_SPECIAL)
                    && self.op(index + 2) == Some(Op::SWAP)
                    && self.arg(index + 2) == Some(2)
                    && self.op(index + 3) == Some(Op::SWAP)
                    && self.arg(index + 3) == Some(3)
                    && self.op(index + 4) == Some(Op::LOAD_SPECIAL)
                    && self.op(index + 5) == Some(Op::CALL)
                    && self.arg(index + 5) == Some(0) =>
            {
                let exit = operand_text(self.instrs.get(index + 1)?);
                let enter = operand_text(self.instrs.get(index + 4)?);
                match (exit.as_str(), enter.as_str()) {
                    ("__exit__", "__enter__") => (index + 6, None, false),
                    ("__aexit__", "__aenter__") => (index + 6, None, true),
                    _ => return None,
                }
            }
            _ => return None,
        };
        if is_async {
            binding = self.skip_transparent(binding, end);
            if self.op(binding) != Some(Op::GET_AWAITABLE) {
                return None;
            }
            binding = self.send_completion(binding + 1, end)?;
            let setup = self.skip_ops(binding, end, &[Op::EXTENDED_ARG]);
            if self.op(setup) == Some(Op::LEGACY_SETUP_WITH) {
                legacy_handler = Some(self.target(setup)?);
                binding = setup + 1;
            }
        }
        (binding < end).then_some(WithHeader {
            binding,
            legacy_handler,
            is_async,
        })
    }

    fn with_items(
        &mut self,
        index: usize,
        end: usize,
        mut header: WithHeader,
        stack: &SymbolicStack,
    ) -> DecodeResult<Option<(Vec<WithItem>, usize, usize)>> {
        let mut items = Vec::new();
        let mut context = stack.peek(0)?.clone();
        let first_handler = self
            .with_handler(header)
            .ok_or_else(|| fail("missing context-manager handler"))?;
        let line = self
            .instrs
            .get(..=index)
            .and_then(|items| items.iter().rev().find_map(|ins| ins.starts_line));
        loop {
            let binding = self.skip_transparent(header.binding, end);
            let (optional_vars, start) = if self.op(binding) == Some(Op::POP_TOP) {
                (None, binding + 1)
            } else if let Some((target, next)) = self.parse_target(binding, end, 0)? {
                (Some(target), next)
            } else {
                return Err(fail("invalid context-manager binding"));
            };
            items.push(WithItem {
                context_expr: context,
                optional_vars,
            });
            if items.len() >= 32 || line.is_none() {
                return Ok(Some((items, start, first_handler)));
            }
            let candidate = (start..first_handler.min(end).min(start.saturating_add(64)))
                .take_while(|&i| {
                    self.instrs
                        .get(i)
                        .is_some_and(|ins| ins.starts_line.is_none() || ins.starts_line == line)
                        && self.op(i) != Some(Op::POP_TOP)
                })
                .find_map(|i| {
                    self.with_header(i, end)
                        .filter(|other| other.is_async == header.is_async)
                        .map(|other| (i, other))
                });
            let Some((next, other)) = candidate else {
                return Ok(Some((items, start, first_handler)));
            };
            let Ok(Some(value)) = self.evaluate_expression(start..next) else {
                return Ok(Some((items, start, first_handler)));
            };
            context = value;
            header = other;
        }
    }

    fn with_handler(&self, header: WithHeader) -> Option<usize> {
        if header.legacy_handler.is_some() {
            return header.legacy_handler;
        }
        let offset = self.instrs.get(header.binding)?.offset;
        self.code
            .exception_table
            .iter()
            .filter(|entry| entry.encloses(offset))
            .filter_map(|entry| self.index_of(entry.target))
            .filter(|&handler| {
                handler > header.binding
                    && self.op(handler) == Some(Op::PUSH_EXC_INFO)
                    && self.op(handler + 1) == Some(Op::WITH_EXCEPT_START)
            })
            .max()
    }

    fn with_handler_resume(&self, handler: usize, end: usize, header: WithHeader) -> Option<usize> {
        let end = if end <= handler {
            self.instrs.len()
        } else {
            end
        };
        if self.version == (3, 8) && header.legacy_handler.is_some() {
            return self.legacy_with_exit(handler, end, header.is_async);
        }
        for index in handler..end {
            if self.op(index) != Some(Op::POP_EXCEPT) {
                continue;
            }
            let next = self.skip_ops(index + 1, end, EXIT_PADDING);
            if matches!(self.op(next), Some(Op::RERAISE | Op::COPY)) {
                continue;
            }
            if self.op(next).is_some_and(is_jump) {
                return self.target(next);
            }
            if header.legacy_handler.is_some() && self.op(next) == Some(Op::LEGACY_END_FINALLY) {
                return Some(next + 1);
            }
            return Some(next);
        }
        None
    }

    fn find_with_cleanup(
        &self,
        start: usize,
        limit: usize,
        resume: Option<usize>,
        header: WithHeader,
        handler: usize,
        count: usize,
    ) -> Option<WithCleanup> {
        let mut cleanups = Vec::new();
        let mut index = start;
        let scan_end = if self.version == (3, 8) {
            resume.unwrap_or(limit).max(limit)
        } else {
            limit
        };
        while index < limit {
            if let Some(cleanup) = self.with_cleanup(index, scan_end, header.is_async) {
                cleanups.push(cleanup);
                index = cleanup.after;
            } else {
                index += 1;
            }
        }
        let handler_offset = self.instrs.get(handler)?.offset;
        let boundaries: BTreeSet<_> = self
            .code
            .exception_table
            .iter()
            .filter(|entry| entry.target == handler_offset)
            .filter_map(|entry| self.index_of(entry.end))
            .map(|index| self.skip_transparent(index, limit))
            .collect();
        let successor = |cleanup: WithCleanup| {
            let after = self.skip_transparent(cleanup.after, limit);
            if after < limit && self.op(after).is_some_and(is_jump) {
                self.target(after)
                    .map_or(after, |target| self.skip_transparent(target, limit))
            } else {
                after
            }
        };
        // A cleanup reached by suppression is not part of an earlier return chain.
        // Join exits only along the successful path out of the preceding manager.
        cleanups
            .iter()
            .enumerate()
            .filter_map(|(position, &first)| {
                let last = (1..count).try_fold(first, |previous, _| {
                    let next = successor(previous);
                    if next < previous.after {
                        return None;
                    }
                    let index = cleanups
                        .binary_search_by_key(&next, |cleanup| cleanup.start)
                        .ok()?;
                    cleanups.get(index).copied()
                })?;
                let own_exit = boundaries.contains(&self.skip_transparent(last.start, limit));
                let next = successor(last);
                let at_loop_latch = resume.is_some_and(|resume| {
                    matches!(self.loop_jump(resume), Some(Stmt::ContinueStmt))
                });
                let resumes = resume.is_some_and(|resume| {
                    resume == next
                        || (resume < limit && self.skip_transparent(resume, limit) == next)
                }) || (at_loop_latch
                    && self.op(next).is_some_and(Op::is_relative_backward_jump)
                    && self.target(next) == resume);
                // An inner with can return through subsequent outer-manager cleanups.
                // If suppression has a separate path, anchor at the start of that chain.
                let starts_chain = self.with_depth == 0
                    || position
                        .checked_sub(1)
                        .and_then(|i| cleanups.get(i))
                        .is_none_or(|previous| successor(*previous) != first.start);
                Some((
                    (
                        resumes,
                        own_exit && !at_loop_latch,
                        starts_chain,
                        first.start,
                    ),
                    WithCleanup {
                        start: first.start,
                        after: last.after,
                    },
                ))
            })
            .max_by_key(|(priority, _)| *priority)
            .map(|(_, cleanup)| cleanup)
    }

    fn with_cleanup(&self, start: usize, limit: usize, is_async: bool) -> Option<WithCleanup> {
        if self.version == (3, 8) {
            if self.op(start) != Some(Op::LEGACY_POP_BLOCK) {
                return None;
            }
            let cursor = start + 1 + usize::from(self.op(start + 1) == Some(Op::LEGACY_ROT_TWO));
            if self.instrs.get(cursor)?.op_name != "BEGIN_FINALLY" {
                return None;
            }
            return Some(WithCleanup {
                start,
                after: self.legacy_with_exit(cursor + 1, limit, is_async)?,
            });
        }
        let mut cursor = start;
        if self.op(cursor) == Some(Op::LEGACY_POP_BLOCK) {
            cursor = self.skip_transparent(cursor + 1, limit);
        }
        if self.op(cursor) == Some(Op::LEGACY_ROT_TWO) {
            cursor += 1;
        }
        if self.op(cursor) == Some(Op::SWAP) {
            let arg = self.arg(cursor)?;
            if arg == 3 && self.op(cursor + 1) == Some(Op::SWAP) && self.arg(cursor + 1) == Some(2)
            {
                cursor += 2;
            } else if arg == 2 {
                cursor += 1;
            } else {
                return None;
            }
        }
        cursor = self.skip_ops(cursor, limit, &[Op::PUSH_NULL]);
        if cursor >= limit || !self.is_none_load(cursor) {
            return None;
        }
        if (self.is_none_load(cursor + 1) && self.is_none_load(cursor + 2))
            || (self.op(cursor + 1) == Some(Op::LEGACY_DUP_TOP)
                && self.op(cursor + 2) == Some(Op::LEGACY_DUP_TOP))
        {
            cursor += 3;
        } else {
            return None;
        }
        let call = self.skip_ops(
            cursor,
            limit,
            &[Op::PUSH_NULL, Op::NOP, Op::NOT_TAKEN, Op::EXTENDED_ARG],
        );
        if call >= limit
            || self.op(call) != Some(Op::CALL)
            || !matches!(self.arg(call), Some(2 | 3))
        {
            return None;
        }
        let mut pop = self.skip_transparent(call + 1, limit);
        if is_async {
            if self.op(pop) != Some(Op::GET_AWAITABLE) {
                return None;
            }
            pop = self.send_completion(pop + 1, limit)?;
        }
        if pop >= limit || self.op(pop) != Some(Op::POP_TOP) {
            return None;
        }
        Some(WithCleanup {
            start,
            after: pop + 1,
        })
    }

    fn legacy_with_exit(&self, handler: usize, limit: usize, is_async: bool) -> Option<usize> {
        if handler >= limit || self.instrs.get(handler)?.op_name != "WITH_CLEANUP_START" {
            return None;
        }
        let mut finish = handler + 1;
        if is_async {
            if self.op(finish) != Some(Op::GET_AWAITABLE) {
                return None;
            }
            finish = self.send_completion(finish + 1, limit)?;
        }
        if finish + 1 >= limit || self.instrs.get(finish)?.op_name != "WITH_CLEANUP_FINISH" {
            return None;
        }
        matches!(
            self.instrs.get(finish + 1)?.op_name.as_str(),
            "END_FINALLY" | "POP_FINALLY"
        )
        .then_some(finish + 2)
    }

    fn is_none_load(&self, index: usize) -> bool {
        self.instrs.get(index).is_some_and(|ins| {
            ins.op_code == Op::LOAD_CONST
                && ins.arg_val.is_none()
                && ins.arg_repr.as_deref().is_none_or(|repr| repr == "None")
        })
    }

    pub(super) fn constant_return_end(&self, start: usize, end: usize) -> Option<usize> {
        if start >= end {
            return None;
        }
        if self.op(start) == Some(Op::RETURN_CONST) {
            return Some(start + 1);
        }
        if self.op(start) != Some(Op::LOAD_CONST) {
            return None;
        }
        let completion = self.skip_transparent(start + 1, end);
        (completion < end && self.op(completion) == Some(Op::RETURN_VALUE))
            .then_some(completion + 1)
    }

    fn read_explicit_return(
        &mut self,
        range: Range<usize>,
        stack: &mut SymbolicStack,
        body: &mut Vec<Stmt>,
    ) -> DecodeResult<()> {
        let last = range.end - 1;
        for index in range.start..last {
            self.execute_instruction(index, stack, body)?;
        }
        let value = if self.op(last) == Some(Op::RETURN_CONST) {
            constant(self.instruction(last)?.arg_val.clone())
        } else {
            stack.pop()?
        };
        body.push(return_stmt(value, self.op(last) == Some(Op::RETURN_CONST)));
        Ok(())
    }

    fn skip_iterator_return_cleanup(&self, index: usize, end: usize) -> usize {
        let mut transfer = index;
        // A pending value moves past each live iterator on the way out.
        for _ in self.loops.iter().filter(|region| region.iterator) {
            let mut pops = match (self.op(transfer), self.arg(transfer)) {
                (Some(Op::LEGACY_ROT_TWO), _) | (Some(Op::SWAP), Some(2)) => 1,
                (Some(Op::SWAP), Some(3)) if self.version >= (3, 15) => 2,
                _ => break,
            };
            if self.version >= (3, 15) && self.op(transfer + 1 + pops) == Some(Op::POP_TOP) {
                pops += 1;
            }
            let after = transfer + 1 + pops;
            if after >= end || (transfer + 1..after).any(|i| self.op(i) != Some(Op::POP_TOP)) {
                break;
            }
            transfer = after;
        }
        let returns = self.op(transfer) == Some(Op::RETURN_VALUE)
            || (matches!(self.op(transfer), Some(Op::SWAP | Op::LEGACY_ROT_FOUR))
                && transfer + 2 < end
                && self.op(transfer + 1) == Some(Op::POP_EXCEPT)
                && self.op(self.skip_cleanup_variable(transfer + 2, end, None))
                    == Some(Op::RETURN_VALUE));
        if transfer > index && returns {
            return transfer;
        }
        index
    }

    pub(super) fn skip_iterator_break_cleanup(&self, index: usize, end: usize) -> Option<usize> {
        let region = self.loops.last().filter(|region| region.iterator)?;
        if self.op(index) != Some(Op::POP_TOP) {
            return None;
        }
        let mut next = self.skip_transparent(index + 1, end);
        if self.version >= (3, 15) && self.op(next) == Some(Op::POP_TOP) {
            next = self.skip_transparent(next + 1, end);
        }
        (next < end && self.op(next).is_some_and(is_jump) && self.target(next)? == region.exit?)
            .then_some(next)
    }

    fn same_inline_return(&self, start: usize, limit: usize, other: usize, end: usize) -> bool {
        let Some(prefix) = self.instrs.get(start..limit) else {
            return false;
        };
        let Some(suffix) = self.instrs.get(other..end) else {
            return false;
        };
        prefix.last().is_some_and(|ins| is_return(ins.op_code))
            && prefix.len() <= suffix.len()
            && prefix.iter().zip(suffix).all(|(left, right)| {
                left.op_code == right.op_code
                    && left.op_arg == right.op_arg
                    && left.arg_repr == right.arg_repr
            })
    }
}

fn is_return(op: i32) -> bool {
    matches!(op, Op::RETURN_VALUE | Op::RETURN_CONST)
}

fn is_abrupt_exit(op: i32) -> bool {
    is_return(op) || is_jump(op)
}

fn try_stmt(
    body: Vec<Stmt>,
    handlers: Vec<ExceptClause>,
    else_body: Vec<Stmt>,
    finally_body: Option<Vec<Stmt>>,
) -> Stmt {
    Stmt::TryStmt {
        body,
        handlers,
        else_body,
        finally_body,
    }
}

fn attach_finally(mut body: Vec<Stmt>, finally: Vec<Stmt>) -> Stmt {
    if let [Stmt::TryStmt { finally_body, .. }] = body.as_mut_slice() {
        if finally_body.is_none() {
            *finally_body = Some(finally);
            if let Some(statement) = body.pop() {
                return statement;
            }
            return Stmt::PassStmt;
        }
    }
    try_stmt(body, vec![], vec![], Some(finally))
}
