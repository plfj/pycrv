//! The pattern compiler's value stack and match statement reconstruction.

use std::collections::BTreeSet;

use super::instruction_execution::compare_operator;
use super::structural_decompiler::{
    MAX_DEPTH, Recognition, StructuralDecompiler, constant, is_store, name, operand_name,
};
use super::symbolic_stack::SymbolicStack;
use crate::ast::ast_budget::AstBudget;
use crate::ast::ast_nodes::{ExprNode as Expr, MatchCase, PatternNode as Node, StmtNode as Stmt};
use crate::model::op_codes::OpCodes as Op;
use crate::model::python_code_object::PythonValue as Value;

pub(super) const MAX_PATTERN_ITEMS: usize = 65_536;

#[derive(Clone, Copy, PartialEq, Eq)]
struct SlotId(usize);

#[derive(Default, Clone, Copy)]
struct Slot<'code> {
    name: Option<&'code str>,
    capture: bool,
}

enum Pattern {
    Value(Expr),
    Wildcard,
    Capture(SlotId, Option<Box<Self>>),
    Star(SlotId),
    Sequence(Vec<Self>),
    Mapping(Vec<(Expr, Self)>, Option<Box<Self>>),
    Class(Expr, Vec<Self>),
    Keyword(String, Box<Self>),
    Or(Vec<(Self, Vec<SlotId>)>),
}

struct PatternCase {
    pattern: Node,
    after: usize,
    fail: usize,
    body_limit: usize,
    next: usize,
    keeps_subject: bool,
    copies_subject: bool,
}

#[derive(Clone)]
struct PatternState {
    index: usize,
    stack: Vec<SlotId>,
    failures: Vec<usize>,
}

struct PatternReader<'a, 'code> {
    decoder: &'a StructuralDecompiler<'code>,
    end: usize,
    slots: Vec<Slot<'code>>,
    budget: AstBudget,
}

impl StructuralDecompiler<'_> {
    pub(super) fn try_match(
        &mut self,
        index: usize,
        end: usize,
        stack: &mut SymbolicStack,
    ) -> Recognition<Stmt> {
        if self.version < (3, 10) || stack.count() == 0 || !self.match_header(index, end) {
            return Ok(None);
        }
        let mut subject_stack = stack.clone();
        let subject = Box::new(subject_stack.pop()?);
        let mut cases = Vec::new();
        let mut budget = AstBudget::new();
        let mut cursor = index;
        let mut exit = end;
        let mut can_capture = false;
        while cursor < exit && cases.len() < 256 {
            if self.op(cursor) == Some(Op::NOP) && !cases.is_empty() {
                let case = MatchCase {
                    pattern: Node::MatchWildcardPattern,
                    guard: None,
                    body: self.decompile_range(cursor + 1..exit, &mut subject_stack.clone())?,
                };
                budget.match_case(&case, 0)?;
                cases.push(case);
                cursor = exit;
                break;
            }
            if !can_capture && self.op(cursor).is_some_and(is_store) {
                break;
            }
            let Some(case) = self.read_pattern_case(cursor, exit) else {
                break;
            };
            if case.after <= cursor || case.next <= cursor || case.body_limit < case.after {
                break;
            }
            let mut start = case.after;
            let mut next = case.next;
            let guard = if let Some((test, body, fail)) =
                self.try_match_guard(start, case.body_limit, case.fail..=next, case.keeps_subject)
            {
                start = body;
                next = next.min(fail);
                Some(test)
            } else {
                None
            };
            let body_end = self
                .instrs
                .get(start..case.body_limit)
                .and_then(|instructions| {
                    instructions.iter().rposition(|ins| {
                        !matches!(ins.op_code, Op::NOP | Op::NOT_TAKEN | Op::EXTENDED_ARG)
                    })
                })
                .map_or(start, |last| start + last + 1);
            let mut body_end = body_end;
            if body_end > start && self.op(body_end - 1) == Some(Op::JUMP_FORWARD) {
                let target = self.require_target(self.instruction(body_end - 1)?)?;
                if target >= next.min(exit) && self.loop_jump(target).is_none() {
                    exit = exit.min(target);
                    body_end -= 1;
                }
            }
            let body = self.decompile_range(start..body_end, &mut subject_stack.clone())?;
            can_capture = case.copies_subject;
            let case = MatchCase {
                pattern: case.pattern,
                guard,
                body,
            };
            budget.match_case(&case, 0)?;
            cases.push(case);
            cursor = next.min(exit);
        }
        if cases.is_empty() {
            return Ok(None);
        }
        stack.pop()?;
        Ok(Some((Stmt::MatchStmt { subject, cases }, cursor)))
    }

    fn match_header(&self, index: usize, end: usize) -> bool {
        let reader = PatternReader::new(self, end);
        let next = reader.next(index + usize::from(reader.is_copy(index)));
        match self.op(next) {
            Some(Op::MATCH_SEQUENCE | Op::MATCH_MAPPING) => true,
            Some(
                Op::LOAD_NAME
                | Op::LOAD_GLOBAL
                | Op::LOAD_FAST
                | Op::LOAD_DEREF
                | Op::LEGACY_LOAD_CLASSDEREF,
            ) => {
                let mut at = reader.next(next + 1);
                while at < end && self.op(at) == Some(Op::LOAD_ATTR) {
                    at = reader.next(at + 1);
                }
                (self.op(at) == Some(Op::LOAD_CONST)
                    && self.op(reader.next(at + 1)) == Some(Op::MATCH_CLASS))
                    || (next > index && self.op(at) == Some(Op::COMPARE_OP))
            }
            Some(Op::LOAD_CONST | Op::POP_JUMP_IF_NOT_NONE) => next > index,
            _ => next > index && reader.is_copy(next),
        }
    }

    fn read_pattern_case(&self, start: usize, end: usize) -> Option<PatternCase> {
        let mut reader = PatternReader::new(self, end);
        if reader.is_copy(start) {
            if let Some(case) = reader.read_case(start, true) {
                return Some(case);
            }
        }
        reader.slots.clear();
        reader.budget = AstBudget::new();
        reader.read_case(start, false)
    }
}

impl<'a, 'code> PatternReader<'a, 'code> {
    fn new(decoder: &'a StructuralDecompiler<'code>, end: usize) -> Self {
        Self {
            decoder,
            end,
            slots: Vec::new(),
            budget: AstBudget::new(),
        }
    }

    fn read_case(&mut self, start: usize, copy: bool) -> Option<PatternCase> {
        let subject = self.slot();
        let mut state = PatternState {
            index: start,
            stack: vec![subject],
            failures: Vec::new(),
        };
        let input = if copy {
            self.advance(&mut state);
            self.copy(&mut state, 1)?
        } else {
            subject
        };
        let mut pattern = self.parse(&mut state, input, 0)?;
        self.cleanup(&mut state)?;
        if state.stack.as_slice() == [subject]
            && self.decoder.op(state.index).is_some_and(is_store)
            && max_failure(&state.failures).is_some_and(|fail| fail > state.index)
        {
            self.bind(subject, state.index)?;
            state.stack.pop()?;
            self.advance(&mut state);
            pattern = Pattern::Capture(subject, Some(Box::new(pattern)));
        }
        if state.failures.is_empty() && copy {
            return None;
        }
        let after = state.index;
        let fail = state
            .failures
            .iter()
            .copied()
            .filter(|&fail| fail >= after)
            .max()
            .unwrap_or(self.end);
        let body_limit = state
            .failures
            .iter()
            .copied()
            .filter(|&fail| fail >= after)
            .min()
            .unwrap_or(self.end);
        let next = self.skip_failure_cleanup(fail);
        let pattern = self.resolve(pattern, 0)?;
        Some(PatternCase {
            pattern,
            after,
            fail,
            body_limit,
            next,
            keeps_subject: state.stack.contains(&subject),
            copies_subject: copy,
        })
    }

    fn parse(&mut self, state: &mut PatternState, slot: SlotId, depth: usize) -> Option<Pattern> {
        if depth >= MAX_DEPTH || state.index >= self.end {
            return None;
        }
        if state.stack.last() != Some(&slot) && self.rotation(state.index).is_some() {
            let mut trial = state.clone();
            while self.rotation(trial.index).is_some() {
                self.move_top(&mut trial)?;
            }
            if trial.stack.last() == Some(&slot) {
                *state = trial;
            }
        }
        while self.decoder.op(state.index) == Some(Op::SWAP) {
            let mut depth = self.count(state.index)?;
            self.move_top(state)?;
            while depth > 2
                && self.decoder.op(state.index) == Some(Op::SWAP)
                && self.count(state.index) == Some(depth - 1)
            {
                self.move_top(state)?;
                depth -= 1;
            }
            if state.stack.last() != Some(&slot) {
                break;
            }
        }
        if state.stack.last() != Some(&slot) {
            return self.capture(slot, None);
        }
        if self.is_copy(state.index) {
            return self.parse_copy(state, slot, depth + 1);
        }
        match self.decoder.op(state.index)? {
            Op::POP_TOP => {
                state.stack.pop()?;
                self.advance(state);
                Some(Pattern::Wildcard)
            }
            op if is_store(op) => {
                self.bind(slot, state.index)?;
                state.stack.pop()?;
                self.advance(state);
                self.capture(slot, None)
            }
            Op::MATCH_SEQUENCE => self.sequence(state, depth + 1),
            Op::MATCH_MAPPING => self.mapping(state, slot, depth + 1),
            Op::POP_JUMP_IF_NOT_NONE => {
                state.stack.pop()?;
                self.branch(state)?;
                Some(Pattern::Value(constant(None)))
            }
            Op::LOAD_CONST
            | Op::LOAD_GLOBAL
            | Op::LOAD_NAME
            | Op::LOAD_FAST
            | Op::LOAD_DEREF
            | Op::LEGACY_LOAD_CLASSDEREF => self.literal_or_class(state, slot, depth + 1),
            _ => self.capture(slot, None),
        }
    }

    fn parse_copy(
        &mut self,
        state: &mut PatternState,
        slot: SlotId,
        depth: usize,
    ) -> Option<Pattern> {
        let base = state.stack.clone();
        let failure_start = state.failures.len();
        self.advance(state);
        let duplicate = self.copy(state, 1)?;
        let pattern = self.parse(state, duplicate, depth)?;
        while self.decoder.op(state.index) == Some(Op::SWAP) {
            self.move_top(state)?;
        }
        if let Some(failure) = max_failure(state.failures.get(failure_start..)?) {
            if let Some(alternatives) = self.alternative_tails(state, &base, failure, depth) {
                let captures = Self::capture_tail(state, base.len())?;
                let mut patterns = Vec::with_capacity(alternatives.len() + 1);
                patterns.push((pattern, captures));
                patterns.extend(alternatives);
                let shared_end = (self.decoder.op(state.index) == Some(Op::JUMP_FORWARD))
                    .then(|| self.decoder.target(state.index))
                    .flatten();
                if let Some(shared_end) = shared_end {
                    state.index = self.next(shared_end);
                    if !matches!(self.decoder.op(state.index), Some(Op::POP_TOP))
                        && state.stack.last() == Some(&slot)
                    {
                        return self.capture(slot, Some(Pattern::Or(patterns)));
                    }
                }
                return Some(Pattern::Or(patterns));
            }
        }
        self.capture(slot, Some(pattern))
    }

    fn alternative_tails(
        &mut self,
        state: &mut PatternState,
        base: &[SlotId],
        mut failure: usize,
        depth: usize,
    ) -> Option<Vec<(Pattern, Vec<SlotId>)>> {
        let tail = state.index;
        let join = (self.decoder.op(tail) == Some(Op::JUMP_FORWARD))
            .then(|| self.decoder.target(tail))
            .flatten();
        let mut alternatives = Vec::new();
        let mut failures = Vec::new();
        let first_failure = failure;
        let mut seen = BTreeSet::new();
        while failure > tail && failure < self.end && seen.insert(failure) && seen.len() <= 256 {
            let index = self.skip_pops(failure);
            if let Some(join) = join {
                if self.decoder.op(index) == Some(Op::JUMP_FORWARD) {
                    let outside = self.decoder.target(index)?;
                    if outside <= join || outside > self.end {
                        return None;
                    }
                    failures.push(outside);
                    break;
                }
                if index >= join {
                    break;
                }
            }
            if !self.is_copy(index) {
                break;
            }
            let mut trial = PatternState {
                index: self.next(index + 1),
                stack: base.to_vec(),
                failures: Vec::new(),
            };
            let slot = self.copy(&mut trial, 1)?;
            let pattern = self.parse(&mut trial, slot, depth)?;
            while self.decoder.op(trial.index) == Some(Op::SWAP) {
                self.move_top(&mut trial)?;
            }
            let next = max_failure(&trial.failures)?;
            if next <= trial.index || next <= failure || next > self.end {
                return None;
            }
            if let Some(join) = join {
                if self.decoder.op(trial.index) != Some(Op::JUMP_FORWARD)
                    || self.decoder.target(trial.index) != Some(join)
                {
                    return None;
                }
            } else if !self.same_tail(tail, first_failure, trial.index, next) {
                break;
            }
            let captures = Self::capture_tail(&trial, base.len())?;
            if captures.len() != state.stack.len().checked_sub(base.len())? {
                return None;
            }
            alternatives.push((pattern, captures));
            failures.push(next);
            failure = next;
        }
        if alternatives.is_empty() {
            return None;
        }
        state.failures.extend(failures);
        Some(alternatives)
    }

    fn capture_tail(state: &PatternState, base: usize) -> Option<Vec<SlotId>> {
        Some(state.stack.get(base..)?.to_vec())
    }

    fn same_tail(&self, a: usize, a_end: usize, b: usize, b_end: usize) -> bool {
        let instructions = &self.decoder.instrs;
        let (Some(a), Some(b)) = (instructions.get(a..a_end), instructions.get(b..b_end)) else {
            return false;
        };
        a.len() == b.len()
            && a.iter().zip(b).all(|(a, b)| {
                a.op_code == b.op_code
                    && (a.op_arg == b.op_arg || a.target_offset.is_some())
                    && (a.target_offset.is_some() || a.arg_repr == b.arg_repr)
            })
    }

    fn sequence(&mut self, state: &mut PatternState, depth: usize) -> Option<Pattern> {
        self.advance(state);
        self.branch(state)?;
        let shape = if self.decoder.op(state.index) == Some(Op::GET_LEN) {
            Some(self.length_check(state)?)
        } else {
            None
        };
        let items = match self.decoder.op(state.index)? {
            Op::POP_TOP => {
                self.advance(state);
                state.stack.pop()?;
                let (size, star) = shape.unwrap_or((1, true));
                self.charge_patterns(size)?;
                let mut items = (0..size).map(|_| Pattern::Wildcard).collect::<Vec<_>>();
                if star {
                    *items.last_mut()? = Pattern::Star(self.slot());
                }
                items
            }
            Op::UNPACK_SEQUENCE => {
                let count = self.count(state.index)?;
                self.unpack_patterns(state, count, None, depth)?
            }
            Op::UNPACK_EX => {
                let arg = self.count(state.index)?;
                let leading = arg & 0xff;
                self.unpack_patterns(state, leading + 1 + (arg >> 8), Some(leading), depth)?
            }
            _ if self.is_copy(state.index) => {
                let (size, star) = shape?;
                self.indexed_patterns(state, size, star, depth)?
            }
            _ => return None,
        };
        Some(Pattern::Sequence(items))
    }

    fn length_check(&self, state: &mut PatternState) -> Option<(usize, bool)> {
        self.advance(state);
        let length = self.small_constant(state.index)?;
        self.advance(state);
        let ins = self.decoder.instrs.get(state.index)?;
        if ins.op_code != Op::COMPARE_OP {
            return None;
        }
        let star = match compare_operator(ins).as_str() {
            "==" => false,
            ">=" => true,
            _ => return None,
        };
        self.advance(state);
        self.branch(state)?;
        Some((length.checked_add(usize::from(star))?, star))
    }

    fn indexed_patterns(
        &mut self,
        state: &mut PatternState,
        size: usize,
        star: bool,
        depth: usize,
    ) -> Option<Vec<Pattern>> {
        self.charge_patterns(size)?;
        let mut items = (0..size).map(|_| None).collect::<Vec<_>>();
        while self.is_copy(state.index) {
            let mut next = self.next(state.index + 1);
            let from_end = self.decoder.op(next) == Some(Op::GET_LEN);
            if from_end {
                next = self.next(next + 1);
            }
            let Some(position) = self.small_constant(next) else {
                break;
            };
            next = self.next(next + 1);
            let position = if from_end {
                let ins = self.decoder.instrs.get(next)?;
                if ins.op_code != Op::BINARY_OP || ins.arg_repr.as_deref() != Some("-") {
                    return None;
                }
                next = self.next(next + 1);
                size.checked_sub(position)?
            } else {
                position
            };
            if !self.is_subscript(next) {
                break;
            }
            let item = items.get_mut(position)?;
            if item.is_some() {
                return None;
            }
            state.index = self.next(next + 1);
            let slot = self.slot();
            state.stack.push(slot);
            *item = Some(self.parse(state, slot, depth)?);
            while self.rotation(state.index).is_some()
                || self.decoder.op(state.index) == Some(Op::SWAP)
            {
                self.move_top(state)?;
            }
        }
        if star {
            *items.iter_mut().find(|item| item.is_none())? = Some(Pattern::Star(self.slot()));
        }
        Some(
            items
                .into_iter()
                .map(|item| item.unwrap_or(Pattern::Wildcard))
                .collect(),
        )
    }

    fn mapping(
        &mut self,
        state: &mut PatternState,
        subject: SlotId,
        depth: usize,
    ) -> Option<Pattern> {
        self.advance(state);
        self.branch(state)?;
        if self.decoder.op(state.index) == Some(Op::GET_LEN) {
            self.length_check(state)?;
        }
        if self.decoder.op(state.index) == Some(Op::POP_TOP) {
            self.advance(state);
            state.stack.pop()?;
            return Some(Pattern::Mapping(Vec::new(), None));
        }
        let keys = self.mapping_keys(state)?;
        let key_slot = self.slot();
        let values = self.slot();
        state.stack.extend([key_slot, values]);
        self.match_result(state, Op::MATCH_KEYS)?;
        let patterns = if self.decoder.op(state.index) == Some(Op::UNPACK_SEQUENCE) {
            self.unpack_patterns(state, keys.len(), None, depth)?
        } else if keys.is_empty() {
            Vec::new()
        } else if self.decoder.version < (3, 11) {
            self.indexed_patterns(state, keys.len(), false, depth)?
        } else {
            return None;
        };
        while self.decoder.op(state.index) == Some(Op::SWAP) {
            self.move_top(state)?;
        }
        let rest = if self.decoder.op(state.index) == Some(Op::BUILD_MAP) {
            Some(Box::new(self.mapping_rest(state)?))
        } else if self.decoder.version < (3, 11)
            && self.decoder.op(state.index) == Some(Op::POP_TOP)
            && self.decoder.op(self.next(state.index + 1))
                == Some(Op::LEGACY_COPY_DICT_WITHOUT_KEYS)
        {
            self.advance(state);
            (state.stack.pop()? == values).then_some(())?;
            self.advance(state);
            (state.stack.pop()? == key_slot).then_some(())?;
            let rest = self.slot();
            state.stack.push(rest);
            self.slots.get_mut(rest.0)?.capture = true;
            Some(Box::new(Pattern::Star(rest)))
        } else {
            while self.decoder.op(state.index) == Some(Op::POP_TOP)
                && state
                    .stack
                    .last()
                    .is_some_and(|&slot| [subject, key_slot, values].contains(&slot))
            {
                state.stack.pop()?;
                self.advance(state);
            }
            None
        };
        Some(Pattern::Mapping(
            keys.into_iter().zip(patterns).collect(),
            rest,
        ))
    }

    fn mapping_keys(&mut self, state: &mut PatternState) -> Option<Vec<Expr>> {
        if self.decoder.op(state.index) == Some(Op::LOAD_CONST) {
            let Value::Tuple(items) = self.decoder.instrs.get(state.index)?.arg_val.as_ref()?
            else {
                return None;
            };
            if items.len() > MAX_PATTERN_ITEMS {
                return None;
            }
            self.budget.constant_elements(items).ok()?;
            self.advance(state);
            return Some(items.iter().cloned().map(constant).collect());
        }
        let mut keys = Vec::new();
        while matches!(
            self.decoder.op(state.index),
            Some(
                Op::LOAD_CONST
                    | Op::LOAD_GLOBAL
                    | Op::LOAD_NAME
                    | Op::LOAD_FAST
                    | Op::LOAD_DEREF
                    | Op::LEGACY_LOAD_CLASSDEREF
            )
        ) {
            if keys.len() == MAX_PATTERN_ITEMS {
                return None;
            }
            keys.push(self.read_value(state)?);
        }
        if self.decoder.op(state.index) != Some(Op::BUILD_TUPLE)
            || self.count(state.index) != Some(keys.len())
        {
            return None;
        }
        self.advance(state);
        Some(keys)
    }

    fn mapping_rest(&mut self, state: &mut PatternState) -> Option<Pattern> {
        let rest = self.slot();
        state.stack.push(rest);
        self.advance(state);
        self.move_top(state)?;
        self.expect(state, Op::DICT_UPDATE)?;
        state.stack.pop()?;
        let count = self.count(state.index)?;
        if count > self.end.saturating_sub(state.index) {
            return None;
        }
        self.charge_patterns(count)?;
        self.expect(state, Op::UNPACK_SEQUENCE)?;
        state.stack.pop()?;
        for _ in 0..count {
            state.stack.push(self.slot());
        }
        for _ in 0..count {
            let depth = self.count(state.index)?;
            self.expect(state, Op::COPY)?;
            self.copy(state, depth)?;
            self.move_top(state)?;
            self.expect(state, Op::DELETE_SUBSCR)?;
            state.stack.pop()?;
            state.stack.pop()?;
        }
        if state.stack.last() != Some(&rest) {
            return None;
        }
        self.slots.get_mut(rest.0)?.capture = true;
        Some(Pattern::Star(rest))
    }

    fn literal_or_class(
        &mut self,
        state: &mut PatternState,
        slot: SlotId,
        depth: usize,
    ) -> Option<Pattern> {
        let mut trial = state.clone();
        let value = self.read_value(&mut trial)?;
        if self.decoder.op(trial.index) == Some(Op::LOAD_CONST)
            && self.decoder.op(self.next(trial.index + 1)) == Some(Op::MATCH_CLASS)
        {
            *state = trial;
            return self.class_pattern(state, value, depth);
        }
        let Some(ins) = self.decoder.instrs.get(trial.index) else {
            return self.capture(slot, None);
        };
        if !(ins.op_code == Op::IS_OP && ins.op_arg == Some(0)
            || ins.op_code == Op::COMPARE_OP && compare_operator(ins) == "==")
        {
            return self.capture(slot, None);
        }
        self.advance(&mut trial);
        self.branch(&mut trial)?;
        trial.stack.pop()?;
        *state = trial;
        Some(Pattern::Value(value))
    }

    fn class_pattern(
        &mut self,
        state: &mut PatternState,
        class: Expr,
        depth: usize,
    ) -> Option<Pattern> {
        let Value::Tuple(attrs) = self.decoder.instrs.get(state.index)?.arg_val.as_ref()? else {
            return None;
        };
        if attrs.len() > MAX_PATTERN_ITEMS {
            return None;
        }
        self.budget
            .collection_items(attrs.len(), size_of::<String>())
            .ok()?;
        let mut names = Vec::new();
        for attr in attrs {
            let Some(Value::String(attr)) = attr else {
                return None;
            };
            self.budget.collection_items(1, attr.len()).ok()?;
            names.push(attr.clone());
        }
        state.stack.pop()?;
        state.stack.push(self.slot());
        self.advance(state);
        let positional = self.count(state.index)?;
        self.match_result(state, Op::MATCH_CLASS)?;
        let total = positional.checked_add(names.len())?;
        let patterns = if self.decoder.op(state.index) == Some(Op::UNPACK_SEQUENCE) {
            self.unpack_patterns(state, total, None, depth)?
        } else if total == 0 {
            Vec::new()
        } else if self.decoder.version < (3, 11) {
            self.indexed_patterns(state, total, false, depth)?
        } else {
            return None;
        };
        let mut attrs = names.into_iter();
        let patterns = patterns
            .into_iter()
            .enumerate()
            .map(|(index, pattern)| {
                if index >= positional {
                    Some(Pattern::Keyword(attrs.next()?, Box::new(pattern)))
                } else {
                    Some(pattern)
                }
            })
            .collect::<Option<Vec<_>>>()?;
        Some(Pattern::Class(class, patterns))
    }

    fn match_result(&self, state: &mut PatternState, op: i32) -> Option<()> {
        self.expect(state, op)?;
        if self.is_copy(state.index) {
            self.advance(state);
        }
        self.branch(state)
    }

    fn unpack_patterns(
        &mut self,
        state: &mut PatternState,
        count: usize,
        star: Option<usize>,
        depth: usize,
    ) -> Option<Vec<Pattern>> {
        if count > self.end.saturating_sub(state.index)
            || (self.decoder.op(state.index) == Some(Op::UNPACK_SEQUENCE)
                && self.count(state.index) != Some(count))
        {
            return None;
        }
        self.charge_patterns(count)?;
        self.advance(state);
        state.stack.pop()?;
        let elements = (0..count).map(|_| self.slot()).collect::<Vec<_>>();
        state.stack.extend(elements.iter().rev().copied());
        let mut patterns = Vec::with_capacity(count);
        for (index, slot) in elements.into_iter().enumerate() {
            if Some(index) == star {
                self.slots.get_mut(slot.0)?.capture = true;
                patterns.push(Pattern::Star(slot));
            } else {
                patterns.push(self.parse(state, slot, depth)?);
            }
        }
        Some(patterns)
    }

    fn charge_patterns(&mut self, count: usize) -> Option<()> {
        if count > MAX_PATTERN_ITEMS {
            return None;
        }
        self.budget
            .collection_items(count, size_of::<Pattern>() + size_of::<Node>())
            .ok()
    }

    fn read_value(&mut self, state: &mut PatternState) -> Option<Expr> {
        let ins = self.decoder.instrs.get(state.index)?;
        self.advance(state);
        if ins.op_code == Op::LOAD_CONST {
            self.budget
                .constant_elements(std::slice::from_ref(&ins.arg_val))
                .ok()?;
            return Some(constant(ins.arg_val.clone()));
        }
        let identifier = operand_name(ins);
        self.budget
            .collection_items(1, size_of::<Expr>() + identifier.len())
            .ok()?;
        let mut value = name(identifier);
        let mut depth = 0;
        while self.decoder.op(state.index) == Some(Op::LOAD_ATTR) && state.index < self.end {
            if depth == MAX_DEPTH {
                return None;
            }
            let attribute = operand_name(self.decoder.instrs.get(state.index)?);
            self.budget
                .collection_items(1, size_of::<Expr>() + attribute.len())
                .ok()?;
            value = Expr::AttributeExpr {
                target: Box::new(value),
                attribute: attribute.to_owned(),
            };
            self.advance(state);
            depth += 1;
        }
        Some(value)
    }

    fn cleanup(&mut self, state: &mut PatternState) -> Option<()> {
        while state.index < self.end && !state.stack.is_empty() {
            match self.decoder.op(state.index)? {
                Op::POP_TOP => {
                    state.stack.pop()?;
                }
                op if is_store(op) => {
                    let slot = *state.stack.last()?;
                    let entry = self.slots.get(slot.0)?;
                    if !entry.capture || entry.name.is_some() {
                        break;
                    }
                    self.bind(slot, state.index)?;
                    state.stack.pop()?;
                }
                Op::SWAP
                | Op::LEGACY_ROT_TWO
                | Op::LEGACY_ROT_THREE
                | Op::LEGACY_ROT_FOUR
                | Op::LEGACY_ROT_N => {
                    self.move_top(state)?;
                    continue;
                }
                _ => break,
            }
            self.advance(state);
        }
        state
            .stack
            .iter()
            .all(|slot| self.slots.get(slot.0).is_some_and(|slot| !slot.capture))
            .then_some(())
    }

    fn resolve(&mut self, pattern: Pattern, depth: usize) -> Option<Node> {
        if depth >= MAX_DEPTH {
            return None;
        }
        let next = depth + 1;
        Some(match pattern {
            Pattern::Value(value) => Node::MatchValuePattern { value },
            Pattern::Wildcard => Node::MatchWildcardPattern,
            Pattern::Capture(slot, pattern) => {
                let name = self.capture_name(slot, None)?;
                let pattern = match pattern {
                    Some(pattern) => Some(Box::new(self.resolve(*pattern, next)?)),
                    None => None,
                };
                Node::MatchAsPattern { pattern, name }
            }
            Pattern::Star(slot) => Node::MatchStarPattern {
                name: self.capture_name(slot, Some("_"))?,
            },
            Pattern::Sequence(patterns) => Node::MatchSequencePattern {
                patterns: self.resolve_items(patterns, next)?,
                is_list: true,
            },
            Pattern::Mapping(entries, rest) => Node::MatchMappingPattern {
                entries: entries
                    .into_iter()
                    .map(|(key, value)| Some((key, self.resolve(value, next)?)))
                    .collect::<Option<_>>()?,
                rest: match rest {
                    Some(rest) => Some(Box::new(self.resolve(*rest, next)?)),
                    None => None,
                },
            },
            Pattern::Class(class_name, patterns) => Node::MatchClassPattern {
                class_name,
                patterns: self.resolve_items(patterns, next)?,
            },
            Pattern::Keyword(attribute, pattern) => Node::MatchKeywordPattern {
                attribute,
                pattern: Box::new(self.resolve(*pattern, next)?),
            },
            Pattern::Or(alternatives) => {
                let captures = &alternatives.first()?.1;
                let names = captures
                    .iter()
                    .map(|slot| self.slots.get(slot.0).map(|slot| slot.name))
                    .collect::<Option<Vec<_>>>()?;
                let mut patterns = Vec::with_capacity(alternatives.len());
                for (pattern, slots) in alternatives {
                    for (slot, &name) in slots.into_iter().zip(&names) {
                        self.slots.get_mut(slot.0)?.name = name;
                    }
                    patterns.push(self.resolve(pattern, next)?);
                }
                Node::MatchOrPattern { patterns }
            }
        })
    }

    fn resolve_items(&mut self, items: Vec<Pattern>, depth: usize) -> Option<Vec<Node>> {
        items
            .into_iter()
            .map(|item| self.resolve(item, depth))
            .collect()
    }

    fn capture(&mut self, slot: SlotId, pattern: Option<Pattern>) -> Option<Pattern> {
        self.slots.get_mut(slot.0)?.capture = true;
        Some(Pattern::Capture(slot, pattern.map(Box::new)))
    }

    fn bind(&mut self, slot: SlotId, index: usize) -> Option<()> {
        let name = operand_name(self.decoder.instrs.get(index)?);
        if name.is_empty() {
            return None;
        }
        self.slots.get_mut(slot.0)?.name = Some(name);
        Some(())
    }

    fn capture_name(&mut self, slot: SlotId, default: Option<&str>) -> Option<String> {
        let name = self.slots.get(slot.0)?.name.or(default)?;
        self.budget.collection_items(1, name.len()).ok()?;
        Some(name.to_owned())
    }

    fn slot(&mut self) -> SlotId {
        let id = SlotId(self.slots.len());
        self.slots.push(Slot::default());
        id
    }

    fn copy(&mut self, state: &mut PatternState, depth: usize) -> Option<SlotId> {
        let old = state.stack.get(state.stack.len().checked_sub(depth)?)?;
        let new = SlotId(self.slots.len());
        self.slots.push(*self.slots.get(old.0)?);
        state.stack.push(new);
        Some(new)
    }

    fn move_top(&self, state: &mut PatternState) -> Option<()> {
        let length = state.stack.len();
        if let Some(count) = self.rotation(state.index) {
            state
                .stack
                .get_mut(length.checked_sub(count)?..)?
                .rotate_right(1);
        } else if self.decoder.op(state.index) == Some(Op::SWAP) {
            let depth = self.count(state.index).filter(|&depth| depth >= 2)?;
            state
                .stack
                .swap(length.checked_sub(1)?, length.checked_sub(depth)?);
        } else {
            return None;
        }
        self.advance(state);
        Some(())
    }

    fn rotation(&self, index: usize) -> Option<usize> {
        match self.decoder.op(index)? {
            Op::LEGACY_ROT_TWO => Some(2),
            Op::LEGACY_ROT_THREE => Some(3),
            Op::LEGACY_ROT_FOUR => Some(4),
            Op::LEGACY_ROT_N => self.count(index).filter(|&count| count >= 2),
            _ => None,
        }
    }

    fn branch(&self, state: &mut PatternState) -> Option<()> {
        if state.index >= self.end
            || !self
                .decoder
                .op(state.index)
                .is_some_and(Op::is_conditional_jump)
        {
            return None;
        }
        let target = self.decoder.target(state.index)?;
        if target <= state.index || target > self.end {
            return None;
        }
        state.failures.push(target);
        self.advance(state);
        Some(())
    }

    fn expect(&self, state: &mut PatternState, op: i32) -> Option<()> {
        if self.decoder.op(state.index) != Some(op) || state.index >= self.end {
            return None;
        }
        self.advance(state);
        Some(())
    }

    fn count(&self, index: usize) -> Option<usize> {
        usize::try_from(self.decoder.arg(index)?)
            .ok()
            .filter(|&count| count <= MAX_PATTERN_ITEMS)
    }

    fn small_constant(&self, index: usize) -> Option<usize> {
        let ins = self.decoder.instrs.get(index)?;
        let value = match (ins.op_code, ins.arg_val.as_ref()) {
            (Op::LOAD_CONST, Some(Value::Integer(value))) => i64::from(*value),
            (Op::LOAD_CONST, Some(Value::Long(value))) => *value,
            _ => return None,
        };
        usize::try_from(value)
            .ok()
            .filter(|&value| value <= MAX_PATTERN_ITEMS)
    }

    fn is_subscript(&self, index: usize) -> bool {
        self.decoder.instrs.get(index).is_some_and(|ins| {
            ins.op_code == Op::BINARY_SUBSCR
                || ins.op_code == Op::BINARY_OP && ins.arg_repr.as_deref() == Some("[]")
        })
    }

    fn is_copy(&self, index: usize) -> bool {
        self.decoder.is_copy_top(index) || self.decoder.op(index) == Some(Op::LEGACY_DUP_TOP)
    }

    fn advance(&self, state: &mut PatternState) {
        state.index = self.next(state.index + 1);
    }

    fn next(&self, index: usize) -> usize {
        self.decoder.skip_ops(
            index,
            self.end,
            &[Op::EXTENDED_ARG, Op::NOT_TAKEN, Op::CACHE],
        )
    }

    fn skip_pops(&self, mut index: usize) -> usize {
        index = self.next(index);
        while index < self.end && self.decoder.op(index) == Some(Op::POP_TOP) {
            index = self.next(index + 1);
        }
        index
    }

    fn skip_failure_cleanup(&self, index: usize) -> usize {
        let index = self.skip_pops(index);
        self.decoder
            .target(index)
            .filter(|&target| {
                self.decoder.op(index) == Some(Op::JUMP_FORWARD)
                    && target > index
                    && target <= self.end
            })
            .map_or(index, |target| self.skip_pops(target))
    }
}

fn max_failure(failures: &[usize]) -> Option<usize> {
    failures.iter().copied().max()
}
