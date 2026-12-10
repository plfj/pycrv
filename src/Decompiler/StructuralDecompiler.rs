//! Reconstruction of Python syntax from bytecode.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use super::annotations::Annotation;
use super::compiler_artifacts::CompilerArtifacts;
use super::exception_regions::FinallyExits;
use super::symbolic_stack::SymbolicStack;
use crate::analysis::synthetic_cleanup_pass::SyntheticCleanupPass;
use crate::ast::ast_budget::AstBudget;
use crate::ast::ast_nodes::{ExprNode as Expr, StmtNode as Stmt, TypeParameter};
use crate::model::fail_fast_exception::FailFastException;
use crate::model::op_codes::OpCodes as Op;
use crate::model::python_code_object::{PythonCodeObject, PythonValue as Value};
use crate::model::python_instruction::PythonInstruction as Instruction;

pub(super) type DecodeResult<T> = Result<T, FailFastException>;
pub(super) type Recognition<T> = DecodeResult<Option<(T, usize)>>;
pub(super) const MAX_DEPTH: usize = 64;
pub(super) const PLACEHOLDER: &str = "\0pycrv_";

#[derive(Clone, Copy)]
pub(super) struct LoopRegion {
    pub(super) header: usize,
    pub(super) body: usize,
    pub(super) body_end: usize,
    pub(super) exit: Option<usize>,
    pub(super) break_at: Option<usize>,
    pub(super) iterator: bool,
    pub(super) inlined_break: bool,
    pub(super) terminal_break: bool,
}

/// Reconstructs the syntax tree for one normalized Python code object.
pub struct StructuralDecompiler<'a> {
    pub(super) code: &'a PythonCodeObject,
    pub(super) instrs: &'a [Instruction],
    offset_to_index: BTreeMap<i32, usize>,
    first_jump_to: BTreeMap<i32, usize>,
    pub(super) depth: usize,
    pub(super) loops: Vec<LoopRegion>,
    pub(super) active_handlers: BTreeSet<usize>,
    pub(super) finally_exits: Vec<FinallyExits>,
    pub(super) handler_stops: BTreeSet<usize>,
    pub(super) with_depth: usize,
    pub(super) cleared_fast_vars: BTreeSet<String>,
    pub(super) active_kw_names: Option<Vec<String>>,
    pub(super) private_scope: Option<&'a str>,
    pub(super) private_attributes: &'a [Option<Value>],
    pub(super) in_comprehension: bool,
    pub(super) in_type_param_default: bool,
    pub(super) global_reads: BTreeSet<&'a str>,
    pub(super) type_params: Vec<TypeParameter>,
    pub(super) type_param_budget: AstBudget,
    pub(super) deferred_annotations: BTreeMap<i32, Annotation>,
    pub(super) compiler_artifacts: CompilerArtifacts,
    dead_branches: BTreeMap<usize, Stmt>,
    pub(super) version: (u32, u32),
}

impl<'a> StructuralDecompiler<'a> {
    /// Creates a decompiler for a decoded code object.
    pub fn new(code: &'a PythonCodeObject) -> Self {
        let instrs = &code.instructions;
        let mut offset_to_index = BTreeMap::new();
        let mut first_jump_to = BTreeMap::new();
        let mut cleared_fast_vars = BTreeSet::new();
        for (index, ins) in instrs.iter().enumerate() {
            offset_to_index.entry(ins.offset).or_insert(index);
            if let Some(target) = ins.target_offset {
                first_jump_to.entry(target).or_insert(index);
            }
            if ins.op_code == Op::LOAD_FAST_AND_CLEAR {
                let name = operand_name(ins);
                if !name.is_empty() {
                    cleared_fast_vars.insert(name.to_owned());
                }
            }
        }
        let mut version = code.python_version.split('.');
        let version = (
            version.next().and_then(|n| n.parse().ok()).unwrap_or(0),
            version.next().and_then(|n| n.parse().ok()).unwrap_or(0),
        );
        // Classes use a non-function scope with a name supplied by the class
        // definition. Their nested functions inherit that private-name scope.
        let private_scope = is_class_body(code).then_some(code.name.as_str());
        let private_attributes = if version >= (3, 13) && private_scope.is_some() {
            instrs
                .windows(2)
                .rev()
                .find_map(|pair| {
                    let [load, store] = pair else {
                        return None;
                    };
                    match &load.arg_val {
                        Some(Value::Tuple(items))
                            if load.op_code == Op::LOAD_CONST
                                && store.op_code == Op::STORE_NAME
                                && operand_name(store) == "__static_attributes__" =>
                        {
                            Some(items.as_slice())
                        }
                        _ => None,
                    }
                })
                .unwrap_or_default()
        } else {
            &[]
        };
        Self {
            code,
            instrs,
            offset_to_index,
            first_jump_to,
            depth: 0,
            loops: Vec::new(),
            active_handlers: BTreeSet::new(),
            finally_exits: Vec::new(),
            handler_stops: BTreeSet::new(),
            with_depth: 0,
            cleared_fast_vars,
            active_kw_names: None,
            private_scope,
            private_attributes,
            in_comprehension: false,
            in_type_param_default: false,
            global_reads: BTreeSet::new(),
            type_params: Vec::new(),
            type_param_budget: AstBudget::new(),
            deferred_annotations: BTreeMap::new(),
            compiler_artifacts: CompilerArtifacts::default(),
            dead_branches: BTreeMap::new(),
            version,
        }
    }

    /// Decompiles the object's instructions in bytecode order.
    pub fn decompile(&mut self) -> DecodeResult<Vec<Stmt>> {
        self.active_kw_names = None;
        self.type_params.clear();
        self.type_param_budget = AstBudget::new();
        self.deferred_annotations.clear();
        self.global_reads.clear();
        self.decompile_body().map_err(|error| {
            FailFastException::new(
                format!("Error in code object '{}': {error}", self.code.name),
                Some(Box::new(error)),
            )
        })
    }

    pub(super) fn child<'code>(&self, code: &'code PythonCodeObject) -> StructuralDecompiler<'code>
    where
        'a: 'code,
    {
        let mut child = StructuralDecompiler::new(code);
        child.depth = self.depth;
        if child.private_scope.is_none() {
            child.private_scope = self.private_scope;
            child.private_attributes = self.private_attributes;
        }
        child
    }

    fn decompile_body(&mut self) -> DecodeResult<Vec<Stmt>> {
        self.code.validate_control_flow()?;
        self.compiler_artifacts = CompilerArtifacts::build(self.code, self.version)?;
        self.prepare_class_annotations()?;
        self.dead_branches = self.plan_dead_branches()?;
        let mut statements =
            self.decompile_range(0..self.instrs.len(), &mut SymbolicStack::default())?;
        let declaration_position = if self.code.name == "<module>" {
            module_preamble(&mut statements)
        } else {
            0
        };
        let mut modified = BTreeSet::new();
        let mut globals = self
            .global_reads
            .iter()
            .map(|&name| name.to_owned())
            .collect::<BTreeSet<_>>();
        for ins in self.instrs {
            match ins.op_code {
                Op::STORE_DEREF | Op::DELETE_DEREF => {
                    let name = operand_text(ins);
                    if self.code.free_vars.contains(&name) {
                        modified.insert(name);
                    }
                }
                Op::STORE_GLOBAL | Op::DELETE_GLOBAL => {
                    let name = operand_text(ins);
                    if !name.is_empty() {
                        globals.insert(name);
                    }
                }
                _ => {}
            }
        }
        if !modified.is_empty() {
            statements.insert(
                0,
                Stmt::NonlocalStmt {
                    names: modified.into_iter().collect(),
                },
            );
        }
        if !globals.is_empty() {
            statements.insert(
                declaration_position,
                Stmt::GlobalStmt {
                    names: globals.into_iter().collect(),
                },
            );
        }
        let mut budget = AstBudget::new();
        budget.statements(&statements)?;
        self.preserve_unreachable_else(&mut statements, &mut budget)?;
        // Starting in 3.14, independent returns and arms of one return can
        // compile differently. Resolve them using line information at the branch.
        if self.version >= (3, 12)
            && (self.version < (3, 14)
                || self.code.name == "<lambda>"
                || self.instrs.iter().all(|ins| ins.starts_line.is_none()))
        {
            self.merge_trailing_conditional_return(&mut statements)?;
        }
        self.append_unused_name_references(&mut statements, &mut budget)?;
        self.append_unreachable_literals(&mut statements, &mut budget)?;
        AstBudget::new().statements(&statements)?;
        SyntheticCleanupPass::clean_statements(statements)
    }

    pub(super) fn unmangle_private<'name>(&self, name: &'name str) -> Option<&'name str> {
        let class = self.private_scope?.trim_start_matches('_');
        if class.is_empty() {
            return None;
        }
        let original = name.strip_prefix('_')?.strip_prefix(class)?;
        (original.starts_with("__") && !original.ends_with("__") && !original.contains('.'))
            .then_some(original)
    }

    pub(super) fn is_class_body(&self) -> bool {
        is_class_body(self.code)
    }

    pub(super) fn attribute_spelling<'name>(&self, name: &'name str) -> &'name str {
        self.unmangle_private(name)
            // CPython sorts __static_attributes__ and retains the source spelling.
            .filter(|&original| {
                self.private_attributes
                    .binary_search_by(|item| match item {
                        Some(Value::String(attr)) => attr.as_str().cmp(original),
                        _ => std::cmp::Ordering::Less,
                    })
                    .is_ok()
            })
            .unwrap_or(name)
    }

    fn merge_trailing_conditional_return(&self, statements: &mut Vec<Stmt>) -> DecodeResult<()> {
        let mut returns = self.instrs.iter().enumerate().rev().filter_map(|(i, ins)| {
            matches!(ins.op_code, Op::RETURN_VALUE | Op::RETURN_CONST).then_some(i)
        });
        let Some(last) = returns.next() else {
            return Ok(());
        };
        if self.returns_borrowed_local(last) {
            return Ok(());
        }
        if matches!(self.version, (3, 12 | 13)) {
            // A chained comparison can copy a standalone return into its cleanup
            // path. Merging the returns would remove that copy from the bytecode.
            let previous = returns.next().and_then(|index| self.source_line_at(index));
            let last = self.source_line_at(last);
            if previous.zip(last).is_some_and(|(a, b)| a != b)
                && (self.version == (3, 13)
                    || returns.next().and_then(|index| self.source_line_at(index)) == last)
            {
                return Ok(());
            }
        }
        while let [
            ..,
            Stmt::IfStmt {
                condition,
                then_body,
                else_body,
            },
            Stmt::ReturnStmt {
                value,
                from_return_const: false,
            },
        ] = statements.as_slice()
        {
            if else_body.is_empty() {
                if let [
                    Stmt::ReturnStmt {
                        value: then_value,
                        from_return_const: false,
                    },
                ] = then_body.as_slice()
                {
                    let value = Expr::TernaryExpr {
                        condition: condition.clone(),
                        if_true: then_value
                            .clone()
                            .unwrap_or_else(|| Box::new(constant(None))),
                        if_false: value.clone().unwrap_or_else(|| Box::new(constant(None))),
                    };
                    AstBudget::expression_size(&value)?;
                    statements.truncate(statements.len() - 2);
                    statements.push(return_stmt(value, false));
                    continue;
                }
            }
            break;
        }
        Ok(())
    }

    pub(super) fn returns_borrowed_local(&self, index: usize) -> bool {
        // CPython's final conditional-expression arm loads an owning reference
        // when it returns a local. Preserve a standalone return that borrows it.
        self.op(index) == Some(Op::RETURN_VALUE)
            && index
                .checked_sub(1)
                .and_then(|prev| self.instrs.get(prev))
                .is_some_and(|ins| ins.op_name == "LOAD_FAST_BORROW")
    }

    pub(super) fn decompile_range(
        &mut self,
        range: Range<usize>,
        stack: &mut SymbolicStack,
    ) -> DecodeResult<Vec<Stmt>> {
        if self.depth >= MAX_DEPTH {
            return Err(fail("decompilation nesting exceeds 64 levels"));
        }
        if range.start > range.end || range.end > self.instrs.len() {
            return Err(fail(format!("instruction range {range:?} out of bounds")));
        }
        self.depth += 1;
        let result = self.decompile_range_inner(range, stack);
        self.depth -= 1;
        result
    }

    fn decompile_range_inner(
        &mut self,
        range: Range<usize>,
        stack: &mut SymbolicStack,
    ) -> DecodeResult<Vec<Stmt>> {
        let mut statements = Vec::new();
        let mut budget = AstBudget::new();
        let mut index = range.start;
        while index < range.end {
            if self.handler_stops.contains(&index) {
                break;
            }
            let ins = self.instruction(index)?;
            let before = statements.len();
            let at_statement = stack.count() == 0;
            let next = self
                .decompile_at(index, &range, stack, &mut statements)
                .map_err(|error| {
                    FailFastException::new(
                        format!("Error executing [{ins}] at index {index}: {error}"),
                        Some(Box::new(error)),
                    )
                })?;
            if next <= index || next > range.end {
                return Err(fail(format!(
                    "invalid successor {next} at offset {}",
                    ins.offset
                )));
            }
            if let Some(branch) = self.dead_branches.get(&index) {
                if at_statement
                    && (self.version < (3, 10)
                        || (ins.op_code == Op::NOP
                            && next == index + 1
                            && statements.len() == before)
                        || (ins.op_code != Op::NOP && ins.starts_line.is_some())
                        || self.is_implicit_none_return(index..range.end))
                {
                    statements.insert(before.min(statements.len()), branch.clone());
                }
            }
            budget.statements(statements.get(before..).unwrap_or_default())?;
            index = next;
        }
        Ok(statements)
    }

    fn decompile_at(
        &mut self,
        index: usize,
        range: &Range<usize>,
        stack: &mut SymbolicStack,
        statements: &mut Vec<Stmt>,
    ) -> DecodeResult<usize> {
        let end = range.end;
        let ins = self.instruction(index)?;
        if let Some(next) = self.inlined_iterator_break(index, end) {
            statements.push(Stmt::BreakStmt);
            return Ok(next);
        }
        if self
            .loops
            .last()
            .is_some_and(|region| region.terminal_break)
            && let Some(after) = self.constant_return_end(index, end)
            && self.is_implicit_none_return(index..after)
        {
            statements.push(Stmt::BreakStmt);
            return Ok(self.after_terminal(after - 1, end));
        }
        if self
            .loops
            .last()
            .is_some_and(|region| region.break_at == Some(index))
        {
            statements.push(Stmt::BreakStmt);
            return Ok(end);
        }
        if let Some((statement, next)) = self.try_finally_exit(index, end, stack)? {
            statements.push(statement);
            return Ok(next);
        }
        if let Some(next) = self.skip_inline_exit_cleanup(index, end) {
            return Ok(next);
        }
        if let Some(next) = self.try_annotation_marker(index, end, range.start == 0, statements) {
            return Ok(next);
        }
        if let Some((statement, next)) = self.try_except_return(index, end, stack)? {
            statements.push(statement);
            return Ok(next);
        }
        if matches!(
            ins.op_code,
            Op::PUSH_EXC_INFO | Op::POP_EXCEPT | Op::CHECK_EXC_MATCH
        ) {
            return Ok(end);
        }
        if ins.op_code == Op::LEGACY_SETUP_FINALLY
            && let Some((body, next)) = self.try_loop(index, end, stack)?
        {
            statements.extend(body);
            return Ok(next);
        }
        if let Some((region, next)) = self.try_legacy_try(index, end, stack)? {
            statements.extend(region);
            return Ok(next);
        }
        if let Some((statement, next)) = self.try_with(index, end, stack)? {
            statements.push(statement);
            return Ok(next);
        }
        if is_jump(ins.op_code) {
            return self.decompile_jump(index, end, stack, statements);
        }
        if let Some((statement, next)) = self.try_import(index, end)? {
            statements.push(statement);
            return Ok(next);
        }
        if let Some((value, next)) = self.try_await_or_yield_from(index, end, stack)? {
            stack.push_checked(value)?;
            return Ok(next);
        }
        if let Some((value, next)) = self.try_genexpr_collection(index, end)? {
            stack.push_checked(value)?;
            return Ok(next);
        }
        if let Some((comprehension, next)) = self.try_inlined_comprehension(index, end, stack)? {
            stack.push_checked(comprehension.value)?;
            if let Some(store) = comprehension.store {
                self.execute_instruction(store, stack, statements)?;
            }
            return Ok(next);
        }
        if let Some((body, next)) = self.try_loop(index, end, stack)? {
            statements.extend(body);
            return Ok(next);
        }
        if let Some((region, next)) = self.try_unprotected_finally(index, end, stack)? {
            statements.extend(region);
            return Ok(next);
        }
        if let Some((region, next)) = self.try_exception_region(index, end, stack)? {
            statements.extend(region);
            return Ok(next);
        }
        if let Some((region, next)) = self.try_empty_except(index, end, stack)? {
            statements.extend(region);
            return Ok(next);
        }
        if let Some((statement, next)) = self.try_match(index, end, stack)? {
            statements.push(statement);
            return Ok(next);
        }
        if let Some((statement, next)) = self.try_unpack_assignment(index, end, stack)? {
            statements.push(statement);
            return Ok(next);
        }
        if let Some((value, next)) = self.try_ternary(index, end, stack)? {
            stack.push_checked(value)?;
            return Ok(next);
        }
        if let Some((statement, next)) = self.try_discarded_ternary(index, end, stack)? {
            statements.push(statement);
            return Ok(next);
        }
        if let Some((value, next)) = self.try_short_circuit(index, end, stack)? {
            stack.push_checked(value)?;
            return Ok(next);
        }
        if let Some((tail, next)) = self.try_duplicated_conditional_tail(index, end, stack)? {
            statements.extend(tail);
            return Ok(next);
        }
        if let Some((statement, next)) = self.try_assert(index, end, stack)? {
            statements.push(statement);
            return Ok(next);
        }
        if let Some((statement, next)) = self.try_chained_assignment(index, end, stack)? {
            statements.push(statement);
            return Ok(next);
        }
        if let Some((value, next)) = self.try_walrus(index, end, stack)? {
            stack.push_checked(value)?;
            return Ok(next);
        }
        if let Some((statement, next)) = self.try_conditional(index, end, stack)? {
            statements.push(statement);
            return Ok(next);
        }
        if let Some((value, next)) = self.try_chained_comparison(index, end, stack)? {
            stack.push_checked(value)?;
            return Ok(next);
        }
        self.execute_instruction(index, stack, statements)?;
        if matches!(ins.op_code, Op::RETURN_VALUE | Op::RETURN_CONST) {
            return Ok(self.after_terminal(index, end));
        }
        Ok(index + 1)
    }

    fn decompile_jump(
        &mut self,
        index: usize,
        end: usize,
        stack: &mut SymbolicStack,
        statements: &mut Vec<Stmt>,
    ) -> DecodeResult<usize> {
        if let Some((region, next)) = self.try_empty_except(index, end, stack)? {
            statements.extend(region);
            return Ok(next);
        }
        if let Some((value, next)) = self.try_legacy_folded_ternary(index, end, stack)? {
            stack.push_checked(value)?;
            return Ok(next);
        }
        let target = self.require_target(self.instruction(index)?)?;
        if let Some(statement) = self.loop_jump(target) {
            statements.push(statement);
            return Ok(index + 1);
        }
        if target <= index {
            return Err(fail(format!(
                "unrecognized back edge to offset {}",
                self.instruction(target)?.offset
            )));
        }
        if target >= end
            && self.code.name == "<lambda>"
            && self.op(target) == Some(Op::RETURN_VALUE)
        {
            // Legacy lambdas can jump out of one arm to a shared return.
            self.execute_instruction(target, stack, statements)?;
        }
        Ok(target.min(end))
    }

    pub(super) fn after_terminal(&self, index: usize, end: usize) -> usize {
        (index + 1..end)
            .find(|&candidate| {
                self.instrs.get(candidate).is_some_and(|target| {
                    target.is_jump_target
                        && self
                            .first_jump_to
                            .get(&target.offset)
                            .is_some_and(|&first| first <= index)
                })
            })
            .unwrap_or(end)
    }

    pub(super) fn instruction(&self, index: usize) -> DecodeResult<&'a Instruction> {
        self.instrs
            .get(index)
            .ok_or_else(|| fail(format!("instruction index {index} out of bounds")))
    }

    pub(super) fn op(&self, index: usize) -> Option<i32> {
        self.instrs.get(index).map(|ins| ins.op_code)
    }

    pub(super) fn arg(&self, index: usize) -> Option<i32> {
        self.instrs.get(index).and_then(|ins| ins.op_arg)
    }

    pub(super) fn source_line_at(&self, index: usize) -> Option<i32> {
        self.instrs
            .get(..=index)?
            .iter()
            .rev()
            .find_map(|ins| ins.starts_line)
    }

    pub(super) fn index_of(&self, offset: i32) -> Option<usize> {
        self.offset_to_index.get(&offset).copied()
    }

    pub(super) fn target(&self, index: usize) -> Option<usize> {
        self.instrs
            .get(index)
            .and_then(|ins| ins.target_offset)
            .and_then(|offset| self.index_of(offset))
    }

    pub(super) fn require_target(&self, ins: &Instruction) -> DecodeResult<usize> {
        ins.target_offset
            .and_then(|offset| self.index_of(offset))
            .ok_or_else(|| {
                fail(format!(
                    "invalid jump target {:?} at offset {}",
                    ins.target_offset, ins.offset
                ))
            })
    }

    pub(super) fn skip_ops(&self, start: usize, end: usize, ignored: &[i32]) -> usize {
        start
            + self
                .instrs
                .iter()
                .take(end)
                .skip(start)
                .take_while(|ins| ignored.contains(&ins.op_code))
                .count()
    }

    pub(super) fn skip_transparent(&self, start: usize, end: usize) -> usize {
        self.skip_ops(
            start,
            end,
            &[Op::NOP, Op::NOT_TAKEN, Op::CACHE, Op::EXTENDED_ARG],
        )
    }

    pub(super) fn loop_jump(&self, target: usize) -> Option<Stmt> {
        if self
            .loops
            .iter()
            .any(|region| region.exit == Some(target) || region.break_at == Some(target))
        {
            Some(Stmt::BreakStmt)
        } else if self
            .loops
            .iter()
            .any(|region| target == region.header || target == region.body)
        {
            Some(Stmt::ContinueStmt)
        } else {
            None
        }
    }

    pub(super) fn evaluate_expression(
        &mut self,
        range: Range<usize>,
    ) -> DecodeResult<Option<Expr>> {
        match self.evaluate_stack(range)? {
            Some(mut stack) if stack.count() == 1 => Ok(Some(stack.pop()?)),
            _ => Ok(None),
        }
    }

    pub(super) fn evaluate_stack(
        &mut self,
        range: Range<usize>,
    ) -> DecodeResult<Option<SymbolicStack>> {
        let saved_keywords = self.active_kw_names.take();
        let mut stack = SymbolicStack::default();
        let result = self.decompile_range(range, &mut stack);
        self.active_kw_names = saved_keywords;
        Ok(result?.is_empty().then_some(stack))
    }
}

fn is_class_body(code: &PythonCodeObject) -> bool {
    code.flags & 0x02 == 0 && !code.name.starts_with('<')
}

pub(super) fn fail(message: impl Into<String>) -> FailFastException {
    FailFastException::new(message, None)
}

pub(super) fn name(value: impl Into<String>) -> Expr {
    Expr::NameExpr { name: value.into() }
}

pub(super) fn constant(value: Option<Value>) -> Expr {
    Expr::ConstantExpr { value }
}

pub(super) const fn is_none(value: &Expr) -> bool {
    matches!(value, Expr::ConstantExpr { value: None })
}

pub(super) fn operand_text(ins: &Instruction) -> String {
    operand_name(ins).to_owned()
}

pub(super) fn operand_name(ins: &Instruction) -> &str {
    match &ins.arg_val {
        Some(Value::String(name)) => name,
        _ if matches!(
            ins.op_name.as_str(),
            "LOAD_COMMON_CONSTANT" | "LOAD_SPECIAL"
        ) =>
        {
            ins.arg_repr.as_deref().unwrap_or_default()
        }
        _ => "",
    }
}

pub(super) fn call_operand(ins: &Instruction) -> (&str, bool) {
    let (display_name, marked) = strip_null(ins.arg_repr.as_deref().unwrap_or_default());
    let name = operand_name(ins);
    (name, marked && display_name == name)
}

pub(super) fn strip_null(value: &str) -> (&str, bool) {
    let stripped = value
        .strip_prefix("NULL|self + ")
        .or_else(|| value.strip_prefix("NULL + "))
        .or_else(|| value.strip_suffix(" + NULL|self"))
        .or_else(|| value.strip_suffix(" + NULL"));
    (stripped.unwrap_or(value), stripped.is_some())
}

pub(super) const fn is_jump(op: i32) -> bool {
    matches!(
        op,
        Op::JUMP_FORWARD | Op::JUMP_BACKWARD | Op::JUMP_BACKWARD_NO_INTERRUPT
    )
}

pub(super) const fn is_store(op: i32) -> bool {
    matches!(
        op,
        Op::STORE_FAST | Op::STORE_NAME | Op::STORE_GLOBAL | Op::STORE_DEREF
    )
}

fn module_preamble(statements: &mut [Stmt]) -> usize {
    let mut start = 0;
    if let [first, next, ..] = statements {
        if is_future_import(next) {
            if let Stmt::AssignStmt { targets, value } = first {
                if matches!(targets.as_slice(), [Expr::NameExpr { name }] if name == "__doc__")
                    && matches!(
                        value.as_ref(),
                        Expr::ConstantExpr {
                            value: Some(Value::String(_) | Value::SurrogateString(_))
                        }
                    )
                {
                    *first = Stmt::ExprStmt {
                        expression: value.clone(),
                    };
                    start = 1;
                }
            }
        }
    }
    start
        + statements
            .iter()
            .skip(start)
            .take_while(|stmt| is_future_import(stmt))
            .count()
}

fn is_future_import(stmt: &Stmt) -> bool {
    matches!(stmt, Stmt::ImportFromStmt { module: Some(module), level: 0, .. } if module == "__future__")
}

pub(super) fn assignment(targets: Vec<Expr>, value: Expr) -> Stmt {
    Stmt::AssignStmt {
        targets,
        value: Box::new(value),
    }
}

pub(super) fn return_stmt(value: Expr, from_return_const: bool) -> Stmt {
    Stmt::ReturnStmt {
        value: Some(Box::new(value)),
        from_return_const,
    }
}

pub(super) fn subscript(target: Expr, index: Expr) -> Expr {
    Expr::SubscriptExpr {
        target: Box::new(target),
        index: Box::new(index),
    }
}

pub(super) fn starred(value: Expr) -> Expr {
    Expr::StarredExpr {
        value: Box::new(value),
    }
}

pub(super) fn expression_name(expr: &Expr) -> Option<&str> {
    match expr {
        Expr::NameExpr { name }
        | Expr::ConstantExpr {
            value: Some(Value::String(name)),
        } => Some(name),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use std::io::ErrorKind;
    use std::path::Path;
    use std::sync::Arc;

    use super::{
        Expr, Instruction, MAX_DEPTH, Op, PythonCodeObject, Stmt, StructuralDecompiler, Value,
    };
    use crate::ast::ast_budget::MAX_AST_BYTES;
    use crate::core::py_bridge::PyBridge;
    use crate::core::python_locator::PythonLocator;
    use crate::decompiler::python_emitter::PythonEmitter;
    use crate::decompiler::symbolic_stack::SymbolicStack;
    use crate::model::exception_table_entry::ExceptionTableEntry;
    use crate::model::fail_fast_exception::FailFastException;
    use crate::model::frozen_set_value::FrozenSetValue;
    use crate::verification::bytecode_comparer::BytecodeComparer;

    fn instruction(offset: i32, op_code: i32, target_offset: Option<i32>) -> Instruction {
        Instruction {
            offset,
            op_code,
            op_name: Op::NAMED
                .iter()
                .find(|&&(_, code)| code == op_code)
                .map_or_else(String::new, |&(name, _)| name.to_owned()),
            op_arg: None,
            arg_val: None,
            arg_repr: None,
            target_offset,
            is_jump_target: false,
            starts_line: None,
        }
    }

    fn named_instructions(ops: &[(i32, Option<&str>, Option<i32>)]) -> Vec<Instruction> {
        ops.iter()
            .zip((0_i32..).step_by(2))
            .map(|(&(op, name, target), offset)| Instruction {
                arg_val: name.map(|name| Value::String(String::from(name))),
                ..instruction(offset, op, target)
            })
            .collect()
    }

    fn code(instructions: Vec<Instruction>) -> PythonCodeObject {
        PythonCodeObject {
            name: "<module>".to_owned(),
            qual_name: "<module>".to_owned(),
            python_version: "3.14.0".to_owned(),
            file_name: String::new(),
            first_line_no: 1,
            arg_count: 0,
            pos_only_arg_count: 0,
            kw_only_arg_count: 0,
            stack_size: 1,
            flags: 0,
            constants: Vec::new(),
            names: Vec::new(),
            var_names: Vec::new(),
            free_vars: Vec::new(),
            cell_vars: Vec::new(),
            instructions,
            exception_table: Vec::new(),
            nested_codes: Vec::new(),
        }
    }

    #[test]
    fn roundtrips_cpython_314_finalizers_returns_and_comprehensions() {
        assert_roundtrip(
            "3.14",
            r"def handled(value):
    try:
        return work(value)
    except ValueError:
        return None
    finally:
        cleanup(value)

def finalized(value):
    try:
        work(value)
    except ValueError:
        handle(value)
    finally:
        result = apply(value if value else 0)
    return result

def nested_return(first, second):
    if first:
        return 1
    return [2 if second else 3]

def nested_comprehension(data):
    return {
        key: [(x, y)
              for x in values
              for y in values
              if x != y
              if (x + y) % 2 == 0]
        for key, values in data.items()
        if values
    }

def generated(values):
    return (item * 2 for item in values
            if item % 2 == 0)
",
        );
    }

    #[test]
    fn roundtrips_cpython_314_cleanup_branches_and_source_expressions() {
        assert_roundtrip(
            "3.14",
            r#""""Module docstring."""
from __future__ import annotations

label = "module"

class Sample:
    global label
    value = label

    def __read(self, items: list[int]) -> 'Result':
        return t"{items[0]!r}: {1+2}"

def read_label():
    global label
    return label

def choose(flag):
    try:
        if flag:
            return 1
        return 2
    finally:
        if flag:
            print("true")
        else:
            print("false")

def mixed(a, b, c):
    return (a or b) and c

def first_truthy(items):
    for item in items:
        if item:
            break
    else:
        return None
    return item
"#,
        );
    }

    #[test]
    fn roundtrips_legacy_conditional_returns() {
        for version in ["3.8", "3.9"] {
            assert_roundtrip(
                version,
                r"def choose(a, b, c, d):
    return (a if b else c) if d else b

def cleanup(flag):
    try:
        if flag:
            return 1
        return 2
    finally:
        print('cleanup')
",
            );
        }
    }

    fn assert_roundtrip(version: &str, source: &str) {
        let path = Path::new("roundtrip.py");
        let version = Some(version);
        match PythonLocator::find(path, version) {
            Err(error) if error.kind() == ErrorKind::NotFound => return,
            result => drop(result.expect("probe CPython")),
        }
        let original = PyBridge::load_source(source, version).expect("compile fixture");
        let statements = StructuralDecompiler::new(&original)
            .decompile()
            .expect("decompile fixture");
        let recovered = PythonEmitter::emit(&statements).expect("emit recovered source");
        let diff = BytecodeComparer::compare(path, &recovered, Some(&original))
            .expect("recompile recovered source");
        assert!(diff.is_identical, "{:#?}\n{recovered}", diff.discrepancies);
    }

    #[test]
    fn returns_a_literal_from_an_unprotected_try() {
        let mut instructions = named_instructions(&[
            (Op::NOP, None, None),
            (Op::NOP, None, None),
            (Op::LOAD_FAST, Some("value"), None),
            (Op::STORE_FAST, Some("cleaned"), None),
            (Op::LOAD_CONST, None, None),
            (Op::RETURN_VALUE, None, None),
            (Op::PUSH_EXC_INFO, None, None),
            (Op::LOAD_FAST, Some("value"), None),
            (Op::STORE_FAST, Some("cleaned"), None),
            (Op::RERAISE, None, None),
            (Op::COPY, None, None),
            (Op::POP_EXCEPT, None, None),
            (Op::RERAISE, None, None),
        ]);
        instructions[4].arg_val = Some(Value::Integer(223));
        let mut code = code(instructions);
        code.name = "f".to_owned();
        code.exception_table.push(ExceptionTableEntry {
            start: 12,
            end: 20,
            target: 20,
            depth: 1,
            last_i: true,
        });
        let statements = StructuralDecompiler::new(&code).decompile().unwrap();
        assert_eq!(
            PythonEmitter::emit(&statements).unwrap(),
            "try:\n    return 223\nfinally:\n    cleaned = value\n"
        );
    }

    #[test]
    fn restores_a_return_distributed_across_finalizer_arms() {
        let mut instructions = named_instructions(&[
            (Op::NOP, None, None),
            (Op::NOP, None, None),
            (Op::LOAD_FAST, Some("flag"), None),
            (Op::POP_JUMP_IF_FALSE, None, Some(16)),
            (Op::LOAD_FAST, Some("left"), None),
            (Op::STORE_FAST, Some("cleaned"), None),
            (Op::LOAD_CONST, None, None),
            (Op::RETURN_VALUE, None, None),
            (Op::LOAD_FAST, Some("right"), None),
            (Op::STORE_FAST, Some("cleaned"), None),
            (Op::LOAD_CONST, None, None),
            (Op::RETURN_VALUE, None, None),
            (Op::PUSH_EXC_INFO, None, None),
            (Op::LOAD_FAST, Some("flag"), None),
            (Op::POP_JUMP_IF_FALSE, None, Some(36)),
            (Op::LOAD_FAST, Some("left"), None),
            (Op::STORE_FAST, Some("cleaned"), None),
            (Op::RERAISE, None, None),
            (Op::LOAD_FAST, Some("right"), None),
            (Op::STORE_FAST, Some("cleaned"), None),
            (Op::RERAISE, None, None),
            (Op::COPY, None, None),
            (Op::POP_EXCEPT, None, None),
            (Op::RERAISE, None, None),
        ]);
        instructions[6].arg_val = Some(Value::Integer(233));
        instructions[10].arg_val = Some(Value::Integer(233));
        let mut code = code(instructions);
        code.name = "f".to_owned();
        code.exception_table.push(ExceptionTableEntry {
            start: 24,
            end: 42,
            target: 42,
            depth: 1,
            last_i: true,
        });
        let statements = StructuralDecompiler::new(&code).decompile().unwrap();
        assert_eq!(
            PythonEmitter::emit(&statements).unwrap(),
            "try:\n    return 233\nfinally:\n    if flag:\n        cleaned = left\n    else:\n        cleaned = right\n"
        );
    }

    #[test]
    fn restores_elided_metadata_inside_a_nested_suite() {
        let mut instructions = named_instructions(&[
            (Op::LOAD_FAST, Some("flag"), None),
            (Op::POP_JUMP_IF_FALSE, None, Some(10)),
            (Op::NOP, None, None),
            (Op::LOAD_GLOBAL, Some("live"), None),
            (Op::POP_TOP, None, None),
            (Op::LOAD_CONST, None, None),
            (Op::RETURN_VALUE, None, None),
        ]);
        instructions[2].starts_line = Some(2);
        instructions[3].starts_line = Some(3);
        instructions[5].op_arg = Some(0);
        let mut code = code(instructions);
        code.name = "f".to_owned();
        code.python_version = "3.11.0".to_owned();
        code.flags = 0x03;
        code.names = vec!["removed".to_owned(), "live".to_owned()];
        code.constants = vec![None, Some(Value::Bool(false)), Some(Value::Integer(99))];
        let mut decoder = StructuralDecompiler::new(&code);
        decoder.depth = 2;
        let source = PythonEmitter::emit(&decoder.decompile().unwrap()).unwrap();
        assert!(
            source
                .starts_with("if flag:\n    if False:\n        removed\n        [99]\n    live\n")
        );
    }

    #[test]
    fn distinguishes_dotted_import_bindings() {
        let mut instructions = named_instructions(&[
            (Op::LOAD_CONST, None, None),
            (Op::LOAD_CONST, None, None),
            (Op::IMPORT_NAME, Some("alpha.beta.gamma"), None),
            (Op::STORE_NAME, Some("alpha"), None),
            (Op::LOAD_CONST, None, None),
            (Op::LOAD_CONST, None, None),
            (Op::IMPORT_NAME, Some("alpha.beta.gamma"), None),
            (Op::IMPORT_FROM, Some("beta"), None),
            (Op::LEGACY_ROT_TWO, None, None),
            (Op::POP_TOP, None, None),
            (Op::IMPORT_FROM, Some("gamma"), None),
            (Op::STORE_NAME, Some("alpha"), None),
            (Op::POP_TOP, None, None),
            (Op::RETURN_CONST, None, None),
        ]);
        instructions[0].arg_val = Some(Value::Integer(0));
        instructions[4].arg_val = Some(Value::Integer(0));
        let code = code(instructions);
        let statements = StructuralDecompiler::new(&code).decompile().unwrap();
        assert_eq!(
            PythonEmitter::emit(&statements).unwrap(),
            "import alpha.beta.gamma\nimport alpha.beta.gamma as alpha\n"
        );
    }

    #[test]
    fn rejects_invalid_import_levels_during_ast_construction() {
        for level in [-1, 65, 2_147_483_647] {
            let mut instructions = named_instructions(&[
                (Op::LOAD_CONST, None, None),
                (Op::LOAD_CONST, None, None),
                (Op::IMPORT_NAME, Some("pkg"), None),
                (Op::IMPORT_FROM, Some("item"), None),
                (Op::STORE_NAME, Some("item"), None),
                (Op::POP_TOP, None, None),
            ]);
            instructions[0].arg_val = Some(Value::Integer(level));
            instructions[1].arg_val =
                Some(Value::Tuple(vec![Some(Value::String("item".to_owned()))]));
            let code = code(instructions);
            let error: FailFastException =
                StructuralDecompiler::new(&code).decompile().unwrap_err();
            assert!(
                error
                    .to_string()
                    .contains(&format!("invalid relative import level {level}")),
                "{error}"
            );
        }
    }

    #[test]
    fn rejects_invalid_module_and_wildcard_operands_during_ast_construction() {
        let cases = [
            ("pkg..sub", vec!["*"], "invalid Python module name"),
            ("pkg", vec!["*", "name"], "invalid wildcard import"),
        ];
        for (module, from_list, diagnostic) in cases {
            let mut instructions = named_instructions(&[
                (Op::LOAD_CONST, None, None),
                (Op::LOAD_CONST, None, None),
                (Op::IMPORT_NAME, Some(module), None),
                (Op::IMPORT_STAR, None, None),
            ]);
            instructions[0].arg_val = Some(Value::Integer(0));
            instructions[1].arg_val = Some(Value::Tuple(
                from_list
                    .into_iter()
                    .map(|item| Some(Value::String(item.to_owned())))
                    .collect(),
            ));
            let code = code(instructions);
            let error: FailFastException =
                StructuralDecompiler::new(&code).decompile().unwrap_err();
            assert!(error.to_string().contains(diagnostic), "{error}");
        }
    }

    #[test]
    fn validates_decoded_attribute_and_empty_load_names() {
        for (opcode, operand, repr) in [
            (Op::LOAD_ATTR, Some("name + NULL|self"), "name + NULL|self"),
            (Op::LOAD_ATTR, Some("name;label"), "name"),
            (Op::LOAD_NAME, Some(""), "name"),
            (Op::LOAD_NAME, None, "name"),
        ] {
            let mut instructions = named_instructions(&[
                (Op::LOAD_NAME, Some("receiver"), None),
                (opcode, operand, None),
                (Op::POP_TOP, None, None),
                (Op::RETURN_CONST, None, None),
            ]);
            instructions[1].arg_repr = Some(repr.to_owned());
            let code = code(instructions);
            let statements = StructuralDecompiler::new(&code).decompile().unwrap();
            let error: FailFastException = PythonEmitter::emit(&statements).unwrap_err();
            assert!(
                error.to_string().contains("invalid Python identifier"),
                "{error}"
            );
        }
    }

    #[test]
    fn preserves_literal_keys_and_unpacking_order_in_calls() {
        let mut instructions = named_instructions(&[
            (Op::LOAD_NAME, Some("invoke"), None),
            (Op::BUILD_TUPLE, None, None),
            (Op::BUILD_MAP, None, None),
            (Op::LOAD_NAME, Some("first"), None),
            (Op::DICT_MERGE, None, None),
            (Op::LOAD_CONST, Some("class;label\n"), None),
            (Op::LOAD_NAME, Some("value"), None),
            (Op::BUILD_MAP, None, None),
            (Op::DICT_MERGE, None, None),
            (Op::CALL_FUNCTION_EX, None, None),
            (Op::POP_TOP, None, None),
        ]);
        instructions[7].op_arg = Some(1);
        let code = code(instructions);
        let statements = StructuralDecompiler::new(&code).decompile().unwrap();
        assert_eq!(
            PythonEmitter::emit(&statements).unwrap(),
            "invoke(**first, **{\"class;label\\n\": value})\n"
        );
    }

    #[test]
    fn distinguishes_empty_positional_splats_from_implicit_empty_tuples() {
        let mut code = code(named_instructions(&[
            (Op::LOAD_NAME, Some("invoke"), None),
            (Op::LOAD_CONST, None, None),
            (Op::LOAD_CONST, Some("named"), None),
            (Op::LOAD_CONST, None, None),
            (Op::BUILD_MAP, None, None),
            (Op::LOAD_NAME, Some("extra"), None),
            (Op::DICT_MERGE, None, None),
            (Op::CALL_FUNCTION_EX, None, None),
            (Op::POP_TOP, None, None),
            (Op::LOAD_NAME, Some("invoke"), None),
            (Op::LOAD_CONST, None, None),
            (Op::LOAD_CONST, Some("explicit"), None),
            (Op::LOAD_CONST, None, None),
            (Op::BUILD_MAP, None, None),
            (Op::CALL_FUNCTION_EX, None, None),
            (Op::POP_TOP, None, None),
        ]));
        code.python_version = "3.10.0".to_owned();
        code.constants = vec![
            Some(Value::String("named".to_owned())),
            Some(Value::Integer(1)),
            Some(Value::Tuple(vec![])),
            Some(Value::String("explicit".to_owned())),
            Some(Value::Integer(2)),
        ];
        for (position, slot) in [(1, 2), (2, 0), (3, 1), (10, 2), (11, 3), (12, 4)] {
            code.instructions[position].op_arg = Some(i32::try_from(slot).unwrap());
            code.instructions[position].arg_val = code.constants[slot].clone();
        }
        for position in [4, 6, 7, 13, 14] {
            code.instructions[position].op_arg = Some(1);
        }
        let statements = StructuralDecompiler::new(&code).decompile().unwrap();
        assert_eq!(
            PythonEmitter::emit(&statements).unwrap(),
            "invoke(named=1, **extra)\ninvoke(*(), explicit=2)\n"
        );
    }

    #[test]
    fn validates_unused_parameter_names_from_the_local_name_table() {
        let mut child = code(vec![instruction(0, Op::RETURN_CONST, None)]);
        child.name = "function".to_owned();
        child.qual_name = child.name.clone();
        child.arg_count = 1;
        child.var_names.push("arg, label".to_owned());
        let mut instructions = named_instructions(&[
            (Op::LOAD_CONST, None, None),
            (Op::MAKE_FUNCTION, None, None),
            (Op::STORE_NAME, Some("function"), None),
            (Op::RETURN_CONST, None, None),
        ]);
        instructions[0].arg_val = Some(Value::Code(Arc::new(child)));
        let code = code(instructions);
        let statements = StructuralDecompiler::new(&code).decompile().unwrap();
        let error: FailFastException = PythonEmitter::emit(&statements).unwrap_err();
        assert!(
            error.to_string().contains("invalid Python identifier"),
            "{error}"
        );
    }

    #[test]
    fn rejects_folded_list_expansion_over_the_ast_budget() {
        let mut instructions = named_instructions(&[
            (Op::BUILD_LIST, None, None),
            (Op::LOAD_CONST, None, None),
            (Op::LIST_EXTEND, None, None),
            (Op::STORE_NAME, Some("items"), None),
        ]);
        let count = MAX_AST_BYTES / (size_of::<Expr>() + size_of::<Option<Value>>()) + 1;
        instructions[1].arg_val = Some(Value::Tuple(vec![Some(Value::Integer(0)); count]));
        let code = code(instructions);
        let Err(error) = StructuralDecompiler::new(&code).decompile() else {
            panic!("folded list expansion exceeded the construction budget");
        };
        assert!(error.to_string().contains("construction budget"), "{error}");
    }

    #[test]
    fn preserves_unpacking_into_call_receivers() {
        let mut instructions = named_instructions(&[
            (Op::LOAD_NAME, Some("produce"), None),
            (Op::CALL, None, None),
            (Op::UNPACK_SEQUENCE, None, None),
            (Op::LOAD_NAME, Some("receiver"), None),
            (Op::NOP, None, None),
            (Op::CALL, None, None),
            (Op::STORE_ATTR, Some("a"), None),
            (Op::LOAD_NAME, Some("receiver"), None),
            (Op::NOP, None, None),
            (Op::CALL, None, None),
            (Op::STORE_ATTR, Some("b"), None),
            (Op::RETURN_CONST, None, None),
        ]);
        instructions[2].op_arg = Some(2);
        let code = code(instructions);
        let statements = StructuralDecompiler::new(&code)
            .decompile()
            .expect("unpacking");
        let source = PythonEmitter::emit(&statements).expect("source");
        assert!(source.contains("receiver().a, receiver().b"));
        assert_eq!(source.matches("produce()").count(), 1);
    }

    #[test]
    fn restores_retained_literal_order_and_folded_set_size() {
        let omega = Some(Value::String("omega".to_owned()));
        let alpha = Some(Value::String("alpha".to_owned()));
        let folded = Some(Value::FrozenSet(FrozenSetValue {
            items: vec![alpha.clone(), omega.clone()],
        }));
        let mut instructions = named_instructions(&[
            (Op::LOAD_NAME, Some("value"), None),
            (Op::LOAD_CONST, None, None),
            (Op::CONTAINS_OP, None, None),
            (Op::STORE_NAME, Some("included"), None),
            (Op::BUILD_SET, None, None),
            (Op::LOAD_CONST, None, None),
            (Op::SET_UPDATE, None, None),
            (Op::STORE_NAME, Some("values"), None),
            (Op::LOAD_CONST, None, None),
            (Op::STORE_NAME, Some("label"), None),
            (Op::RETURN_CONST, None, None),
        ]);
        for index in [1, 5] {
            instructions[index].op_arg = Some(2);
            instructions[index].arg_val = folded.clone();
        }
        instructions[2].op_arg = Some(0);
        instructions[4].op_arg = Some(0);
        instructions[6].op_arg = Some(1);
        instructions[8].op_arg = Some(1);
        instructions[8].arg_val = alpha.clone();
        let mut code = code(instructions);
        code.constants = vec![omega, alpha, folded, None];
        let statements = StructuralDecompiler::new(&code).decompile().expect("sets");
        assert_eq!(
            PythonEmitter::emit(&statements).expect("source"),
            "included = value in {\"omega\", \"alpha\"}\nvalues = {\"omega\", \"alpha\", \"omega\"}\nlabel = \"alpha\"\n"
        );
    }

    #[test]
    fn resolves_expanded_offsets_to_first_instruction() {
        let code = code(vec![
            instruction(0, Op::JUMP_FORWARD, Some(8)),
            instruction(8, Op::LOAD_CONST, None),
            instruction(8, Op::POP_TOP, None),
        ]);
        let mut decoder = StructuralDecompiler::new(&code);
        assert_eq!(decoder.target(0), Some(1));
        let statements = decoder.decompile().expect("valid normalized instructions");
        assert!(matches!(statements.as_slice(), [Stmt::ExprStmt { .. }]));
    }

    #[test]
    fn restores_one_return_after_multiple_exception_paths() {
        let mut code = code(named_instructions(&[
            (Op::LOAD_GLOBAL, Some("g"), None),
            (Op::POP_TOP, None, None),
            (Op::LOAD_FAST, Some("x"), None),
            (Op::RETURN_VALUE, None, None),
            (Op::PUSH_EXC_INFO, None, None),
            (Op::LOAD_GLOBAL, Some("ValueError"), None),
            (Op::CHECK_EXC_MATCH, None, None),
            (Op::POP_JUMP_IF_FALSE, None, Some(24)),
            (Op::POP_TOP, None, None),
            (Op::POP_EXCEPT, None, None),
            (Op::LOAD_FAST, Some("x"), None),
            (Op::RETURN_VALUE, None, None),
            (Op::LOAD_GLOBAL, Some("TypeError"), None),
            (Op::CHECK_EXC_MATCH, None, None),
            (Op::POP_JUMP_IF_FALSE, None, Some(40)),
            (Op::POP_TOP, None, None),
            (Op::POP_EXCEPT, None, None),
            (Op::LOAD_FAST, Some("x"), None),
            (Op::RETURN_VALUE, None, None),
            (Op::NOP, None, None),
            (Op::RERAISE, None, None),
        ]));
        code.name = String::from("f");
        code.flags = 0x03;
        code.exception_table.push(ExceptionTableEntry {
            start: 0,
            end: 4,
            target: 8,
            depth: 0,
            last_i: false,
        });
        let statements = StructuralDecompiler::new(&code)
            .decompile()
            .expect("duplicated exception continuations");
        let [
            Stmt::TryStmt {
                handlers,
                else_body,
                ..
            },
            Stmt::ReturnStmt {
                value: Some(value), ..
            },
        ] = statements.as_slice()
        else {
            panic!("expected one return after the try: {statements:?}");
        };
        assert_eq!(handlers.len(), 2);
        assert!(handlers.iter().all(|clause| clause.body.is_empty()));
        assert!(else_body.is_empty());
        assert!(matches!(value.as_ref(), Expr::NameExpr { name } if name == "x"));
    }

    #[test]
    fn reconstructs_out_of_line_nested_handlers() {
        let mut code = code(named_instructions(&[
            (Op::NOP, None, None),
            (Op::NOP, None, None),
            (Op::LOAD_NAME, Some("work"), None),
            (Op::STORE_NAME, Some("result"), None),
            (Op::LOAD_NAME, Some("success"), None),
            (Op::STORE_NAME, Some("result"), None),
            (Op::NOP, None, None),
            // The outer else ends with a conditional expression discarded on both paths.
            (Op::LOAD_NAME, Some("result"), None),
            (Op::POP_JUMP_IF_NONE, None, Some(24)),
            (Op::LOAD_NAME, Some("useful"), None),
            (Op::POP_TOP, None, None),
            (Op::JUMP_FORWARD, None, Some(28)),
            (Op::LOAD_CONST, None, None),
            (Op::POP_TOP, None, None),
            (Op::LOAD_CONST, None, None),
            (Op::RETURN_VALUE, None, None),
            // Inner except and its finally.
            (Op::PUSH_EXC_INFO, None, None),
            (Op::LOAD_NAME, Some("A"), None),
            (Op::CHECK_EXC_MATCH, None, None),
            (Op::POP_JUMP_IF_FALSE, None, Some(50)),
            (Op::POP_TOP, None, None),
            (Op::LOAD_NAME, Some("fallback"), None),
            (Op::STORE_NAME, Some("result"), None),
            (Op::POP_EXCEPT, None, None),
            (Op::JUMP_BACKWARD_NO_INTERRUPT, None, Some(12)),
            (Op::RERAISE, None, None),
            (Op::COPY, None, None),
            (Op::POP_EXCEPT, None, None),
            (Op::RERAISE, None, None),
            (Op::PUSH_EXC_INFO, None, None),
            (Op::RERAISE, None, None),
            (Op::COPY, None, None),
            (Op::POP_EXCEPT, None, None),
            (Op::RERAISE, None, None),
            // Outer except and its finally.
            (Op::PUSH_EXC_INFO, None, None),
            (Op::LOAD_NAME, Some("B"), None),
            (Op::CHECK_EXC_MATCH, None, None),
            (Op::POP_JUMP_IF_FALSE, None, Some(86)),
            (Op::POP_TOP, None, None),
            (Op::LOAD_NAME, Some("other"), None),
            (Op::STORE_NAME, Some("result"), None),
            (Op::POP_EXCEPT, None, None),
            (Op::JUMP_BACKWARD_NO_INTERRUPT, None, Some(28)),
            (Op::RERAISE, None, None),
            (Op::COPY, None, None),
            (Op::POP_EXCEPT, None, None),
            (Op::RERAISE, None, None),
            (Op::PUSH_EXC_INFO, None, None),
            (Op::RERAISE, None, None),
            (Op::COPY, None, None),
            (Op::POP_EXCEPT, None, None),
            (Op::RERAISE, None, None),
        ]));
        code.exception_table = [
            (4, 8, 32, false),
            (8, 12, 58, false),
            (14, 28, 94, false),
            (32, 46, 52, true),
            (46, 50, 58, false),
            (50, 52, 52, true),
            (52, 58, 58, false),
            (58, 62, 62, true),
            (62, 68, 68, false),
            (68, 82, 88, true),
            (82, 86, 94, false),
            (86, 88, 88, true),
            (88, 94, 94, false),
            (94, 98, 98, true),
        ]
        .into_iter()
        .map(|(start, end, target, last_i)| ExceptionTableEntry {
            start,
            end,
            target,
            depth: i32::from(last_i),
            last_i,
        })
        .collect();
        let expected = concat!(
            "try:\n",
            "    try:\n",
            "        result = work\n",
            "    except A:\n",
            "        result = fallback\n",
            "    else:\n",
            "        result = success\n",
            "    finally:\n",
            "        pass\n",
            "except B:\n",
            "    result = other\n",
            "else:\n",
            "    useful if result is not None else None\n",
            "finally:\n",
            "    pass\n",
        );
        let check_source = |code: &PythonCodeObject| {
            let statements = StructuralDecompiler::new(code)
                .decompile()
                .expect("nested exception regions");
            let source = PythonEmitter::emit(&statements).expect("valid Python source");
            assert_eq!(source, expected);
        };
        check_source(&code);

        // CPython 3.12 shares the discard and can duplicate the implicit module return.
        code.python_version = String::from("3.12.0");
        for ins in &mut code.instructions {
            *ins = match ins.offset {
                20 | 30 => instruction(ins.offset, Op::NOP, None),
                22 => instruction(ins.offset, Op::JUMP_FORWARD, Some(26)),
                28 | 84 => instruction(ins.offset, Op::RETURN_CONST, None),
                _ => continue,
            };
        }
        check_source(&code);
    }

    #[test]
    fn retains_short_circuit_lambda_match_guard_and_following_nop() {
        let mut lambda = code(named_instructions(&[
            (Op::LOAD_NAME, Some("flag"), None),
            (Op::RETURN_VALUE, None, None),
        ]));
        lambda.name = String::from("<lambda>");
        let mut code = code(named_instructions(&[
            (Op::LOAD_NAME, Some("enabled"), None),
            (Op::POP_JUMP_IF_TRUE, None, Some(18)),
            (Op::NOT_TAKEN, None, None),
            (Op::LOAD_CONST, None, None),
            (Op::MAKE_FUNCTION, None, None),
            (Op::PUSH_NULL, None, None),
            (Op::CALL, None, None),
            (Op::POP_JUMP_IF_FALSE, None, Some(24)),
            (Op::NOT_TAKEN, None, None),
            (Op::NOP, None, None),
            (Op::LOAD_CONST, None, None),
            (Op::POP_TOP, None, None),
            (Op::NOP, None, None),
        ]));
        code.instructions[3].arg_val = Some(Value::Code(Arc::new(lambda)));
        code.instructions[6].op_arg = Some(0);
        let (guard, body, fail) = StructuralDecompiler::new(&code)
            .try_match_guard(0, 11, 12..=12, false)
            .expect("lambda match guard");
        assert_eq!(
            PythonEmitter::emit_expr(&guard).expect("valid Python expression"),
            "enabled or (lambda: flag)()",
        );
        assert_eq!((body, fail), (9, 12));
    }

    #[test]
    fn chained_comparison_in_match_guard_skips_its_failure_cleanup() {
        let mut code = code(named_instructions(&[
            (Op::LOAD_CONST, None, None),
            (Op::LOAD_NAME, Some("length"), None),
            (Op::SWAP, None, None),
            (Op::COPY, None, None),
            (Op::COMPARE_OP, Some("<"), None),
            (Op::POP_JUMP_IF_FALSE, None, Some(24)),
            (Op::NOT_TAKEN, None, None),
            (Op::LOAD_CONST, None, None),
            (Op::COMPARE_OP, Some("<"), None),
            (Op::POP_JUMP_IF_FALSE, None, Some(32)),
            (Op::NOT_TAKEN, None, None),
            (Op::JUMP_FORWARD, None, Some(28)),
            (Op::POP_TOP, None, None),
            (Op::JUMP_FORWARD, None, Some(32)),
            (Op::NOP, None, None),
            (Op::RETURN_CONST, None, None),
            (Op::NOP, None, None),
        ]));
        code.instructions[0].arg_val = Some(Value::Long(0));
        code.instructions[7].arg_val = Some(Value::Long(10));
        code.instructions[2].op_arg = Some(2);
        code.instructions[3].op_arg = Some(2);
        let (guard, body, fail) = StructuralDecompiler::new(&code)
            .try_match_guard(0, 16, 16..=16, false)
            .expect("chained comparison in case guard");
        assert_eq!(
            PythonEmitter::emit_expr(&guard).expect("valid Python expression"),
            "0 < length < 10",
        );
        assert_eq!((body, fail), (14, 16));
    }

    #[test]
    fn conditional_lambda_keeps_method_calls_in_their_respective_arms() {
        let mut code = code(named_instructions(&[
            (Op::LOAD_FAST, Some("flag"), None),
            (Op::POP_JUMP_IF_FALSE, None, Some(14)),
            (Op::NOT_TAKEN, None, None),
            (Op::LOAD_FAST, Some("text"), None),
            (Op::LOAD_ATTR, Some("strip"), None),
            (Op::CALL, None, None),
            (Op::RETURN_VALUE, None, None),
            (Op::LOAD_FAST, Some("text"), None),
            (Op::LOAD_ATTR, Some("title"), None),
            (Op::CALL, None, None),
            (Op::RETURN_VALUE, None, None),
        ]));
        code.instructions[4].arg_repr = Some("strip + NULL|self".to_owned());
        code.instructions[8].arg_repr = Some("title + NULL|self".to_owned());
        code.name = String::from("<lambda>");
        let statements = StructuralDecompiler::new(&code)
            .decompile()
            .expect("conditional lambda body");
        assert_eq!(
            PythonEmitter::emit(&statements).expect("valid Python source"),
            "return text.strip() if flag else text.title()\n",
        );
    }

    #[test]
    fn recovers_the_conditional_test_of_a_duplicated_lambda_return() {
        let mut code = code(named_instructions(&[
            (Op::LOAD_FAST, Some("flag"), None),
            (Op::POP_JUMP_IF_FALSE, None, Some(12)),
            (Op::LOAD_FAST, Some("left"), None),
            (Op::POP_JUMP_IF_FALSE, None, Some(20)),
            (Op::LOAD_FAST, Some("yes"), None),
            (Op::RETURN_VALUE, None, None),
            (Op::LOAD_FAST, Some("right"), None),
            (Op::POP_JUMP_IF_FALSE, None, Some(20)),
            (Op::LOAD_FAST, Some("yes"), None),
            (Op::RETURN_VALUE, None, None),
            (Op::LOAD_FAST, Some("no"), None),
            (Op::RETURN_VALUE, None, None),
        ]));
        code.name = String::from("<lambda>");
        let statements = StructuralDecompiler::new(&code)
            .decompile()
            .expect("conditional lambda body");
        assert_eq!(
            PythonEmitter::emit(&statements).expect("valid Python source"),
            "return yes if (left if flag else right) else no\n",
        );
    }

    #[test]
    fn recovers_the_conditional_test_of_a_shared_lambda_return() {
        let mut code = code(named_instructions(&[
            (Op::LOAD_FAST, Some("flag"), None),
            (Op::POP_JUMP_IF_FALSE, None, Some(10)),
            (Op::LOAD_FAST, Some("left"), None),
            (Op::POP_JUMP_IF_FALSE, None, Some(18)),
            (Op::JUMP_FORWARD, None, Some(14)),
            (Op::LOAD_FAST, Some("right"), None),
            (Op::POP_JUMP_IF_FALSE, None, Some(18)),
            (Op::LOAD_FAST, Some("yes"), None),
            (Op::JUMP_FORWARD, None, Some(20)),
            (Op::LOAD_FAST, Some("no"), None),
            (Op::RETURN_VALUE, None, None),
        ]));
        code.name = String::from("<lambda>");
        code.python_version = String::from("3.11.0");
        let statements = StructuralDecompiler::new(&code)
            .decompile()
            .expect("conditional lambda body");
        assert_eq!(
            PythonEmitter::emit(&statements).expect("valid Python source"),
            "return yes if (left if flag else right) else no\n",
        );
    }

    #[test]
    fn rejects_invalid_targets_and_unrecognized_cycles() {
        for (op, offset, message) in [
            (Op::JUMP_FORWARD, i32::MAX, "invalid jump target"),
            (Op::JUMP_BACKWARD, 0, "unrecognized back edge"),
        ] {
            let code = code(vec![instruction(0, op, Some(offset))]);
            let error = StructuralDecompiler::new(&code)
                .decompile()
                .expect_err("malformed control flow");
            assert!(error.to_string().contains(message));
        }
    }

    #[test]
    fn rejects_range_and_recursion_overflow() {
        let code = code(vec![]);
        let mut decoder = StructuralDecompiler::new(&code);
        let mut stack = SymbolicStack::default();
        assert!(decoder.decompile_range(0..usize::MAX, &mut stack).is_err());
        decoder.depth = MAX_DEPTH;
        let error = decoder
            .decompile_range(0..0, &mut stack)
            .expect_err("depth limit");
        assert!(error.to_string().contains("nesting"));
    }
}
