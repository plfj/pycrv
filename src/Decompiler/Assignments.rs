//! Assignment targets and import instruction sequences.

use super::instruction_execution::slice_expr;
use super::structural_decompiler::{
    MAX_DEPTH, Recognition, StructuralDecompiler, assignment, fail, is_store, name, operand_text,
    starred, subscript,
};
use super::symbolic_stack::SymbolicStack;
use crate::ast::ast_nodes::{ExprNode as Expr, ImportAlias, StmtNode as Stmt};
use crate::model::op_codes::OpCodes as Op;
use crate::model::python_code_object::PythonValue as Value;

impl StructuralDecompiler<'_> {
    pub(super) fn parse_target(
        &mut self,
        index: usize,
        end: usize,
        depth: usize,
    ) -> Recognition<Expr> {
        if depth >= MAX_DEPTH {
            return Err(fail("assignment target nesting exceeds 64 levels"));
        }
        let start = self.skip_ops(index, end, &[Op::EXTENDED_ARG]);
        if start >= end {
            return Ok(None);
        }
        let ins = self.instruction(start)?;
        if is_store(ins.op_code) {
            return Ok(Some((name(operand_text(ins)), start + 1)));
        }
        if matches!(ins.op_code, Op::UNPACK_SEQUENCE | Op::UNPACK_EX) {
            return self.parse_unpack_group(start, end, depth + 1);
        }
        let keywords = self.active_kw_names.take();
        let result = self.parse_receiver_target(start, end);
        self.active_kw_names = keywords;
        result
    }

    fn parse_receiver_target(&mut self, start: usize, end: usize) -> Recognition<Expr> {
        let mut target_stack = SymbolicStack::default();
        let mut statements = Vec::new();
        for p in start..end {
            let cur = self.instruction(p)?;
            let target = match (cur.op_code, target_stack.count()) {
                (Op::STORE_ATTR, 1) => Expr::AttributeExpr {
                    target: Box::new(target_stack.pop()?),
                    attribute: operand_text(cur),
                },
                (Op::STORE_SUBSCR, 2) => {
                    let key = target_stack.pop()?;
                    subscript(target_stack.pop()?, key)
                }
                (Op::STORE_SLICE, 3) => {
                    let stop = target_stack.pop()?;
                    let start = target_stack.pop()?;
                    subscript(target_stack.pop()?, slice_expr(start, stop, None))
                }
                (op, _) if Self::target_expression_op(op) => {
                    if self
                        .execute_instruction(p, &mut target_stack, &mut statements)
                        .is_err()
                        || !statements.is_empty()
                    {
                        break;
                    }
                    continue;
                }
                _ => break,
            };
            return Ok(Some((target, p + 1)));
        }
        Ok(None)
    }

    fn target_expression_op(op: i32) -> bool {
        matches!(
            op,
            Op::EXTENDED_ARG
                | Op::NOP
                | Op::PUSH_NULL
                | Op::LOAD_CONST
                | Op::LOAD_FAST
                | Op::LOAD_FAST_CHECK
                | Op::LOAD_GLOBAL
                | Op::LOAD_NAME
                | Op::LOAD_DEREF
                | Op::LOAD_ATTR
                | Op::LOAD_SUPER_ATTR
                | Op::BINARY_SUBSCR
                | Op::BINARY_OP
                | Op::BINARY_SLICE
                | Op::BUILD_SLICE
                | Op::BUILD_TUPLE
                | Op::UNARY_NEGATIVE
                | Op::KW_NAMES
                | Op::CALL
                | Op::LEGACY_CALL_FUNCTION_KW
                | Op::CALL_FUNCTION_EX
        )
    }

    fn parse_unpack_group(&mut self, start: usize, end: usize, depth: usize) -> Recognition<Expr> {
        let arg = self.arg(start).unwrap_or_default();
        let (count, star) = if self.op(start) == Some(Op::UNPACK_EX) {
            let before = arg & 0xff;
            (before + (arg >> 8) + 1, Some(before))
        } else {
            (arg, None)
        };
        let mut position = start + 1;
        if arg < 0
            || usize::try_from(count).map_or(true, |count| count > end.saturating_sub(position))
        {
            return Err(fail(format!("invalid unpack operand {arg}")));
        }
        let mut elements = Vec::new();
        for i in 0..count {
            let Some((target, next)) = self.parse_target(position, end, depth)? else {
                return Ok(None);
            };
            elements.push(if Some(i) == star {
                starred(target)
            } else {
                target
            });
            position = next;
        }
        Ok(Some((Expr::TupleExpr { elements }, position)))
    }

    pub(super) fn try_unpack_assignment(
        &mut self,
        index: usize,
        end: usize,
        stack: &mut SymbolicStack,
    ) -> Recognition<Stmt> {
        if let Some(result) = self.try_swap_unpack_assignment(index, end)? {
            return Ok(Some(result));
        }
        if stack.count() > 0 && matches!(self.op(index), Some(Op::UNPACK_SEQUENCE | Op::UNPACK_EX))
        {
            if let Some((target, next)) = self.parse_unpack_group(index, end, 0)? {
                return Ok(Some((assignment(vec![target], stack.pop()?), next)));
            }
        }
        if stack.count() >= 2 && self.op(index).is_some_and(is_store) {
            let stores: Vec<_> = self
                .instrs
                .iter()
                .enumerate()
                .take(end)
                .skip(index)
                .take_while(|(_, ins)| is_store(ins.op_code))
                .collect();
            if stores.len() >= 2 && stores.len() <= stack.count() {
                let elements = stores
                    .iter()
                    .rev()
                    .map(|(_, ins)| name(operand_text(ins)))
                    .collect();
                let count = i32::try_from(stores.len())
                    .map_err(|_| fail("assignment operand count overflow"))?;
                let values = stack.pop_count(count)?;
                return Ok(Some((
                    assignment(
                        vec![Expr::TupleExpr { elements }],
                        Expr::TupleExpr { elements: values },
                    ),
                    index + stores.len(),
                )));
            }
        }
        Ok(None)
    }

    fn try_swap_unpack_assignment(&mut self, index: usize, end: usize) -> Recognition<Stmt> {
        if index + 4 >= end
            || self.op(index + 2) != Some(Op::SWAP)
            || self.arg(index + 2) != Some(2)
            || !self.op(index + 3).is_some_and(is_store)
            || !matches!(
                self.op(index + 4),
                Some(Op::UNPACK_SEQUENCE | Op::UNPACK_EX)
            )
        {
            return Ok(None);
        }
        let mut values = SymbolicStack::default();
        let mut statements = Vec::new();
        for i in index..index + 2 {
            if self
                .execute_instruction(i, &mut values, &mut statements)
                .is_err()
            {
                return Ok(None);
            }
        }
        if values.count() != 2 || !statements.is_empty() {
            return Ok(None);
        }
        let Some((first, _)) = self.parse_target(index + 3, end, 0)? else {
            return Ok(None);
        };
        let Some((second, next)) = self.parse_unpack_group(index + 4, end, 0)? else {
            return Ok(None);
        };
        let target = Expr::TupleExpr {
            elements: vec![first, second],
        };
        let value = Expr::TupleExpr {
            elements: values.pop_count(2)?,
        };
        Ok(Some((assignment(vec![target], value), next)))
    }

    pub(super) fn try_chained_assignment(
        &mut self,
        index: usize,
        end: usize,
        stack: &mut SymbolicStack,
    ) -> Recognition<Stmt> {
        if stack.count() == 0 {
            return Ok(None);
        }
        let legacy = self.op(index) == Some(Op::LEGACY_DUP_TOP);
        if !legacy && !self.is_copy_top(index) {
            return Ok(None);
        }
        let mut position = index;
        let mut targets = Vec::new();
        while position < end
            && (self.is_copy_top(position)
                || (legacy && self.op(position) == Some(Op::LEGACY_DUP_TOP)))
        {
            let Some((target, next)) = self.parse_target(position + 1, end, 0)? else {
                return Ok(None);
            };
            targets.push(target);
            position = next;
        }
        if let Some((target, next)) = self.parse_target(position, end, 0)? {
            targets.push(target);
            return Ok(Some((assignment(targets, stack.pop()?), next)));
        }
        Ok(None)
    }

    pub(super) fn is_copy_top(&self, index: usize) -> bool {
        self.op(index) == Some(Op::COPY) && self.arg(index) == Some(1)
    }

    pub(super) fn try_walrus(
        &self,
        index: usize,
        end: usize,
        stack: &mut SymbolicStack,
    ) -> Recognition<Expr> {
        if index + 1 >= end
            || stack.count() == 0
            || !(self.is_copy_top(index) || self.op(index) == Some(Op::LEGACY_DUP_TOP))
            || !self.op(index + 1).is_some_and(is_store)
            || index.checked_sub(1).is_some_and(|prev| {
                matches!(
                    self.op(prev),
                    Some(Op::CALL_INTRINSIC_1 | Op::CALL_INTRINSIC_2)
                )
            })
        {
            return Ok(None);
        }
        let text = operand_text(self.instruction(index + 1)?);
        let variable = text.strip_prefix("NULL + ").unwrap_or(&text);
        if variable == "__classcell__" {
            return Ok(None);
        }
        Ok(Some((
            Expr::NamedExpr {
                target: Box::new(name(variable)),
                value: Box::new(stack.pop()?),
            },
            index + 2,
        )))
    }

    pub(super) fn try_import(&self, index: usize, end: usize) -> Option<(Stmt, usize)> {
        let level = self.skip_ops(index, end, &[Op::EXTENDED_ARG]);
        if self.op(level) != Some(Op::LOAD_CONST) || level >= end {
            return None;
        }
        let from = self.skip_ops(level + 1, end, &[Op::EXTENDED_ARG]);
        let import = self.skip_ops(from + 1, end, &[Op::EXTENDED_ARG]);
        if import >= end
            || self.op(from) != Some(Op::LOAD_CONST)
            || self.op(import) != Some(Op::IMPORT_NAME)
        {
            return None;
        }
        let level = match self.instrs.get(level)?.arg_val.as_ref() {
            Some(Value::Integer(value)) => *value,
            Some(Value::Long(value)) => i32::try_from(*value).ok()?,
            _ => 0,
        };
        let import_name = self.instrs.get(import)?;
        let module = import_name
            .arg_val
            .as_ref()
            .map_or_else(|| operand_text(import_name), ToString::to_string);
        let module = module.strip_suffix(" + eager").unwrap_or(&module);
        let from_list = self.instrs.get(from)?.arg_val.as_ref();
        let mut cur = self.skip_ops(import + 1, end, &[Op::EXTENDED_ARG]);
        if cur >= end {
            return None;
        }
        if cur + 1 < end
            && self.op(cur) == Some(Op::CALL_INTRINSIC_1)
            && self.arg(cur) == Some(2)
            && self.op(cur + 1) == Some(Op::POP_TOP)
        {
            return Some((
                import_from(
                    module,
                    level,
                    vec![ImportAlias {
                        name: "*".to_owned(),
                        as_name: None,
                    }],
                ),
                cur + 2,
            ));
        }
        if from_list.is_none() {
            if self.op(cur).is_some_and(is_store) {
                let target = operand_text(self.instrs.get(cur)?);
                let root = module.split('.').next()?;
                return Some((
                    import_statement(module, (target != root).then_some(target)),
                    cur + 1,
                ));
            }
            return self.try_dotted_import(module, cur, end);
        }
        let mut names = Vec::new();
        while cur + 1 < end
            && self.op(cur) == Some(Op::IMPORT_FROM)
            && self.op(cur + 1).is_some_and(is_store)
        {
            let name = operand_text(self.instrs.get(cur)?);
            let stored = operand_text(self.instrs.get(cur + 1)?);
            names.push(ImportAlias {
                as_name: (stored != name).then_some(stored),
                name,
            });
            cur = self.skip_ops(cur + 2, end, &[Op::EXTENDED_ARG]);
        }
        (cur < end && self.op(cur) == Some(Op::POP_TOP))
            .then(|| (import_from(module, level, names), cur + 1))
    }

    fn try_dotted_import(
        &self,
        module: &str,
        mut index: usize,
        end: usize,
    ) -> Option<(Stmt, usize)> {
        let mut attributes = module.split('.').skip(1).peekable();
        while let Some(attribute) = attributes.next() {
            let ins = self.instrs.get(index)?;
            if index >= end || ins.op_code != Op::IMPORT_FROM || operand_text(ins) != attribute {
                return None;
            }
            index = self.skip_ops(index + 1, end, &[Op::EXTENDED_ARG]);
            if attributes.peek().is_none() {
                return (index + 1 < end
                    && self.op(index).is_some_and(is_store)
                    && self.op(index + 1) == Some(Op::POP_TOP))
                .then(|| {
                    (
                        import_statement(module, self.instrs.get(index).map(operand_text)),
                        index + 2,
                    )
                });
            }
            if index + 1 >= end
                || !(self.op(index) == Some(Op::LEGACY_ROT_TWO)
                    || (self.op(index) == Some(Op::SWAP) && self.arg(index) == Some(2)))
                || self.op(index + 1) != Some(Op::POP_TOP)
            {
                return None;
            }
            index = self.skip_ops(index + 2, end, &[Op::EXTENDED_ARG]);
        }
        None
    }
}

fn import_statement(module: &str, as_name: Option<String>) -> Stmt {
    Stmt::ImportStmt {
        names: vec![ImportAlias {
            name: module.to_owned(),
            as_name,
        }],
    }
}

fn import_from(module: &str, level: i32, names: Vec<ImportAlias>) -> Stmt {
    Stmt::ImportFromStmt {
        module: Some(module.to_owned()),
        names,
        level,
    }
}

pub(super) fn store_statement(target: Expr, value: Expr) -> Stmt {
    match value {
        Expr::BinaryExpr { op, right, .. } if op.ends_with('=') => Stmt::AugAssignStmt {
            target: Box::new(target),
            op,
            value: right,
        },
        value => assignment(vec![target], value),
    }
}
