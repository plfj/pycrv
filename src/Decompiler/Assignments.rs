//! Assignment targets and import instruction sequences.

use super::instruction_execution::slice_expr;
use super::python_emitter::PythonEmitter;
use super::structural_decompiler::{
    MAX_DEPTH, Recognition, StructuralDecompiler, assignment, fail, is_store, name, operand_name,
    operand_text, starred, subscript,
};
use super::symbolic_stack::SymbolicStack;
use crate::ast::ast_budget::AstBudget;
use crate::ast::ast_nodes::{ExprNode as Expr, ImportAlias, StmtNode as Stmt, import_level};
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
                | Op::TO_BOOL
                | Op::KW_NAMES
                | Op::CALL
                | Op::LEGACY_CALL_FUNCTION_KW
                | Op::CALL_FUNCTION_EX
        )
    }

    fn parse_unpack_group(&mut self, start: usize, end: usize, depth: usize) -> Recognition<Expr> {
        let raw = self.arg(start).unwrap_or_default();
        let invalid_operand = || fail(format!("invalid unpack operand {raw}"));
        let arg = usize::try_from(raw).map_err(|_| invalid_operand())?;
        let (count, star) = if self.op(start) == Some(Op::UNPACK_EX) {
            let before = arg & 0xff;
            (before + (arg >> 8) + 1, Some(before))
        } else {
            (arg, None)
        };
        let mut position = start + 1;
        if count > end.saturating_sub(position) {
            return Err(invalid_operand());
        }
        let mut budget = AstBudget::new();
        budget.collection_items(count, size_of::<Expr>())?;
        let mut elements = Vec::new();
        let mut repeated = None;
        for i in 0..count {
            position = self.skip_ops(position, end, &[Op::EXTENDED_ARG]);
            let binding = if self.version >= (3, 13) && self.op(position) == Some(Op::POP_TOP) {
                // The optimizer replaces adjacent stores to the same fast local
                // with pops, retaining the final store and its operand.
                let variable = if let Some(variable) = repeated {
                    variable
                } else {
                    let store = self.skip_ops(position + 1, end, &[Op::POP_TOP, Op::EXTENDED_ARG]);
                    let Some(store) = self.instrs.get(store).filter(|ins| {
                        store < end && ins.op_code == Op::STORE_FAST && !ins.is_jump_target
                    }) else {
                        return Ok(None);
                    };
                    let variable = operand_name(store);
                    repeated = Some(variable);
                    variable
                };
                budget.collection_items(1, variable.len())?;
                Some((name(variable), position + 1))
            } else {
                repeated = None;
                self.parse_target(position, end, depth)?
            };
            let Some((target, next)) = binding else {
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
        if let Some(result) = self.try_rotated_assignment(index, end, stack)? {
            return Ok(Some(result));
        }
        if stack.count() > 0 && matches!(self.op(index), Some(Op::UNPACK_SEQUENCE | Op::UNPACK_EX))
        {
            if let Some((target, next)) = self.parse_unpack_group(index, end, 0)? {
                return Ok(Some((assignment(vec![target], stack.pop()?), next)));
            }
        }
        if stack.count() >= 2 && self.op(index).is_some_and(is_store) {
            let stores = self
                .instrs
                .iter()
                .take(end)
                .skip(index)
                .take_while(|ins| is_store(ins.op_code))
                .take(stack.count() + 1)
                .count();
            if (2..=stack.count()).contains(&stores) {
                let next = index + stores;
                let mut budget = AstBudget::new();
                let mut elements = Vec::new();
                let targets = self
                    .instrs
                    .get(index..next)
                    .ok_or_else(|| fail("assignment targets out of bounds"))?;
                for ins in targets.iter().rev() {
                    let target = operand_name(ins);
                    budget.collection_items(1, size_of::<Expr>() + target.len())?;
                    elements.push(name(target));
                }
                let count =
                    i32::try_from(stores).map_err(|_| fail("assignment operand count overflow"))?;
                let values = stack.pop_count(count)?;
                return Ok(Some((
                    assignment(
                        vec![Expr::TupleExpr { elements }],
                        Expr::TupleExpr { elements: values },
                    ),
                    next,
                )));
            }
        }
        Ok(None)
    }

    fn try_rotated_assignment(
        &mut self,
        index: usize,
        end: usize,
        stack: &mut SymbolicStack,
    ) -> Recognition<Stmt> {
        // The peephole optimizer reverses the values for left-to-right stores
        // when the tuple on the right has two or three items.
        let (count, mut cursor) = match (self.op(index), self.arg(index)) {
            (Some(Op::LEGACY_ROT_TWO | Op::SWAP), None | Some(2)) => (2, index + 1),
            (Some(Op::LEGACY_ROT_THREE), None)
                if self.op(index + 1) == Some(Op::LEGACY_ROT_TWO) =>
            {
                (3, index + 2)
            }
            (Some(Op::SWAP), Some(3)) => (3, index + 1),
            _ => return Ok(None),
        };
        if usize::try_from(count).map_or(true, |count| stack.count() < count) {
            return Ok(None);
        }
        let mut elements = Vec::new();
        for _ in 0..count {
            let Some((target, next)) = self.parse_target(cursor, end, 0)? else {
                return Ok(None);
            };
            elements.push(target);
            cursor = next;
        }
        if self
            .instrs
            .get(index + 1..cursor)
            .is_none_or(|instructions| instructions.iter().any(|ins| ins.is_jump_target))
        {
            return Ok(None);
        }
        let values = stack.pop_count(count)?;
        Ok(Some((
            assignment(
                vec![Expr::TupleExpr { elements }],
                Expr::TupleExpr { elements: values },
            ),
            cursor,
        )))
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

    pub(super) fn walrus_copy(&self, index: usize, end: usize) -> bool {
        index + 1 < end
            && (self.is_copy_top(index) || self.op(index) == Some(Op::LEGACY_DUP_TOP))
            && self.op(index + 1).is_some_and(is_store)
    }

    pub(super) fn try_walrus(
        &self,
        index: usize,
        end: usize,
        stack: &mut SymbolicStack,
    ) -> Recognition<Expr> {
        if stack.count() == 0
            || !self.walrus_copy(index, end)
            || index.checked_sub(1).is_some_and(|prev| {
                matches!(
                    self.op(prev),
                    Some(Op::CALL_INTRINSIC_1 | Op::CALL_INTRINSIC_2)
                )
            })
        {
            return Ok(None);
        }
        let variable = operand_text(self.instruction(index + 1)?);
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

    pub(super) fn try_import(&self, index: usize, end: usize) -> Recognition<Stmt> {
        let level = self.skip_ops(index, end, &[Op::EXTENDED_ARG]);
        if self.op(level) != Some(Op::LOAD_CONST) || level >= end {
            return Ok(None);
        }
        let from = self.skip_ops(level + 1, end, &[Op::EXTENDED_ARG]);
        let import = self.skip_ops(from + 1, end, &[Op::EXTENDED_ARG]);
        if import >= end
            || self.op(from) != Some(Op::LOAD_CONST)
            || self.op(import) != Some(Op::IMPORT_NAME)
        {
            return Ok(None);
        }
        let level = import_level(match self.instruction(level)?.arg_val.as_ref() {
            Some(Value::Integer(value)) => i64::from(*value),
            Some(Value::Long(value)) => *value,
            _ => return Err(fail("invalid relative import level; expected an integer")),
        })?;
        let import_name = self.instruction(import)?;
        let module = match import_name.arg_val.as_ref() {
            Some(Value::String(module)) => module.as_str(),
            _ => return Err(fail("invalid import module; expected a string")),
        };
        if level == 0 || !module.is_empty() {
            PythonEmitter::guard_dotted_name(module)?;
        }
        let mut budget = AstBudget::new();
        budget.collection_items(
            1,
            size_of::<Stmt>() + size_of::<ImportAlias>() + module.len(),
        )?;
        let from_list = match self.instruction(from)?.arg_val.as_ref() {
            Some(Value::Tuple(names)) if !names.is_empty() => Some(names.as_slice()),
            None => None,
            _ => return Err(fail("invalid import from-list; expected a nonempty tuple")),
        };
        let mut cur = self.skip_ops(import + 1, end, &[Op::EXTENDED_ARG]);
        if cur >= end {
            return Ok(None);
        }
        let star_end = if self.op(cur) == Some(Op::IMPORT_STAR) {
            Some(cur + 1)
        } else if cur + 1 < end
            && self.op(cur) == Some(Op::CALL_INTRINSIC_1)
            && self.arg(cur) == Some(2)
            && self.op(cur + 1) == Some(Op::POP_TOP)
        {
            Some(cur + 2)
        } else {
            None
        };
        if let Some(next) = star_end {
            if !matches!(from_list, Some([Some(Value::String(star))]) if star == "*") {
                return Err(fail("invalid wildcard import"));
            }
            return Ok(Some((
                import_from(
                    module,
                    level,
                    vec![ImportAlias {
                        name: "*".to_owned(),
                        as_name: None,
                    }],
                ),
                next,
            )));
        }
        let Some(from_list) = from_list else {
            if level != 0 {
                return Err(fail("relative import requires a from-list"));
            }
            if self.op(cur).is_some_and(is_store) {
                let target = operand_name(self.instruction(cur)?);
                PythonEmitter::guard_identifier(target)?;
                let root = module.split_once('.').map_or(module, |(root, _)| root);
                let alias = (!self.import_name_matches(root, target)).then_some(target);
                budget.collection_items(1, alias.map_or(0, str::len))?;
                return Ok(Some((
                    import_statement(module, alias.map(str::to_owned)),
                    cur + 1,
                )));
            }
            return self.try_dotted_import(module, cur, end, &mut budget);
        };
        budget.collection_items(from_list.len(), size_of::<ImportAlias>())?;
        let mut names = Vec::new();
        for name in from_list {
            let Some(Value::String(name)) = name else {
                return Err(fail("invalid import name; expected a string"));
            };
            PythonEmitter::guard_identifier(name)?;
            if cur >= end || self.op(cur) != Some(Op::IMPORT_FROM) {
                return Err(fail("IMPORT_FROM does not match its from-list"));
            }
            let imported = operand_name(self.instruction(cur)?);
            PythonEmitter::guard_identifier(imported)?;
            if !self.import_name_matches(name, imported) {
                return Err(fail("IMPORT_FROM does not match its from-list"));
            }
            let store = self.skip_ops(cur + 1, end, &[Op::EXTENDED_ARG]);
            if store >= end || !self.op(store).is_some_and(is_store) {
                return Err(fail("IMPORT_FROM is missing its binding"));
            }
            let stored = operand_name(self.instruction(store)?);
            PythonEmitter::guard_identifier(stored)?;
            let alias = (stored != imported).then_some(stored);
            budget.collection_items(1, name.len() + alias.map_or(0, str::len))?;
            names.push(ImportAlias {
                as_name: alias.map(str::to_owned),
                name: name.clone(),
            });
            cur = self.skip_ops(store + 1, end, &[Op::EXTENDED_ARG]);
        }
        if cur >= end || self.op(cur) != Some(Op::POP_TOP) {
            return Err(fail("unterminated from-import"));
        }
        Ok(Some((import_from(module, level, names), cur + 1)))
    }

    fn import_name_matches(&self, name: &str, decoded: &str) -> bool {
        // The from-list retains the original spelling, while IMPORT_FROM and
        // an unaliased store apply the enclosing class's private-name mangling.
        name == decoded || self.unmangle_private(decoded) == Some(name)
    }

    fn try_dotted_import(
        &self,
        module: &str,
        mut index: usize,
        end: usize,
        budget: &mut AstBudget,
    ) -> Recognition<Stmt> {
        let mut attributes = module.split('.').skip(1).peekable();
        while let Some(attribute) = attributes.next() {
            if index >= end || self.op(index) != Some(Op::IMPORT_FROM) {
                return Ok(None);
            }
            let imported = operand_name(self.instruction(index)?);
            PythonEmitter::guard_identifier(imported)?;
            if imported != attribute {
                return Err(fail("IMPORT_FROM does not match its dotted module"));
            }
            index = self.skip_ops(index + 1, end, &[Op::EXTENDED_ARG]);
            if attributes.peek().is_none() {
                if index + 1 < end
                    && self.op(index).is_some_and(is_store)
                    && self.op(index + 1) == Some(Op::POP_TOP)
                {
                    let alias = operand_name(self.instruction(index)?);
                    PythonEmitter::guard_identifier(alias)?;
                    budget.collection_items(1, alias.len())?;
                    return Ok(Some((
                        import_statement(module, Some(alias.to_owned())),
                        index + 2,
                    )));
                }
                return Ok(None);
            }
            if index + 1 >= end
                || !(self.op(index) == Some(Op::LEGACY_ROT_TWO)
                    || (self.op(index) == Some(Op::SWAP) && self.arg(index) == Some(2)))
                || self.op(index + 1) != Some(Op::POP_TOP)
            {
                return Ok(None);
            }
            index = self.skip_ops(index + 2, end, &[Op::EXTENDED_ARG]);
        }
        Ok(None)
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
        module: (!module.is_empty()).then(|| module.to_owned()),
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
