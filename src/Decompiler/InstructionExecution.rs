//! The symbolic effects of individual instructions.

use super::assignments::store_statement;
use super::patterns::MAX_PATTERN_ITEMS;
use super::python_emitter::PythonEmitter;
use super::structural_decompiler::{
    DecodeResult, PLACEHOLDER, StructuralDecompiler, assignment, call_operand, constant, fail,
    is_none, name, operand_name, operand_text, return_stmt, starred, subscript,
};
use super::symbolic_stack::SymbolicStack;
use crate::ast::ast_budget::AstBudget;
use crate::ast::ast_nodes::{ExprNode as Expr, ExpressionSource, StmtNode as Stmt};
use crate::core::py_bridge::PyBridge;
use crate::model::fail_fast_exception::FailFastException;
use crate::model::frozen_set_value::FrozenSetValue;
use crate::model::op_codes::OpCodes as Op;
use crate::model::python_code_object::PythonValue as Value;
use crate::model::python_instruction::PythonInstruction as Instruction;

impl StructuralDecompiler<'_> {
    pub(super) fn execute_instruction(
        &mut self,
        index: usize,
        stack: &mut SymbolicStack,
        statements: &mut Vec<Stmt>,
    ) -> DecodeResult<()> {
        let ins = self.instruction(index)?;
        match ins.op_code {
            Op::STORE_NAME
            | Op::STORE_FAST
            | Op::STORE_GLOBAL
            | Op::STORE_DEREF
            | Op::STORE_SUBSCR
            | Op::STORE_ATTR
            | Op::STORE_SLICE
            | Op::DELETE_NAME
            | Op::DELETE_FAST
            | Op::DELETE_GLOBAL
            | Op::DELETE_DEREF
            | Op::DELETE_SUBSCR
            | Op::DELETE_ATTR => {
                self.execute_assignment(index, ins, stack, statements)?;
            }
            Op::PUSH_NULL
            | Op::LOAD_CONST
            | Op::LOAD_ASSERTION_ERROR
            | Op::LOAD_LOCALS
            | Op::LOAD_FROM_DICT_OR_DEREF
            | Op::LOAD_FROM_DICT_OR_GLOBALS
            | Op::LOAD_NAME
            | Op::LOAD_FAST
            | Op::LOAD_FAST_CHECK
            | Op::LOAD_GLOBAL
            | Op::LOAD_DEREF
            | Op::LEGACY_LOAD_CLASSDEREF
            | Op::LOAD_FAST_AND_CLEAR
            | Op::LOAD_ATTR
            | Op::LOAD_SUPER_ATTR
            | Op::LOAD_BUILD_CLASS
            | Op::LOAD_CLOSURE
            | Op::GET_ANEXT => {
                self.execute_load(index, ins, stack)?;
            }
            Op::COPY
            | Op::SWAP
            | Op::LEGACY_DUP_TOP
            | Op::LEGACY_DUP_TOP_TWO
            | Op::LEGACY_ROT_TWO
            | Op::LEGACY_ROT_THREE
            | Op::LEGACY_ROT_FOUR
            | Op::LEGACY_ROT_N
            | Op::POP_TOP => {
                Self::execute_stack(ins, stack, statements)?;
            }
            Op::UNPACK_SEQUENCE
                if self.in_type_param_default
                    && ins.op_arg == Some(1)
                    && self.op(self.skip_transparent(index + 1, self.instrs.len()))
                        == Some(Op::RETURN_VALUE) =>
            {
                let value = stack.pop()?;
                stack.push_checked(starred(value))?;
            }
            Op::BUILD_TUPLE
            | Op::BUILD_LIST
            | Op::BUILD_SET
            | Op::BUILD_MAP
            | Op::BUILD_CONST_KEY_MAP
            | Op::LEGACY_LIST_TO_TUPLE
            | Op::LEGACY_BUILD_LIST_UNPACK
            | Op::LEGACY_BUILD_TUPLE_UNPACK
            | Op::LEGACY_BUILD_TUPLE_UNPACK_WITH_CALL
            | Op::LEGACY_BUILD_MAP_UNPACK
            | Op::LEGACY_BUILD_MAP_UNPACK_WITH_CALL
            | Op::LEGACY_BUILD_SET_UNPACK
            | Op::SET_UPDATE
            | Op::LIST_APPEND
            | Op::SET_ADD
            | Op::MAP_ADD
            | Op::DICT_UPDATE
            | Op::DICT_MERGE
            | Op::LIST_EXTEND
            | Op::UNPACK_SEQUENCE
            | Op::UNPACK_EX => {
                self.execute_collection(ins, stack)?;
            }
            Op::UNARY_POSITIVE
            | Op::UNARY_NEGATIVE
            | Op::UNARY_NOT
            | Op::TO_BOOL
            | Op::UNARY_INVERT
            | Op::BINARY_OP
            | Op::COMPARE_OP
            | Op::IS_OP
            | Op::CONTAINS_OP
            | Op::BINARY_SLICE
            | Op::BUILD_SLICE
            | Op::BINARY_SUBSCR => {
                Self::execute_expression(ins, stack)?;
            }
            Op::CONVERT_VALUE
            | Op::FORMAT_SIMPLE
            | Op::FORMAT_WITH_SPEC
            | Op::FORMAT_VALUE
            | Op::BUILD_STRING => {
                Self::execute_format(ins, stack)?;
            }
            Op::BUILD_INTERPOLATION => self.execute_interpolation(ins, stack)?,
            Op::BUILD_TEMPLATE => Self::execute_template(stack)?,
            Op::KW_NAMES
            | Op::CALL
            | Op::LEGACY_CALL_FUNCTION_KW
            | Op::CALL_FUNCTION_EX
            | Op::MAKE_FUNCTION
            | Op::SET_FUNCTION_ATTRIBUTE
            | Op::CALL_INTRINSIC_1
            | Op::CALL_INTRINSIC_2 => {
                self.execute_call(index, ins, stack)?;
            }
            Op::GET_LEN
            | Op::MATCH_SEQUENCE
            | Op::MATCH_MAPPING
            | Op::MATCH_CLASS
            | Op::MATCH_KEYS => {
                self.execute_pattern(ins, stack)?;
            }
            Op::RETURN_CONST
            | Op::RETURN_VALUE
            | Op::YIELD_VALUE
            | Op::LEGACY_YIELD_FROM
            | Op::RAISE_VARARGS => {
                self.execute_completion(index, ins, stack, statements)?;
            }
            _ => Self::execute_control(ins, stack)?,
        }
        Ok(())
    }

    fn execute_control(ins: &Instruction, stack: &mut SymbolicStack) -> DecodeResult<()> {
        match ins.op_code {
            op if Op::is_conditional_jump(op) => {
                if stack.count() > 0 {
                    stack.pop()?;
                }
            }
            Op::LEGACY_SETUP_FINALLY | Op::LEGACY_SETUP_WITH => {
                return Err(fail(format!(
                    "Unrecognized legacy block '{}' at offset {}",
                    ins.op_name, ins.offset
                )));
            }
            Op::LEGACY_CALL_FINALLY
            | Op::LEGACY_COPY_DICT_WITHOUT_KEYS
            | Op::LEGACY_PREP_RERAISE_STAR
            | Op::LEGACY_ASYNC_GEN_WRAP
            | Op::LEGACY_POP_BLOCK
            | Op::LEGACY_END_FINALLY
            | Op::RETURN_GENERATOR
            | Op::RESUME
            | Op::END_FOR
            | Op::RERAISE
            | Op::GET_ITER
            | Op::GET_AITER
            | Op::END_ASYNC_FOR
            | Op::CLEANUP_THROW
            | Op::MAKE_CELL
            | Op::COPY_FREE_VARS
            | Op::NOP
            | Op::CACHE
            | Op::NOT_TAKEN
            | Op::EXTENDED_ARG
            | Op::SETUP_ANNOTATIONS
            | Op::POP_EXCEPT => {}
            _ => {
                return Err(fail(format!(
                    "Unrecognized instruction '{}' at offset {}",
                    ins.op_name, ins.offset
                )));
            }
        }
        Ok(())
    }

    fn execute_assignment(
        &mut self,
        index: usize,
        ins: &Instruction,
        stack: &mut SymbolicStack,
        statements: &mut Vec<Stmt>,
    ) -> DecodeResult<()> {
        let statement = match ins.op_code {
            Op::STORE_ATTR => {
                let target = attribute(stack.pop()?, self.attribute_spelling(operand_name(ins)));
                store_statement(target, stack.pop()?)
            }
            Op::STORE_SUBSCR => {
                let key = stack.pop()?;
                let target = subscript(stack.pop()?, key);
                let value = stack.pop()?;
                if let Some(annotation) =
                    self.eager_annotation(index, &target, &value, statements)?
                {
                    annotation
                } else {
                    store_statement(target, value)
                }
            }
            Op::STORE_SLICE => {
                let stop = stack.pop()?;
                let start = stack.pop()?;
                let target = subscript(stack.pop()?, slice_expr(start, stop, None));
                assignment(vec![target], stack.pop()?)
            }
            Op::DELETE_ATTR => Stmt::DeleteStmt {
                targets: vec![attribute(
                    stack.pop()?,
                    self.attribute_spelling(operand_name(ins)),
                )],
            },
            Op::DELETE_SUBSCR => {
                let key = stack.pop()?;
                Stmt::DeleteStmt {
                    targets: vec![subscript(stack.pop()?, key)],
                }
            }
            Op::DELETE_NAME | Op::DELETE_FAST | Op::DELETE_GLOBAL | Op::DELETE_DEREF => {
                Stmt::DeleteStmt {
                    targets: vec![name(operand_text(ins))],
                }
            }
            _ => {
                let target = operand_text(ins);
                if stack.count() == 0
                    && self.cleared_fast_vars.contains(&target)
                    && index
                        .checked_sub(1)
                        .is_some_and(|prev| self.op(prev) == Some(Op::SWAP))
                {
                    return Ok(());
                }
                let value = stack.pop()?;
                if ins.op_code == Op::STORE_NAME
                    && self.defer_annotations(&target, &value, statements)
                {
                    return Ok(());
                }
                match value {
                    Expr::TypeAliasExpr {
                        name,
                        type_params,
                        value,
                    } => Stmt::TypeAliasStmt {
                        name,
                        type_params,
                        value,
                    },
                    Expr::ClassExpr {
                        name,
                        bases,
                        keywords,
                        body,
                        decorators,
                        type_params,
                    } => Stmt::ClassDefStmt {
                        name,
                        bases,
                        keywords,
                        body,
                        decorators,
                        type_params,
                    },
                    Expr::FunctionExpr {
                        name,
                        parameters,
                        body,
                        decorators,
                        is_async,
                        type_params,
                        return_type,
                        ..
                    } => Stmt::FunctionDefStmt {
                        name: if self.unmangle_private(&target) == Some(name.as_str()) {
                            name
                        } else {
                            target
                        },
                        parameters,
                        body,
                        decorators,
                        is_async,
                        type_params,
                        return_type,
                    },
                    value => store_statement(name(target), value),
                }
            }
        };
        statements.push(statement);
        Ok(())
    }

    fn execute_load(
        &mut self,
        index: usize,
        ins: &Instruction,
        stack: &mut SymbolicStack,
    ) -> DecodeResult<()> {
        let text = || operand_text(ins);
        let expr = match ins.op_code {
            Op::PUSH_NULL => Expr::NullMarkerExpr,
            Op::LOAD_ASSERTION_ERROR => Expr::AssertionErrorExpr,
            Op::LOAD_LOCALS => call(name("locals"), vec![], vec![]),
            Op::LOAD_BUILD_CLASS => name("__build_class__"),
            Op::GET_ANEXT => name("anext"),
            Op::LOAD_CONST if ins.op_name == "LOAD_COMMON_CONSTANT" => {
                // 3.14 returns a builtin's table index; 3.15 also uses this
                // instruction for literals. The bridge transmits builtins by name.
                if self.version < (3, 15)
                    || matches!(&ins.arg_val, Some(Value::String(symbol)) if ins.arg_repr.as_ref() == Some(symbol))
                {
                    name(text())
                } else {
                    constant(ins.arg_val.clone())
                }
            }
            Op::LOAD_CONST => match self.compiler_artifacts.folded_constant(index) {
                Some(folded) => folded,
                None => constant_expression(ins.arg_val.as_ref())?,
            },
            Op::LOAD_FROM_DICT_OR_DEREF | Op::LOAD_FROM_DICT_OR_GLOBALS => {
                if stack.count() > 0 {
                    stack.pop()?;
                }
                name(text())
            }
            Op::LOAD_FAST_AND_CLEAR => {
                let value = operand_name(ins);
                if !value.is_empty() {
                    self.cleared_fast_vars.insert(value.to_owned());
                }
                return Ok(());
            }
            Op::LOAD_ATTR | Op::LOAD_GLOBAL => {
                let (operand, has_call_slot) = call_operand(ins);
                let expression = if ins.op_code == Op::LOAD_ATTR {
                    attribute(stack.pop()?, self.attribute_spelling(operand))
                } else {
                    // In a module or class suite an implicit lookup is LOAD_NAME,
                    // unlike a function body or an inlined comprehension.
                    if self.code.flags & 0x02 == 0 && !self.in_comprehension && !operand.is_empty()
                    {
                        self.global_reads
                            .insert(operand_name(self.instruction(index)?));
                    }
                    name(operand)
                };
                // Keep the implicit receiver/NULL slot with the callable until CALL.
                if has_call_slot || ins.op_name == "LOAD_METHOD" {
                    if self.version >= (3, 13) {
                        stack.push_checked(expression)?;
                        stack.push_checked(Expr::NullMarkerExpr)?;
                        return Ok(());
                    }
                    stack.push_checked(Expr::NullMarkerExpr)?;
                }
                expression
            }
            Op::LOAD_SUPER_ATTR => {
                let arg = ins
                    .op_arg
                    .filter(|&arg| arg >= 0)
                    .ok_or_else(|| fail("invalid LOAD_SUPER_ATTR operand"))?;
                let object = stack.pop()?;
                let class = stack.pop()?;
                let super_fn = stack.pop()?;
                let arguments = if arg & 2 != 0 {
                    vec![class, object]
                } else {
                    Vec::new()
                };
                let expr = attribute(
                    call(super_fn, arguments, vec![]),
                    self.attribute_spelling(operand_name(ins)),
                );
                if arg & 1 != 0 {
                    if self.version >= (3, 13) {
                        stack.push_checked(expr)?;
                        return stack.push_checked(Expr::NullMarkerExpr);
                    }
                    stack.push_checked(Expr::NullMarkerExpr)?;
                }
                expr
            }
            _ => name(text()),
        };
        stack.push_with_load_index(expr, (ins.op_code == Op::LOAD_CONST).then_some(index))
    }

    fn execute_stack(
        ins: &Instruction,
        stack: &mut SymbolicStack,
        statements: &mut Vec<Stmt>,
    ) -> DecodeResult<()> {
        match ins.op_code {
            Op::POP_TOP => {
                if stack.count() > 0 {
                    let expr = stack.pop()?;
                    if !is_null_marker(&expr) {
                        statements.push(Stmt::ExprStmt {
                            expression: Box::new(expr),
                        });
                    }
                }
            }
            Op::COPY => {
                let count = ins.op_arg.unwrap_or(1);
                if usize::try_from(count).map_or(true, |depth| depth <= stack.count()) {
                    stack.copy(count)?;
                }
            }
            Op::SWAP => {
                let depth = ins
                    .op_arg
                    .unwrap_or(2)
                    .checked_sub(1)
                    .ok_or_else(|| fail("invalid SWAP operand"))?;
                if usize::try_from(depth).map_or(true, |depth| depth < stack.count()) {
                    stack.swap(depth)?;
                }
            }
            Op::LEGACY_DUP_TOP => stack.copy(1)?,
            Op::LEGACY_DUP_TOP_TWO => {
                let second = stack.peek(1)?.clone();
                let top = stack.peek(0)?.clone();
                stack.push_checked(second)?;
                stack.push_checked(top)?;
            }
            _ => {
                let count = match ins.op_code {
                    Op::LEGACY_ROT_TWO => 2,
                    Op::LEGACY_ROT_THREE => 3,
                    Op::LEGACY_ROT_FOUR => 4,
                    _ => ins.op_arg.unwrap_or(2),
                };
                if count <= 1 {
                    return Err(fail(format!(
                        "ROT_N {count} with stack of {}",
                        stack.count()
                    )));
                }
                let mut items = stack.pop_count(count)?;
                items.rotate_right(1);
                for item in items {
                    stack.push_checked(item)?;
                }
            }
        }
        Ok(())
    }

    fn execute_expression(ins: &Instruction, stack: &mut SymbolicStack) -> DecodeResult<()> {
        let arg = ins.op_arg.unwrap_or_default();
        let expr = match ins.op_code {
            Op::UNARY_POSITIVE => unary("+", stack.pop()?),
            Op::UNARY_NEGATIVE => unary("-", stack.pop()?),
            Op::UNARY_NOT => unary("not", stack.pop()?),
            Op::TO_BOOL => unary("not", unary("not", stack.pop()?)),
            Op::UNARY_INVERT => unary("~", stack.pop()?),
            Op::BINARY_OP => {
                let right = stack.pop()?;
                let left = stack.pop()?;
                if arg == 26 {
                    subscript(left, right)
                } else {
                    binary(left, ins.arg_repr.as_deref().unwrap_or("+"), right)
                }
            }
            Op::COMPARE_OP | Op::IS_OP | Op::CONTAINS_OP => {
                let right = stack.pop()?;
                compare(stack.pop()?, compare_operator(ins), right)
            }
            Op::BUILD_SLICE => {
                let step = if arg == 3 { Some(stack.pop()?) } else { None };
                let stop = stack.pop()?;
                slice_expr(stack.pop()?, stop, step)
            }
            Op::BINARY_SLICE => {
                let stop = stack.pop()?;
                let start = stack.pop()?;
                subscript(stack.pop()?, slice_expr(start, stop, None))
            }
            _ => {
                let key = stack.pop()?;
                subscript(stack.pop()?, key)
            }
        };
        stack.push_checked(expr)
    }

    fn execute_collection(&self, ins: &Instruction, stack: &mut SymbolicStack) -> DecodeResult<()> {
        let count = ins.op_arg.unwrap_or_default();
        let expr = match ins.op_code {
            Op::BUILD_TUPLE => Expr::TupleExpr {
                elements: stack.pop_count(count)?,
            },
            Op::BUILD_LIST => Expr::ListExpr {
                elements: stack.pop_count(count)?,
            },
            Op::BUILD_SET => Expr::SetExpr {
                elements: stack.pop_count(count)?,
            },
            Op::BUILD_MAP => {
                let size = count
                    .checked_mul(2)
                    .ok_or_else(|| fail("mapping operand count overflow"))?;
                let items = stack.pop_count(size)?;
                let mut items = items.into_iter();
                let mut entries = Vec::new();
                while let Some(key) = items.next() {
                    let value = items.next().ok_or_else(|| fail("mapping value missing"))?;
                    entries.push((Some(key), value));
                }
                Expr::DictExpr { entries }
            }
            Op::BUILD_CONST_KEY_MAP => {
                let keys = stack.pop()?;
                let values = stack.pop_count(count)?;
                let keys = match keys {
                    Expr::TupleExpr { elements } => Some(elements),
                    keys => constant_elements(&keys)?,
                };
                let keys = keys
                    .filter(|keys| keys.len() == values.len())
                    .ok_or_else(|| {
                        fail("BUILD_CONST_KEY_MAP key count does not match its operand")
                    })?;
                Expr::DictExpr {
                    entries: keys.into_iter().map(Some).zip(values).collect(),
                }
            }
            Op::LEGACY_LIST_TO_TUPLE => match stack.pop()? {
                Expr::ListExpr { elements } => Expr::TupleExpr { elements },
                other => call(name("tuple"), vec![other], vec![]),
            },
            Op::LEGACY_BUILD_LIST_UNPACK
            | Op::LEGACY_BUILD_TUPLE_UNPACK
            | Op::LEGACY_BUILD_TUPLE_UNPACK_WITH_CALL => {
                let mut elements = Vec::new();
                for (item, load) in stack.pop_count_with(count, |item, load| (item, load))? {
                    match item {
                        Expr::TupleExpr { elements: tuple } => elements.extend(tuple),
                        Expr::ConstantExpr {
                            value: Some(Value::Tuple(items)),
                        } if load.is_some_and(|index| {
                            self.compiler_artifacts.is_packed_positional_tuple(index)
                        }) =>
                        {
                            // 3.8 compiled runs between splats as BUILD_TUPLE,
                            // folded later than an explicitly starred tuple.
                            elements.extend(items.into_iter().map(constant));
                        }
                        item => elements.push(starred(item)),
                    }
                }
                if ins.op_code == Op::LEGACY_BUILD_LIST_UNPACK {
                    Expr::ListExpr { elements }
                } else {
                    Expr::TupleExpr { elements }
                }
            }
            Op::LEGACY_BUILD_MAP_UNPACK | Op::LEGACY_BUILD_MAP_UNPACK_WITH_CALL => {
                let entries = stack
                    .pop_count(count)?
                    .into_iter()
                    .map(|item| (None, item))
                    .collect();
                if ins.op_code == Op::LEGACY_BUILD_MAP_UNPACK_WITH_CALL {
                    Expr::KeywordMappingExpr { entries }
                } else {
                    Expr::DictExpr { entries }
                }
            }
            Op::LEGACY_BUILD_SET_UNPACK => Expr::SetExpr {
                elements: stack.pop_count(count)?.into_iter().map(starred).collect(),
            },
            Op::LIST_APPEND | Op::SET_ADD | Op::MAP_ADD => return Self::collection_add(ins, stack),
            Op::UNPACK_SEQUENCE | Op::UNPACK_EX => {
                return Err(fail(format!(
                    "unrecognized unpacking targets at offset {}",
                    ins.offset
                )));
            }
            _ => return Self::update_collection(ins, stack),
        };
        stack.push_checked(expr)
    }

    fn collection_add(ins: &Instruction, stack: &mut SymbolicStack) -> DecodeResult<()> {
        let is_map = ins.op_code == Op::MAP_ADD;
        if stack.count() < if is_map { 2 } else { 1 } {
            return Ok(());
        }
        let value = stack.pop()?;
        let key = if is_map { Some(stack.pop()?) } else { None };
        let depth = ins
            .op_arg
            .unwrap_or(1)
            .checked_sub(1)
            .and_then(|depth| usize::try_from(depth).ok())
            .ok_or_else(|| fail("invalid collection update depth"))?;
        stack.update(depth, |target| match (ins.op_code, target) {
            (Op::LIST_APPEND, Expr::ListExpr { elements })
            | (Op::SET_ADD, Expr::SetExpr { elements }) => elements.push(value),
            (Op::MAP_ADD, Expr::DictExpr { entries }) => entries.push((key, value)),
            _ => {}
        })
    }

    fn update_collection(ins: &Instruction, stack: &mut SymbolicStack) -> DecodeResult<()> {
        if ins.op_code == Op::DICT_MERGE && stack.count() < 2 {
            return Ok(());
        }
        let source = stack.pop()?;
        let value = match ins.op_code {
            Op::LIST_EXTEND => match stack.pop()? {
                Expr::ListExpr { mut elements } => {
                    // CPython folds a list display of at least three constants
                    // into BUILD_LIST 0 followed by an extension from a tuple.
                    let literal = match &source {
                        Expr::ConstantExpr {
                            value: Some(Value::Tuple(items)),
                        } if elements.is_empty() && items.len() >= 3 => constant_elements(&source)?,
                        _ => None,
                    };
                    if let Some(literal) = literal {
                        elements.extend(literal);
                    } else {
                        elements.push(starred(source));
                    }
                    Expr::ListExpr { elements }
                }
                other => other,
            },
            Op::SET_UPDATE => {
                let mut elements = if matches!(stack.peek(0), Ok(Expr::SetExpr { .. })) {
                    match stack.pop()? {
                        Expr::SetExpr { elements } => elements,
                        _ => Vec::new(),
                    }
                } else {
                    Vec::new()
                };
                match source {
                    Expr::ConstantExpr {
                        value: Some(Value::FrozenSet(FrozenSetValue { mut items })),
                    } => {
                        let mut budget = AstBudget::new();
                        budget.constant_elements(&items)?;
                        // CPython folds three or more literal inputs into this
                        // update, even when repeated literals leave fewer members.
                        if let Some(first) = items.first().filter(|_| items.len() < 3) {
                            for _ in items.len()..3 {
                                budget.constant_elements(std::slice::from_ref(first))?;
                            }
                            items.resize(3, first.clone());
                        }
                        elements.extend(items.into_iter().map(constant));
                    }
                    Expr::ConstantExpr {
                        value: Some(Value::Set(items)),
                    } => {
                        AstBudget::new().constant_elements(&items)?;
                        elements.extend(items.into_iter().map(constant));
                    }
                    other => elements.push(starred(other)),
                }
                Expr::SetExpr { elements }
            }
            Op::DICT_MERGE => {
                let (Expr::DictExpr { mut entries } | Expr::KeywordMappingExpr { mut entries }) =
                    stack.pop()?
                else {
                    return Err(fail("DICT_MERGE target is not a keyword mapping"));
                };
                entries.push((None, source));
                Expr::KeywordMappingExpr { entries }
            }
            _ => match stack.pop()? {
                Expr::DictExpr { mut entries } => {
                    entries.push((None, source));
                    Expr::DictExpr { entries }
                }
                other => other,
            },
        };
        stack.push_checked(value)
    }

    fn execute_format(ins: &Instruction, stack: &mut SymbolicStack) -> DecodeResult<()> {
        let arg = ins.op_arg.unwrap_or_default();
        let expr = match ins.op_code {
            Op::CONVERT_VALUE => formatted(stack.pop()?, conversion(arg), None),
            Op::FORMAT_SIMPLE => match stack.pop()? {
                nested @ Expr::FormattedValueExpr {
                    conversion: None, ..
                } => formatted(
                    Expr::JoinedStrExpr {
                        parts: vec![nested],
                    },
                    None,
                    None,
                ),
                expr @ Expr::FormattedValueExpr { .. } => expr,
                value => formatted(value, None, None),
            },
            Op::FORMAT_WITH_SPEC => {
                let spec = stack.pop()?;
                match stack.pop()? {
                    Expr::FormattedValueExpr {
                        value, conversion, ..
                    } => Expr::FormattedValueExpr {
                        value,
                        conversion,
                        format_spec: Some(Box::new(spec)),
                    },
                    value => formatted(value, None, Some(spec)),
                }
            }
            Op::FORMAT_VALUE => {
                let spec = if arg & 4 != 0 {
                    Some(stack.pop()?)
                } else {
                    None
                };
                formatted(stack.pop()?, conversion(arg & 3), spec)
            }
            _ => joined_string(stack.pop_count(arg)?),
        };
        stack.push_checked(expr)
    }

    fn execute_interpolation(
        &self,
        ins: &Instruction,
        stack: &mut SymbolicStack,
    ) -> DecodeResult<()> {
        let arg = ins
            .op_arg
            .filter(|&arg| (2..=15).contains(&arg) && arg & 2 != 0)
            .ok_or_else(|| fail("invalid BUILD_INTERPOLATION operand"))?;
        let format_spec = if arg & 1 != 0 {
            Some(Box::new(stack.pop()?))
        } else {
            None
        };
        let Expr::ConstantExpr {
            value: Some(Value::String(source)),
        } = stack.pop()?
        else {
            return Err(fail("template interpolation source is not a string"));
        };
        let value = PythonEmitter::emit_expr(&stack.pop()?)?;
        let matches =
            PyBridge::validate_expression(&self.code.python_version, &source, Some(&value))
                .map_err(|error| {
                    FailFastException::new(
                        "could not recover template interpolation",
                        Some(Box::new(error)),
                    )
                })?;
        if !matches {
            return Err(fail(
                "template interpolation source does not match its value",
            ));
        }
        stack.push_checked(Expr::InterpolationExpr {
            source: ExpressionSource(source),
            conversion: conversion(arg >> 2),
            format_spec,
        })
    }

    fn execute_template(stack: &mut SymbolicStack) -> DecodeResult<()> {
        let fields = match stack.pop()? {
            Expr::TupleExpr { elements } => elements,
            Expr::ConstantExpr {
                value: Some(Value::Tuple(items)),
            } if items.is_empty() => Vec::new(),
            _ => return Err(fail("template interpolations are not a tuple")),
        };
        let Expr::ConstantExpr {
            value: Some(Value::Tuple(strings)),
        } = stack.pop()?
        else {
            return Err(fail("template text is not a tuple"));
        };
        if strings.len() != fields.len() + 1 {
            return Err(fail("template text and interpolation counts differ"));
        }
        let mut parts = Vec::new();
        for (text, field) in strings
            .into_iter()
            .zip(fields.into_iter().map(Some).chain([None]))
        {
            if !matches!(text, Some(Value::String(_) | Value::SurrogateString(_))) {
                return Err(fail("template text is not a string"));
            }
            parts.push(constant(text));
            if let Some(field) = field {
                if !matches!(field, Expr::InterpolationExpr { .. }) {
                    return Err(fail("invalid template interpolation"));
                }
                parts.push(field);
            }
        }
        stack.push_checked(Expr::TemplateStrExpr { parts })
    }

    fn execute_pattern(&self, ins: &Instruction, stack: &mut SymbolicStack) -> DecodeResult<()> {
        let expr = match ins.op_code {
            Op::GET_LEN => call(name("len"), vec![stack.peek(0)?.clone()], vec![]),
            Op::MATCH_SEQUENCE | Op::MATCH_MAPPING => name(format!("{PLACEHOLDER}match_subject")),
            Op::MATCH_CLASS => {
                stack.pop_count(2)?;
                let count = usize::try_from(ins.op_arg.unwrap_or_default())
                    .map_err(|_| fail("invalid MATCH_CLASS operand"))?;
                if count > self.instrs.len() || count > MAX_PATTERN_ITEMS {
                    return Err(fail("invalid MATCH_CLASS operand"));
                }
                Expr::TupleExpr {
                    elements: (0..count)
                        .map(|index| name(format!("{PLACEHOLDER}match_{index}")))
                        .collect(),
                }
            }
            _ => {
                let keys = stack.pop()?;
                let count = match keys {
                    Expr::TupleExpr { elements } => elements.len(),
                    Expr::ConstantExpr {
                        value: Some(Value::Tuple(items) | Value::Set(items)),
                    } => items.len(),
                    _ => 1,
                };
                if count > MAX_PATTERN_ITEMS {
                    return Err(fail("too many MATCH_KEYS elements"));
                }
                Expr::TupleExpr {
                    elements: (0..count)
                        .map(|index| name(format!("{PLACEHOLDER}val_{index}")))
                        .collect(),
                }
            }
        };
        stack.push_checked(expr)
    }

    fn execute_completion(
        &self,
        index: usize,
        ins: &Instruction,
        stack: &mut SymbolicStack,
        statements: &mut Vec<Stmt>,
    ) -> DecodeResult<()> {
        match ins.op_code {
            Op::RETURN_CONST => {
                if self.code.name != "<module>"
                    && (self.is_class_body()
                        || self.in_type_param_default
                        || ins.arg_val.is_some()
                        || index + 1 < self.instrs.len())
                {
                    statements.push(return_stmt(constant(ins.arg_val.clone()), true));
                }
            }
            Op::RETURN_VALUE => {
                if stack.count() > 0 {
                    let value = stack.pop()?;
                    let is_last = index + 1 == self.instrs.len();
                    let operand_is_target = index
                        .checked_sub(1)
                        .and_then(|index| self.instrs.get(index))
                        .is_some_and(|ins| ins.is_jump_target);
                    let return_is_target = self.instrs.iter().any(|jump| {
                        Op::is_conditional_jump(jump.op_code)
                            && jump.target_offset == Some(ins.offset)
                    });
                    let is_trailing = is_last
                        || matches!(
                            self.op(self.skip_transparent(index + 1, self.instrs.len())),
                            Some(Op::PUSH_EXC_INFO | Op::COPY | Op::RERAISE)
                        );
                    let must_keep = self.is_class_body()
                        || self.in_type_param_default
                        || !is_none(&value)
                        || !is_trailing
                        || if is_last {
                            operand_is_target
                        } else {
                            return_is_target
                        };
                    if self.code.name != "<module>" && must_keep {
                        statements.push(return_stmt(value, false));
                    }
                }
            }
            Op::YIELD_VALUE => {
                let value = Box::new(stack.pop()?);
                stack.push_checked(Expr::YieldExpr { value: Some(value) })?;
            }
            Op::LEGACY_YIELD_FROM => {
                stack.pop()?;
                let value = Box::new(stack.pop()?);
                stack.push_checked(Expr::YieldFromExpr { value })?;
            }
            _ => {
                let count = ins.op_arg.unwrap_or_default();
                let from = if count == 2 {
                    Some(Box::new(stack.pop()?))
                } else {
                    None
                };
                let exception = if matches!(count, 1 | 2) {
                    Some(Box::new(stack.pop()?))
                } else {
                    None
                };
                let message = match exception.as_deref() {
                    Some(Expr::AssertionErrorExpr) => Some(None),
                    Some(Expr::CallExpr {
                        function,
                        arguments,
                        ..
                    }) if matches!(function.as_ref(), Expr::AssertionErrorExpr) => {
                        Some(arguments.first().cloned().map(Box::new))
                    }
                    _ => None,
                };
                if let Some(message) = message {
                    statements.push(Stmt::AssertStmt {
                        test: Box::new(constant(Some(Value::Bool(false)))),
                        message,
                    });
                } else {
                    statements.push(Stmt::RaiseStmt { exception, from });
                }
            }
        }
        Ok(())
    }
}

fn joined_string(mut parts: Vec<Expr>) -> Expr {
    if let Some(prefix) = parts.first_mut() {
        let mut wrapper = std::mem::replace(prefix, constant(None));
        if let Some(literal) = folded_string_prefix(&mut wrapper)
            && matches!(
                literal,
                Expr::ConstantExpr {
                    value: Some(Value::String(_))
                }
            )
        {
            std::mem::swap(prefix, literal);
            *literal = Expr::JoinedStrExpr { parts };
            return wrapper;
        }
        *prefix = wrapper;
    }
    let mut text = String::new();
    for part in &parts {
        let Expr::ConstantExpr {
            value: Some(Value::String(fragment)),
        } = part
        else {
            return Expr::JoinedStrExpr { parts };
        };
        // The fragments came from the byte-budgeted stack.
        text.push_str(fragment);
    }
    constant(Some(Value::String(text)))
}

fn folded_string_prefix(expression: &mut Expr) -> Option<&mut Expr> {
    // Retained tests are first attached to the literal load. A string prefix
    // cannot contain a field there: the test belongs to the whole expression.
    match expression {
        Expr::BoolOpExpr { op, values } => match values.as_mut_slice() {
            [
                Expr::ConstantExpr {
                    value: Some(Value::Bool(test)),
                },
                value,
            ] if (*test && op == "and") || (!*test && op == "or") => Some(value),
            _ => None,
        },
        Expr::TernaryExpr {
            condition,
            if_false,
            ..
        } if matches!(
            condition.as_ref(),
            Expr::ConstantExpr {
                value: Some(Value::Bool(false))
            }
        ) =>
        {
            Some(if_false)
        }
        _ => None,
    }
}

pub(super) fn unary(op: impl Into<String>, operand: Expr) -> Expr {
    Expr::UnaryExpr {
        op: op.into(),
        operand: Box::new(operand),
    }
}

pub(super) fn binary(left: Expr, op: impl Into<String>, right: Expr) -> Expr {
    Expr::BinaryExpr {
        left: Box::new(left),
        op: op.into(),
        right: Box::new(right),
    }
}

pub(super) fn compare(left: Expr, op: impl Into<String>, right: Expr) -> Expr {
    Expr::CompareExpr {
        left: Box::new(left),
        comparators: vec![(op.into(), right)],
    }
}

pub(super) fn compare_operator(ins: &Instruction) -> String {
    match ins.op_code {
        Op::IS_OP => if ins.op_arg == Some(1) {
            "is not"
        } else {
            "is"
        }
        .to_owned(),
        Op::CONTAINS_OP => if ins.op_arg == Some(1) {
            "not in"
        } else {
            "in"
        }
        .to_owned(),
        _ => ins
            .arg_repr
            .clone()
            .or_else(|| ins.arg_val.as_ref().map(ToString::to_string))
            .unwrap_or_else(|| "==".to_owned()),
    }
}

pub(super) fn attribute(target: Expr, attribute: impl Into<String>) -> Expr {
    Expr::AttributeExpr {
        target: Box::new(target),
        attribute: attribute.into(),
    }
}

pub(super) fn call(
    function: Expr,
    arguments: Vec<Expr>,
    keyword_arguments: Vec<(String, Expr)>,
) -> Expr {
    Expr::CallExpr {
        function: Box::new(function),
        arguments,
        keyword_arguments,
        keyword_sequence: None,
    }
}

pub(super) fn is_null_marker(expr: &Expr) -> bool {
    matches!(expr, Expr::NullMarkerExpr)
}

pub(super) fn constant_elements(expr: &Expr) -> DecodeResult<Option<Vec<Expr>>> {
    let elements = match expr {
        Expr::ConstantExpr {
            value:
                Some(
                    Value::Tuple(items)
                    | Value::Set(items)
                    | Value::FrozenSet(FrozenSetValue { items }),
                ),
        } => {
            AstBudget::new().constant_elements(items)?;
            items.iter().cloned().map(constant).collect()
        }
        Expr::ConstantExpr {
            value: Some(Value::Bytes(bytes)),
        } => {
            AstBudget::new()
                .collection_items(bytes.len(), size_of::<Expr>() + size_of::<Option<Value>>())?;
            bytes
                .iter()
                .map(|&b| constant(Some(Value::Integer(i32::from(b)))))
                .collect()
        }
        _ => return Ok(None),
    };
    Ok(Some(elements))
}

fn constant_expression(value: Option<&Value>) -> DecodeResult<Expr> {
    fn from_slice(slice: crate::model::slice_value::SliceValue) -> Expr {
        Expr::SliceExpr {
            lower: slice.start.map(|value| Box::new(constant(Some(value)))),
            upper: slice.stop.map(|value| Box::new(constant(Some(value)))),
            step: slice.step.map(|value| Box::new(constant(Some(value)))),
        }
    }
    let mut budget = AstBudget::new();
    budget.value(value, 0)?;
    Ok(match value {
        Some(Value::Slice(slice)) => from_slice((**slice).clone()),
        Some(Value::Tuple(items))
            if items
                .iter()
                .any(|item| matches!(item, Some(Value::Slice(_)))) =>
        {
            budget.collection_items(items.len(), size_of::<Expr>())?;
            Expr::TupleExpr {
                elements: items
                    .iter()
                    .cloned()
                    .map(|item| match item {
                        Some(Value::Slice(slice)) => from_slice(*slice),
                        item => constant(item),
                    })
                    .collect(),
            }
        }
        value => constant(value.cloned()),
    })
}

pub(super) fn slice_expr(start: Expr, stop: Expr, step: Option<Expr>) -> Expr {
    Expr::SliceExpr {
        lower: (!is_none(&start)).then(|| Box::new(start)),
        upper: (!is_none(&stop)).then(|| Box::new(stop)),
        step: step.filter(|step| !is_none(step)).map(Box::new),
    }
}

fn conversion(value: i32) -> Option<String> {
    match value {
        1 => Some("s".to_owned()),
        2 => Some("r".to_owned()),
        3 => Some("a".to_owned()),
        _ => None,
    }
}

fn formatted(value: Expr, conversion: Option<String>, format_spec: Option<Expr>) -> Expr {
    Expr::FormattedValueExpr {
        value: Box::new(value),
        conversion,
        format_spec: format_spec.map(Box::new),
    }
}
