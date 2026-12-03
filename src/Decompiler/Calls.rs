//! Calls, function attributes, and nested code objects.

use std::collections::BTreeMap;

use super::instruction_execution::{call, constant_elements, is_null_marker, unary};
use super::python_emitter::PythonEmitter;
use super::structural_decompiler::{
    DecodeResult, MAX_DEPTH, PLACEHOLDER, StructuralDecompiler, constant, expression_name, fail,
    is_none,
};
use super::symbolic_stack::SymbolicStack;
use crate::ast::ast_nodes::{ExprNode as Expr, StmtNode as Stmt};
use crate::model::op_codes::OpCodes as Op;
use crate::model::python_code_object::{PythonCodeObject, PythonValue as Value};
use crate::model::python_instruction::PythonInstruction as Instruction;

type NamedValues = Vec<(String, Expr)>;
type KeywordSequence = Vec<(Option<String>, Expr)>;

#[derive(Default)]
struct FunctionAttributes {
    defaults: Vec<Expr>,
    kwdefaults: BTreeMap<String, Expr>,
    annotations: BTreeMap<String, Expr>,
}

impl StructuralDecompiler<'_> {
    pub(super) fn execute_call(
        &mut self,
        index: usize,
        ins: &Instruction,
        stack: &mut SymbolicStack,
    ) -> DecodeResult<()> {
        let arg = ins.op_arg.unwrap_or_default();
        let value = match ins.op_code {
            Op::KW_NAMES => {
                let names = match &ins.arg_val {
                    Some(Value::Tuple(items)) => items
                        .iter()
                        .filter_map(|item| item.as_ref().map(ToString::to_string))
                        .collect(),
                    _ => ins
                        .arg_repr
                        .as_deref()
                        .and_then(|repr| repr.strip_prefix('(')?.strip_suffix(')'))
                        .unwrap_or_default()
                        .split(',')
                        .map(|name| name.trim_matches([' ', '\'', '"']))
                        .filter(|name| !name.is_empty())
                        .map(str::to_owned)
                        .collect(),
                };
                self.active_kw_names = Some(names);
                return Ok(());
            }
            Op::CALL => {
                let names = self.active_kw_names.take().unwrap_or_default();
                self.build_call(index, arg, names, stack)?
            }
            Op::LEGACY_CALL_FUNCTION_KW => {
                let names = sequence(stack.pop()?)
                    .unwrap_or_default()
                    .iter()
                    .filter_map(|item| match item {
                        Expr::ConstantExpr {
                            value: Some(Value::String(name)),
                        } => Some(name.clone()),
                        _ => None,
                    })
                    .collect();
                self.build_call(index, arg, names, stack)?
            }
            Op::CALL_FUNCTION_EX => self.build_unpacked_call(arg, stack)?,
            Op::MAKE_FUNCTION => self.make_function(arg, stack)?,
            Op::SET_FUNCTION_ATTRIBUTE => set_function_attribute(arg, stack)?,
            Op::CALL_INTRINSIC_1 => return self.execute_unary_intrinsic(arg, stack),
            Op::CALL_INTRINSIC_2 => return self.execute_binary_intrinsic(arg, stack),
            _ => return Err(fail("unexpected call opcode")),
        };
        stack.push_checked(value)
    }

    fn build_call(
        &mut self,
        index: usize,
        argc: i32,
        kw_names: Vec<String>,
        stack: &mut SymbolicStack,
    ) -> DecodeResult<Expr> {
        if argc == 0 && kw_names.is_empty() && matches!(stack.peek(1), Ok(Expr::AssertionErrorExpr))
        {
            let message = stack.pop()?;
            return Ok(call(stack.pop()?, vec![message], vec![]));
        }
        let mut arguments = stack.pop_count(argc)?;
        let positional = arguments
            .len()
            .checked_sub(kw_names.len())
            .ok_or_else(|| fail("call has more keyword names than arguments"))?;
        let keywords: NamedValues = kw_names
            .into_iter()
            .zip(arguments.split_off(positional))
            .collect();
        let mut function = pop_callable(stack)?;
        if argc == 0
            && !self.next_consumes_iterable(index)
            && matches!(stack.peek(0), Ok(Expr::ConstantExpr { value: Some(Value::Code(code)) }) if is_comprehension(code))
        {
            let iterator = function;
            function = stack.pop()?;
            arguments.insert(0, iterator);
        }
        if let Expr::ConstantExpr {
            value: Some(Value::Code(code)),
        } = &function
        {
            if is_comprehension(code) {
                let iterator = arguments.into_iter().next().ok_or_else(|| {
                    fail(format!(
                        "comprehension '{}' called without an outer iterator",
                        code.name
                    ))
                })?;
                let mut decompiler = StructuralDecompiler::new(code);
                decompiler.depth = self.depth;
                return decompiler.decompile_legacy_comprehension(iterator);
            }
        }
        if matches!(&function, Expr::NameExpr { name } if name == "__build_class__")
            && arguments.len() >= 2
        {
            let type_params = if self.op(index) == Some(Op::LEGACY_CALL_FUNCTION_KW) {
                &[]
            } else {
                self.type_params.as_slice()
            };
            return build_class(arguments, keywords, type_params, self.version);
        }
        if argc == 0 {
            match &function {
                Expr::FunctionExpr { name, body, .. }
                    if name.starts_with("<generic parameters of ") =>
                {
                    return Ok(first_return(body).cloned().unwrap_or(function));
                }
                Expr::FunctionExpr { .. } | Expr::ClassExpr { .. } if stack.count() > 0 => {
                    return Ok(decorate(function, stack.pop()?));
                }
                _ => {}
            }
        }
        if let [argument] = arguments.as_slice() {
            if matches!(argument, Expr::ClassExpr { .. })
                || (argc == 1 && matches!(argument, Expr::FunctionExpr { .. }))
            {
                if let Some(argument) = arguments.pop() {
                    return Ok(decorate(argument, function));
                }
            }
        }
        Ok(call(function, arguments, keywords))
    }

    fn next_consumes_iterable(&self, index: usize) -> bool {
        let next = self.skip_ops(index + 1, self.instrs.len(), &[Op::NOP, Op::NOT_TAKEN]);
        matches!(self.op(next), Some(Op::GET_ITER | Op::GET_AITER))
            || (self.op(next) == Some(Op::CALL) && self.arg(next).unwrap_or_default() == 0)
    }

    fn build_unpacked_call(&self, arg: i32, stack: &mut SymbolicStack) -> DecodeResult<Expr> {
        let mapping = if self.version >= (3, 14) {
            if stack.count() > 0 {
                Some(stack.pop()?).filter(|slot| !is_null_marker(slot))
            } else {
                None
            }
        } else if arg & 1 != 0 {
            Some(stack.pop()?)
        } else {
            None
        };
        let args = stack.pop()?;
        let function = Box::new(pop_callable(stack)?);
        let mut arguments = match args {
            Expr::TupleExpr { elements } => elements,
            Expr::ConstantExpr {
                value: Some(Value::Tuple(ref items)),
            } if items.is_empty()
                && matches!(self.code.constants.last(), Some(Some(Value::Tuple(last))) if last.is_empty()) =>
            {
                Vec::new()
            }
            args => vec![Expr::StarredExpr {
                value: Box::new(args),
            }],
        };
        let (keyword_arguments, keyword_sequence) = match mapping {
            Some(Expr::DictExpr { entries }) if entries.iter().any(|(key, _)| key.is_none()) => {
                let (args, sequence) = unpack_keywords(entries)?;
                (args, Some(sequence))
            }
            Some(mapping) => {
                arguments.push(Expr::DoubleStarredExpr {
                    value: Box::new(mapping),
                });
                (Vec::new(), None)
            }
            None => (Vec::new(), None),
        };
        Ok(Expr::CallExpr {
            function,
            arguments,
            keyword_arguments,
            keyword_sequence,
        })
    }

    fn make_function(&self, flags: i32, stack: &mut SymbolicStack) -> DecodeResult<Expr> {
        let mut code_value = stack.pop()?;
        if matches!(
            &code_value,
            Expr::ConstantExpr {
                value: Some(Value::String(_))
            }
        ) && matches!(stack.peek(0), Ok(value) if is_code_value(value))
        {
            code_value = stack.pop()?;
        }
        let attributes = FunctionAttributes::pop(flags, stack)?;
        let Expr::ConstantExpr {
            value: Some(Value::Code(code)),
        } = code_value
        else {
            return Err(fail("MAKE_FUNCTION operand is not a code object"));
        };
        if is_comprehension(&code) {
            return Ok(constant(Some(Value::Code(code))));
        }
        let mut child = StructuralDecompiler::new(&code);
        child.depth = self.depth;
        let mut body = child.decompile()?;
        let (parameters, return_type) = attributes.parameter_list(&code)?;
        if code.name == "<lambda>" {
            return Ok(Expr::LambdaExpr {
                parameters,
                body: Box::new(statements_to_expression(body, 0)?),
            });
        }
        let is_generator = code.flags & (0x20 | 0x200) != 0;
        if matches!(body.last(), Some(Stmt::ReturnStmt { value, from_return_const }) if value.as_deref().is_none_or(is_none) && (*from_return_const || is_generator))
        {
            body.pop();
        }
        let has_docstring = if child.version >= (3, 14) {
            code.flags & 0x0400_0000 != 0
        } else {
            code.flags & 0x03 == 0x03
        };
        if has_docstring {
            if let Some(Some(docstring @ (Value::String(_) | Value::SurrogateString(_)))) =
                code.constants.first()
            {
                body.insert(
                    0,
                    Stmt::ExprStmt {
                        expression: Box::new(constant(Some(docstring.clone()))),
                    },
                );
            }
        }
        Ok(Expr::FunctionExpr {
            name: code.name.clone(),
            parameters,
            body,
            decorators: None,
            type_params: None,
            is_async: code.flags & (0x80 | 0x200) != 0,
            return_type,
        })
    }

    fn execute_unary_intrinsic(&mut self, arg: i32, stack: &mut SymbolicStack) -> DecodeResult<()> {
        if stack.count() == 0 || !matches!(arg, 5..=11) {
            return Ok(());
        }
        let value = stack.pop()?;
        let result = match arg {
            5 => unary("+", value),
            6 => match value {
                Expr::ListExpr { elements } => Expr::TupleExpr { elements },
                value => value,
            },
            7..=9 => {
                let prefix = match arg {
                    8 => "**",
                    9 => "*",
                    _ => "",
                };
                self.remember_type_param(format!("{prefix}{}", expression_text(&value)?));
                value
            }
            10 => {
                let type_params = match value {
                    Expr::TupleExpr { elements } => elements
                        .iter()
                        .filter_map(expression_name)
                        .filter(|name| !name.is_empty())
                        .map(str::to_owned)
                        .collect(),
                    _ => Vec::new(),
                };
                Expr::GenericBaseExpr {
                    type_params: if type_params.is_empty() {
                        self.type_params.clone()
                    } else {
                        type_params
                    },
                }
            }
            _ => {
                let Expr::TupleExpr { elements } = value else {
                    return Err(fail("malformed PEP 695 type alias intrinsic"));
                };
                let [name, params, body] = elements.as_slice() else {
                    return Err(fail("malformed PEP 695 type alias intrinsic"));
                };
                let name = expression_name(name)
                    .ok_or_else(|| fail("malformed PEP 695 type alias name"))?
                    .to_owned();
                let Expr::FunctionExpr { body, .. } = body else {
                    return Err(fail("malformed PEP 695 type alias body"));
                };
                let value = first_return(body)
                    .cloned()
                    .ok_or_else(|| fail("malformed PEP 695 type alias body"))?;
                Expr::TypeAliasExpr {
                    name,
                    type_params: self.resolve_type_params(params),
                    value: Box::new(value),
                }
            }
        };
        stack.push_checked(result)
    }

    fn execute_binary_intrinsic(
        &mut self,
        arg: i32,
        stack: &mut SymbolicStack,
    ) -> DecodeResult<()> {
        if stack.count() < 2 || !matches!(arg, 2..=4) {
            return Ok(());
        }
        let first = stack.pop()?;
        let second = stack.pop()?;
        if arg == 4 {
            let params = if matches!(first, Expr::TupleExpr { .. }) {
                &first
            } else {
                &second
            };
            let resolved = self.resolve_type_params(params);
            let mut function = if matches!(second, Expr::FunctionExpr { .. }) {
                second
            } else {
                first
            };
            if let Expr::FunctionExpr { type_params, .. } = &mut function {
                *type_params = Some(resolved);
            }
            stack.push_checked(function)?;
        } else {
            let name = expression_text(&second)?;
            let bound = match &first {
                Expr::FunctionExpr { body, .. } => first_return(body),
                expr => Some(expr),
            };
            let parameter = if let Some(bound) = bound {
                format!("{name}: {}", PythonEmitter::emit_expr(bound)?)
            } else {
                name
            };
            self.remember_type_param(parameter);
            stack.push_checked(second)?;
        }
        Ok(())
    }

    fn remember_type_param(&mut self, name: String) {
        if !name.is_empty() && !self.type_params.contains(&name) {
            self.type_params.push(name);
        }
    }

    fn resolve_type_params(&self, params: &Expr) -> Vec<String> {
        let Expr::TupleExpr { elements } = params else {
            return Vec::new();
        };
        elements
            .iter()
            .filter_map(expression_name)
            .filter(|name| !name.is_empty())
            .map(|name| {
                self.type_params
                    .iter()
                    .find(|param| {
                        let param = param.trim_start_matches('*');
                        param == name
                            || param
                                .strip_prefix(name)
                                .is_some_and(|suffix| suffix.starts_with([':', ' ']))
                    })
                    .map_or_else(|| name.to_owned(), String::clone)
            })
            .collect()
    }
}

impl FunctionAttributes {
    fn pop(flags: i32, stack: &mut SymbolicStack) -> DecodeResult<Self> {
        if flags & 8 != 0 && stack.count() > 0 {
            stack.pop()?;
        }
        let annotations = if flags & 4 != 0 && stack.count() > 0 {
            annotation_pairs(stack.pop()?).into_iter().collect()
        } else {
            BTreeMap::new()
        };
        let kwdefaults = if flags & 2 != 0 && stack.count() > 0 {
            dict_pairs(stack.pop()?).into_iter().collect()
        } else {
            BTreeMap::new()
        };
        let defaults = if flags & 1 != 0 && stack.count() > 0 {
            sequence(stack.pop()?).unwrap_or_default()
        } else {
            Vec::new()
        };
        Ok(Self {
            defaults,
            kwdefaults,
            annotations,
        })
    }

    fn parameter_list(
        &self,
        code: &PythonCodeObject,
    ) -> DecodeResult<(Vec<String>, Option<String>)> {
        let count = usize::try_from(code.arg_count)
            .map_err(|_| fail("invalid positional argument count"))?;
        let pos_only = usize::try_from(code.pos_only_arg_count)
            .map_err(|_| fail("invalid positional-only argument count"))?;
        let kw_only = usize::try_from(code.kw_only_arg_count)
            .map_err(|_| fail("invalid keyword-only argument count"))?;
        let Some(varargs_index) = count
            .checked_add(kw_only)
            .filter(|&count| count <= code.var_names.len())
        else {
            return Err(fail("parameter count exceeds local variable count"));
        };
        if pos_only > count {
            return Err(fail(
                "positional-only count exceeds positional argument count",
            ));
        }
        let mut parameters = Vec::new();
        let first_default = count.saturating_sub(self.defaults.len());
        for (i, name) in code.var_names.iter().take(count).enumerate() {
            let default = i
                .checked_sub(first_default)
                .and_then(|i| self.defaults.get(i));
            parameters.push(self.parameter(name, "", default)?);
            if i + 1 == pos_only {
                parameters.push("/".to_owned());
            }
        }
        let varargs = code
            .var_names
            .get(varargs_index)
            .filter(|_| code.flags & 4 != 0);
        if let Some(name) = varargs {
            parameters.push(self.parameter(name, "*", None)?);
        } else if kw_only > 0 {
            parameters.push("*".to_owned());
        }
        for name in code.var_names.iter().skip(count).take(kw_only) {
            parameters.push(self.parameter(name, "", self.kwdefaults.get(name))?);
        }
        if let Some(name) = code
            .var_names
            .get(varargs_index + usize::from(varargs.is_some()))
            .filter(|_| code.flags & 8 != 0)
        {
            parameters.push(self.parameter(name, "**", None)?);
        }
        let return_type = self
            .annotations
            .get("return")
            .map(PythonEmitter::emit_expr)
            .transpose()?;
        Ok((parameters, return_type))
    }

    fn parameter(&self, name: &str, prefix: &str, default: Option<&Expr>) -> DecodeResult<String> {
        let mut parameter = format!("{prefix}{name}");
        let annotation = self.annotations.get(name);
        if let Some(annotation) = annotation {
            parameter.push_str(": ");
            parameter.push_str(&PythonEmitter::emit_expr(annotation)?);
        }
        if let Some(default) = default {
            parameter.push_str(if annotation.is_some() { " = " } else { "=" });
            parameter.push_str(&PythonEmitter::emit_expr(default)?);
        }
        Ok(parameter)
    }
}

fn pop_callable(stack: &mut SymbolicStack) -> DecodeResult<Expr> {
    let function = stack.pop()?;
    if is_null_marker(&function) && stack.count() > 0 {
        return stack.pop();
    }
    if stack.peek(0).is_ok_and(is_null_marker) {
        stack.pop()?;
    }
    Ok(function)
}

fn unpack_keywords(
    entries: Vec<(Option<Expr>, Expr)>,
) -> DecodeResult<(NamedValues, KeywordSequence)> {
    let mut arguments = Vec::new();
    let mut sequence = Vec::new();
    for (key, value) in entries {
        let key = key.as_ref().map(expression_text).transpose()?;
        if let Some(key) = &key {
            arguments.push((key.clone(), value.clone()));
        }
        sequence.push((key, value));
    }
    Ok((arguments, sequence))
}

fn is_code_value(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::ConstantExpr {
            value: Some(Value::Code(_))
        }
    )
}

pub(super) fn is_comprehension(code: &PythonCodeObject) -> bool {
    matches!(
        code.name.as_str(),
        "<genexpr>" | "<listcomp>" | "<setcomp>" | "<dictcomp>"
    )
}

fn decorate(mut value: Expr, decorator: Expr) -> Expr {
    match &mut value {
        Expr::FunctionExpr { decorators, .. } | Expr::ClassExpr { decorators, .. } => {
            decorators.get_or_insert_with(Vec::new).insert(0, decorator);
        }
        _ => {}
    }
    value
}

fn build_class(
    arguments: Vec<Expr>,
    keywords: NamedValues,
    type_params: &[String],
    version: (u32, u32),
) -> DecodeResult<Expr> {
    let mut arguments = arguments.into_iter();
    let function = arguments.next().ok_or_else(|| fail("missing class body"))?;
    let name = match arguments.next() {
        Some(Expr::ConstantExpr {
            value: Some(Value::String(name)),
        }) => name,
        _ => format!("{PLACEHOLDER}class"),
    };
    let mut type_params = type_params.to_vec();
    let mut bases = Vec::new();
    for base in arguments {
        match base {
            Expr::GenericBaseExpr {
                type_params: params,
            } => {
                if !params.is_empty() {
                    type_params = params;
                }
            }
            Expr::NameExpr { name } if name == ".generic_base" => {}
            base => bases.push(base),
        }
    }
    let mut body = match function {
        Expr::FunctionExpr { body, .. } => body,
        _ => Vec::new(),
    };
    strip_class_scaffolding(&mut body, version);
    Ok(Expr::ClassExpr {
        name,
        bases,
        keywords,
        body,
        decorators: None,
        type_params: (!type_params.is_empty()).then_some(type_params),
    })
}

fn strip_class_scaffolding(body: &mut Vec<Stmt>, version: (u32, u32)) {
    let start = body
        .iter()
        .take_while(|stmt| matches!(stmt, Stmt::GlobalStmt { .. } | Stmt::NonlocalStmt { .. }))
        .count();
    let mut metadata: &[&str] = &["__module__", "__qualname__"];
    if version >= (3, 13) {
        metadata = &["__module__", "__qualname__", "__firstlineno__"];
    }
    let prologue = body
        .iter()
        .skip(start)
        .zip(metadata)
        .take_while(|(stmt, key)| class_assignment(stmt, key).is_some())
        .count();
    let mut has_class_dict = false;
    if prologue == metadata.len() {
        let mut end = start + prologue;
        for (target, value) in [
            ("__type_params__", ".type_params"),
            ("__classdict__", "locals()"),
        ] {
            if body
                .get(end)
                .and_then(|stmt| class_assignment(stmt, target))
                .and_then(expression_name)
                == Some(value)
            {
                has_class_dict |= target == "__classdict__";
                end += 1;
            }
        }
        body.drain(start..end);
    }

    let returns_class_cell = matches!(
        body.last(),
        Some(Stmt::ReturnStmt { value: Some(value), .. })
            if expression_name(value) == Some("__class__")
    );
    if matches!(body.last(), Some(Stmt::ReturnStmt { .. })) {
        body.pop();
    }
    for (generated, target, value) in [
        (returns_class_cell, "__classcell__", "__class__"),
        (has_class_dict, "__classdictcell__", "__classdict__"),
    ] {
        if generated
            && body
                .last()
                .and_then(|stmt| class_assignment(stmt, target))
                .and_then(expression_name)
                == Some(value)
        {
            body.pop();
        }
    }
    if version >= (3, 13)
        && body
            .last()
            .and_then(|stmt| class_assignment(stmt, "__static_attributes__"))
            .is_some()
    {
        body.pop();
    }
}

fn class_assignment<'a>(statement: &'a Stmt, key: &str) -> Option<&'a Expr> {
    match statement {
        Stmt::AssignStmt { targets, value } if matches!(targets.as_slice(), [target] if expression_name(target) == Some(key)) => {
            Some(value)
        }
        Stmt::ExprStmt { expression } => match expression.as_ref() {
            Expr::NamedExpr { target, value } if expression_name(target) == Some(key) => {
                Some(value)
            }
            _ => None,
        },
        _ => None,
    }
}

fn first_return(body: &[Stmt]) -> Option<&Expr> {
    body.iter().find_map(|stmt| match stmt {
        Stmt::ReturnStmt { value, .. } => value.as_deref(),
        _ => None,
    })
}

fn expression_text(expr: &Expr) -> DecodeResult<String> {
    expression_name(expr).map_or_else(
        || PythonEmitter::emit_expr(expr),
        |name| Ok(name.to_owned()),
    )
}

fn sequence(value: Expr) -> Option<Vec<Expr>> {
    if let Expr::TupleExpr { elements } = value {
        Some(elements)
    } else {
        constant_elements(&value)
    }
}

fn dict_pairs(value: Expr) -> NamedValues {
    let Expr::DictExpr { entries } = value else {
        return Vec::new();
    };
    entries
        .into_iter()
        .filter_map(|(key, value)| Some((expression_name(key.as_ref()?)?.to_owned(), value)))
        .collect()
}

fn annotation_pairs(value: Expr) -> NamedValues {
    if matches!(value, Expr::DictExpr { .. }) {
        return dict_pairs(value);
    }
    let mut items = sequence(value).unwrap_or_default().into_iter();
    let mut pairs = Vec::new();
    while let Some(key) = items.next() {
        let Some(value) = items.next() else {
            break;
        };
        if let Some(key) = expression_name(&key).filter(|key| !key.is_empty()) {
            pairs.push((key.to_owned(), value));
        }
    }
    pairs
}

fn set_function_attribute(kind: i32, stack: &mut SymbolicStack) -> DecodeResult<Expr> {
    let mut function = stack.pop()?;
    let value = stack.pop()?;
    match &mut function {
        Expr::FunctionExpr {
            parameters,
            return_type,
            ..
        } => match kind {
            1 => apply_positional_defaults(parameters, value)?,
            2 => apply_keyword_defaults(parameters, value)?,
            4 => apply_annotations(parameters, return_type, value)?,
            16 => {
                if let Expr::FunctionExpr { body, .. } = value {
                    if let Some(value @ Expr::DictExpr { .. }) =
                        body.iter().find_map(|stmt| match stmt {
                            Stmt::ReturnStmt {
                                value: Some(value), ..
                            } if matches!(value.as_ref(), Expr::DictExpr { .. }) => {
                                Some(value.as_ref())
                            }
                            _ => None,
                        })
                    {
                        apply_annotations(parameters, return_type, value.clone())?;
                    }
                }
            }
            _ => {}
        },
        Expr::LambdaExpr { parameters, .. } => match kind {
            1 => apply_positional_defaults(parameters, value)?,
            2 => apply_keyword_defaults(parameters, value)?,
            _ => {}
        },
        _ => {}
    }
    Ok(function)
}

fn apply_positional_defaults(parameters: &mut [String], value: Expr) -> DecodeResult<()> {
    let values = match value {
        Expr::TupleExpr { elements } => elements,
        value => constant_elements(&value).unwrap_or_else(|| vec![value]),
    };
    let mut positions: Vec<_> = parameters
        .iter_mut()
        .take_while(|p| !p.starts_with('*'))
        .filter(|p| p.as_str() != "/")
        .collect();
    let start = positions.len().saturating_sub(values.len());
    for (parameter, default) in positions.drain(start..).zip(values) {
        if !parameter.contains('=') {
            parameter.push('=');
            parameter.push_str(&PythonEmitter::emit_expr(&default)?);
        }
    }
    Ok(())
}

fn apply_keyword_defaults(parameters: &mut [String], value: Expr) -> DecodeResult<()> {
    for (name, value) in dict_pairs(value) {
        if let Some(parameter) = parameters
            .iter_mut()
            .find(|parameter| base_name(parameter) == name && !parameter.contains('='))
        {
            parameter.push('=');
            parameter.push_str(&PythonEmitter::emit_expr(&value)?);
        }
    }
    Ok(())
}

fn apply_annotations(
    parameters: &mut [String],
    return_type: &mut Option<String>,
    value: Expr,
) -> DecodeResult<()> {
    for (name, value) in annotation_pairs(value) {
        if name == "return" {
            *return_type = Some(PythonEmitter::emit_expr(&value)?);
        } else if let Some(parameter) = parameters
            .iter_mut()
            .find(|parameter| base_name(parameter) == name && !parameter.contains(':'))
        {
            let rendered = PythonEmitter::emit_expr(&value)?;
            if let Some((name, default)) = parameter.split_once('=') {
                *parameter = format!("{name}: {rendered} = {default}");
            } else {
                parameter.push_str(": ");
                parameter.push_str(&rendered);
            }
        }
    }
    Ok(())
}

fn base_name(parameter: &str) -> &str {
    parameter
        .split([':', '='])
        .next()
        .unwrap_or_default()
        .trim()
        .trim_start_matches('*')
}

fn statements_to_expression(mut statements: Vec<Stmt>, depth: usize) -> DecodeResult<Expr> {
    if depth >= MAX_DEPTH {
        return Err(fail("lambda body nesting exceeds 64 levels"));
    }
    statements.retain(|stmt| !matches!(stmt, Stmt::ExprStmt { expression } if matches!(expression.as_ref(), Expr::ConstantExpr { .. })));
    if let [
        Stmt::IfStmt {
            condition,
            then_body,
            else_body,
        },
    ] = statements.as_slice()
    {
        if !then_body.is_empty() {
            return Ok(Expr::TernaryExpr {
                condition: condition.clone(),
                if_true: Box::new(statements_to_expression(then_body.clone(), depth + 1)?),
                if_false: Box::new(statements_to_expression(else_body.clone(), depth + 1)?),
            });
        }
    }
    if let [
        Stmt::IfStmt {
            condition,
            then_body,
            else_body,
        },
        Stmt::ReturnStmt { value, .. },
    ] = statements.as_slice()
    {
        if else_body.is_empty() {
            return Ok(Expr::TernaryExpr {
                condition: condition.clone(),
                if_true: Box::new(statements_to_expression(then_body.clone(), depth + 1)?),
                if_false: value.clone().unwrap_or_else(|| Box::new(constant(None))),
            });
        }
    }
    match statements.pop() {
        Some(Stmt::ReturnStmt {
            value: Some(value), ..
        }) => Ok(*value),
        None => Ok(constant(None)),
        _ => Err(fail("lambda body is not a single expression or return")),
    }
}
