//! Calls, function attributes, and nested code objects.

use std::collections::BTreeMap;

use super::annotations::is_format_guard;
use super::instruction_execution::{call, constant_elements, is_null_marker, unary};
use super::structural_decompiler::{
    DecodeResult, MAX_DEPTH, PLACEHOLDER, StructuralDecompiler, constant, expression_name, fail,
    is_none,
};
use super::symbolic_stack::SymbolicStack;
use crate::ast::ast_budget::AstBudget;
use crate::ast::ast_nodes::{
    ExprNode as Expr, Parameter, ParameterStars, StmtNode as Stmt, TypeParameter,
};
use crate::model::op_codes::OpCodes as Op;
use crate::model::python_code_object::{PythonCodeObject, PythonValue as Value};
use crate::model::python_instruction::PythonInstruction as Instruction;

type NamedValues = Vec<(String, Expr)>;
type KeywordSequence = Vec<(Option<String>, Expr)>;
// CPython 3.10+ packs arguments when a call would place more than this
// many items on the stack. An explicit keyword needs two slots.
const CALL_STACK_USE_GUIDELINE: usize = 30;
const GENERIC_PARAMETERS_PREFIX: &str = "<generic parameters of ";
const SET_TYPEPARAM_DEFAULT: i32 = 5;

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
                let Some(Value::Tuple(items)) = &ins.arg_val else {
                    return Err(fail("KW_NAMES operand is not a tuple"));
                };
                let mut names = Vec::new();
                let mut budget = AstBudget::new();
                for item in items {
                    let Some(Value::String(name)) = item else {
                        return Err(fail("keyword argument name is not a string"));
                    };
                    budget.collection_items(1, size_of::<String>() + name.len())?;
                    names.push(name.clone());
                }
                self.active_kw_names = Some(names);
                return Ok(());
            }
            Op::CALL => {
                let names = self.active_kw_names.take().unwrap_or_default();
                self.build_call(index, arg, names, stack)?
            }
            Op::LEGACY_CALL_FUNCTION_KW => {
                let names = sequence(stack.pop()?)?
                    .unwrap_or_default()
                    .into_iter()
                    .map(|item| match item {
                        Expr::ConstantExpr {
                            value: Some(Value::String(name)),
                        } => Ok(name),
                        _ => Err(fail("keyword argument name is not a string")),
                    })
                    .collect::<DecodeResult<_>>()?;
                self.build_call(index, arg, names, stack)?
            }
            Op::CALL_FUNCTION_EX => self.build_unpacked_call(arg, stack)?,
            Op::MAKE_FUNCTION => self.make_function(index, arg, stack)?,
            Op::SET_FUNCTION_ATTRIBUTE => set_function_attribute(arg, stack, self)?,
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
        if self.version >= (3, 13)
            && keywords.is_empty()
            && stack.peek(1).is_ok_and(is_generic_wrapper)
            && stack.peek(0).is_ok_and(|value| !is_null_marker(value))
        {
            // Generic functions with ordinary defaults use the implicit
            // argument slot for the first defaults object on 3.13+.
            arguments.insert(0, stack.pop()?);
        }
        let function = if argc == 0
            && self.version >= (3, 11)
            && matches!(stack.peek(1), Ok(Expr::ConstantExpr { value: Some(Value::Code(code)) }) if is_comprehension(code))
            && stack.peek(0).is_ok_and(|slot| !is_null_marker(slot))
        {
            // The comprehension's outer iterator occupies the implicit call slot.
            arguments.push(stack.pop()?);
            stack.pop()?
        } else {
            pop_callable(stack)?
        };
        if is_generic_wrapper(&function) && keywords.is_empty() {
            return finish_generic_call(&function, arguments);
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
        if argc == 0
            && matches!(function, Expr::FunctionExpr { .. } | Expr::ClassExpr { .. })
            && stack.count() > 0
        {
            return Ok(decorate(function, stack.pop()?));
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
        let (args, load_index) = stack.pop_with_load_index()?;
        let function = Box::new(pop_callable(stack)?);
        let keyword_sequence = match mapping {
            Some(Expr::KeywordMappingExpr { entries }) => Some(unpack_keywords(entries)?),
            // On 3.9+, an unmerged map contains explicit keywords. Earlier
            // compilers can use the same map directly for a sole ** argument.
            Some(Expr::DictExpr { entries }) if self.version >= (3, 9) => {
                Some(unpack_keywords(entries)?)
            }
            Some(mapping) => Some(vec![(None, mapping)]),
            None => None,
        };
        let can_omit_positional_splat = keyword_sequence.as_ref().is_some_and(|keywords| {
            keywords.iter().any(|(name, _)| name.is_none())
                || (self.version >= (3, 10) && keywords.len() > CALL_STACK_USE_GUIDELINE / 2)
        });
        let arguments = match args {
            Expr::TupleExpr { elements } if !elements.is_empty() || can_omit_positional_splat => {
                elements
            }
            Expr::ConstantExpr {
                value: Some(Value::Tuple(items)),
            } if can_omit_positional_splat
                && load_index.is_some_and(|index| {
                    self.compiler_artifacts.is_packed_positional_tuple(index)
                }) =>
            {
                items.into_iter().map(constant).collect()
            }
            Expr::ConstantExpr {
                value: Some(Value::Tuple(ref items)),
            } if items.is_empty()
                && can_omit_positional_splat
                && load_index.is_some_and(|index| {
                    self.compiler_artifacts
                        .is_implicit_empty_tuple(index, self.version)
                }) =>
            {
                Vec::new()
            }
            // Preserve an empty splat if omitting it would compile to CALL.
            args => vec![Expr::StarredExpr {
                value: Box::new(args),
            }],
        };
        Ok(Expr::CallExpr {
            function,
            arguments,
            keyword_arguments: Vec::new(),
            keyword_sequence,
        })
    }

    fn make_function(
        &self,
        index: usize,
        flags: i32,
        stack: &mut SymbolicStack,
    ) -> DecodeResult<Expr> {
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
        let attributes = FunctionAttributes::pop(flags, stack, self)?;
        let Expr::ConstantExpr {
            value: Some(Value::Code(code)),
        } = code_value
        else {
            return Err(fail("MAKE_FUNCTION operand is not a code object"));
        };
        if is_comprehension(&code) {
            return Ok(constant(Some(Value::Code(code))));
        }
        let mut child = self.child(&code);
        child.in_type_param_default = self.makes_type_param_default(index);
        let mut body = child.decompile()?;
        let (parameters, return_type) = attributes.parameter_list(&code)?;
        if code.name == "<lambda>" {
            return Ok(Expr::LambdaExpr {
                parameters,
                body: Box::new(statements_to_expression(body, 0)?),
            });
        }
        let is_generator = code.flags & (0x20 | 0x200) != 0;
        if !child.is_class_body()
            && !child.in_type_param_default
            && matches!(body.last(), Some(Stmt::ReturnStmt { value, from_return_const }) if value.as_deref().is_none_or(is_none) && (*from_return_const || is_generator))
        {
            body.pop();
        }
        if is_generator && body.is_empty() {
            child.restore_empty_generator(&mut body)?;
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

    fn makes_type_param_default(&self, index: usize) -> bool {
        if self.version < (3, 13) || !self.code.name.starts_with(GENERIC_PARAMETERS_PREFIX) {
            return false;
        }
        let end = self.instrs.len();
        let mut next = self.skip_transparent(index + 1, end);
        // The deferred evaluator can carry a closure and a format default.
        for _ in 0..2 {
            if self.op(next) != Some(Op::SET_FUNCTION_ATTRIBUTE) {
                break;
            }
            next = self.skip_transparent(next + 1, end);
        }
        self.op(next) == Some(Op::CALL_INTRINSIC_2) && self.arg(next) == Some(SET_TYPEPARAM_DEFAULT)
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
                let name =
                    expression_name(&value).ok_or_else(|| fail("invalid type parameter name"))?;
                let stars = match arg {
                    8 => ParameterStars::Two,
                    9 => ParameterStars::One,
                    _ => ParameterStars::None,
                };
                self.remember_type_param(name, stars, None)?;
                value
            }
            10 => {
                let type_params = self.resolve_type_params(&value)?;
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
                    type_params: self.resolve_type_params(params)?,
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
        if arg == SET_TYPEPARAM_DEFAULT && self.version >= (3, 13) {
            return self.set_type_param_default(stack);
        }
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
            let resolved = self.resolve_type_params(params)?;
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
            let name =
                expression_name(&second).ok_or_else(|| fail("invalid type parameter name"))?;
            let bound = match &first {
                Expr::FunctionExpr { body, .. } => first_return(body),
                expr => Some(expr),
            };
            self.remember_type_param(name, ParameterStars::None, bound)?;
            stack.push_checked(second)?;
        }
        Ok(())
    }

    fn set_type_param_default(&mut self, stack: &mut SymbolicStack) -> DecodeResult<()> {
        let evaluator = stack.pop()?;
        let value = stack.pop()?;
        let name = expression_name(&value).ok_or_else(|| fail("invalid type parameter name"))?;
        let Expr::FunctionExpr {
            name: evaluator_name,
            mut body,
            ..
        } = evaluator
        else {
            return Err(fail("invalid type parameter default evaluator"));
        };
        if evaluator_name != name {
            return Err(fail("type parameter default evaluator has the wrong name"));
        }
        if self.version >= (3, 14) {
            if !body
                .first()
                .is_some_and(|stmt| is_format_guard(stmt, ".format"))
            {
                return Err(fail("unrecognized type parameter default format guard"));
            }
            body.remove(0);
        }
        if body.is_empty() {
            return Err(fail("missing type parameter default value"));
        }
        let parameter = self
            .type_params
            .iter_mut()
            .find(|param| param.name == name && param.default.is_none())
            .ok_or_else(|| fail("missing type parameter for default value"))?;
        let default = statements_to_expression(body, 0)?;
        if parameter.stars != ParameterStars::One && matches!(default, Expr::StarredExpr { .. }) {
            return Err(fail("invalid variadic type parameter default"));
        }
        self.type_param_budget.expression(&default)?;
        parameter.default = Some(Box::new(default));
        stack.push_checked(value)
    }

    fn remember_type_param(
        &mut self,
        name: &str,
        stars: ParameterStars,
        bound: Option<&Expr>,
    ) -> DecodeResult<()> {
        if !self.type_params.iter().any(|param| param.name == name) {
            self.type_param_budget
                .type_parameter(name, bound, None, 0)?;
            self.type_params.push(TypeParameter {
                name: name.to_owned(),
                stars,
                bound: bound.cloned().map(Box::new),
                default: None,
            });
        }
        Ok(())
    }

    fn resolve_type_params(&self, params: &Expr) -> DecodeResult<Vec<TypeParameter>> {
        let Expr::TupleExpr { elements } = params else {
            return Ok(Vec::new());
        };
        let mut budget = AstBudget::new();
        let mut resolved = Vec::new();
        for name in elements.iter().filter_map(expression_name) {
            let parameter = self.type_params.iter().find(|param| param.name == name);
            budget.type_parameter(
                name,
                parameter.and_then(|param| param.bound.as_deref()),
                parameter.and_then(|param| param.default.as_deref()),
                0,
            )?;
            resolved.push(parameter.cloned().unwrap_or_else(|| TypeParameter {
                name: name.to_owned(),
                stars: ParameterStars::None,
                bound: None,
                default: None,
            }));
        }
        Ok(resolved)
    }
}

impl FunctionAttributes {
    fn pop(
        flags: i32,
        stack: &mut SymbolicStack,
        scope: &StructuralDecompiler<'_>,
    ) -> DecodeResult<Self> {
        if flags & 8 != 0 && stack.count() > 0 {
            stack.pop()?;
        }
        let annotations = if flags & 4 != 0 && stack.count() > 0 {
            decoded_annotations(stack.pop()?, scope)?
                .into_iter()
                .collect()
        } else {
            BTreeMap::new()
        };
        let kwdefaults = if flags & 2 != 0 && stack.count() > 0 {
            dict_pairs(stack.pop()?).into_iter().collect()
        } else {
            BTreeMap::new()
        };
        let defaults = if flags & 1 != 0 && stack.count() > 0 {
            sequence(stack.pop()?)?.unwrap_or_default()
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
    ) -> DecodeResult<(Vec<Parameter>, Option<Box<Expr>>)> {
        let count = usize::try_from(code.arg_count)
            .map_err(|_| fail("invalid positional argument count"))?;
        let pos_only = usize::try_from(code.pos_only_arg_count)
            .map_err(|_| fail("invalid positional-only argument count"))?;
        let kw_only = usize::try_from(code.kw_only_arg_count)
            .map_err(|_| fail("invalid keyword-only argument count"))?;
        let has_varargs = code.flags & 4 != 0;
        let has_varkwargs = code.flags & 8 != 0;
        if pos_only > count {
            return Err(fail(
                "positional-only count exceeds positional argument count",
            ));
        }
        let invalid_count = || fail("parameter count exceeds local variable count");
        let (positional, remaining) = code
            .var_names
            .split_at_checked(count)
            .ok_or_else(invalid_count)?;
        let (keyword_only, variadic) = remaining
            .split_at_checked(kw_only)
            .ok_or_else(invalid_count)?;
        let mut variadic = variadic.iter();
        let varargs = has_varargs
            .then(|| variadic.next().ok_or_else(invalid_count))
            .transpose()?;
        let varkwargs = has_varkwargs
            .then(|| variadic.next().ok_or_else(invalid_count))
            .transpose()?;
        let mut budget = AstBudget::new();
        budget.collection_items(
            usize::from(pos_only > 0) + usize::from(!has_varargs && kw_only > 0),
            size_of::<Parameter>(),
        )?;
        let mut parameters = Vec::new();
        let first_default = count.saturating_sub(self.defaults.len());
        for (i, name) in positional.iter().enumerate() {
            let default = i
                .checked_sub(first_default)
                .and_then(|i| self.defaults.get(i));
            parameters.push(self.parameter(name, ParameterStars::None, default, &mut budget)?);
            if i + 1 == pos_only {
                parameters.push(Parameter::PositionalOnlySeparator);
            }
        }
        if let Some(name) = varargs {
            parameters.push(self.parameter(name, ParameterStars::One, None, &mut budget)?);
        } else if kw_only > 0 {
            parameters.push(Parameter::KeywordOnlySeparator);
        }
        for name in keyword_only {
            parameters.push(self.parameter(
                name,
                ParameterStars::None,
                self.kwdefaults.get(name),
                &mut budget,
            )?);
        }
        if let Some(name) = varkwargs {
            parameters.push(self.parameter(name, ParameterStars::Two, None, &mut budget)?);
        }
        let return_type = self.annotations.get("return");
        if let Some(annotation) = return_type {
            budget.expression(annotation)?;
        }
        Ok((parameters, return_type.cloned().map(Box::new)))
    }

    fn parameter(
        &self,
        name: &str,
        stars: ParameterStars,
        default: Option<&Expr>,
        budget: &mut AstBudget,
    ) -> DecodeResult<Parameter> {
        let annotation = self.annotations.get(name);
        budget.parameter(name, annotation, default, 0)?;
        Ok(Parameter::Named {
            name: name.to_owned(),
            stars,
            annotation: annotation.cloned().map(Box::new),
            default: default.cloned().map(Box::new),
        })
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

fn is_generic_wrapper(value: &Expr) -> bool {
    matches!(value, Expr::FunctionExpr { name, .. } if name.starts_with(GENERIC_PARAMETERS_PREFIX))
}

fn finish_generic_call(function: &Expr, defaults: Vec<Expr>) -> DecodeResult<Expr> {
    let Expr::FunctionExpr {
        parameters, body, ..
    } = function
    else {
        return Err(fail("invalid generic parameter scope"));
    };
    if parameters.len() != defaults.len() {
        return Err(fail("invalid generic parameter scope arguments"));
    }
    let mut result = first_return(body)
        .cloned()
        .ok_or_else(|| fail("missing generic parameter scope result"))?;
    if !defaults.is_empty() {
        let Expr::FunctionExpr { parameters, .. } = &mut result else {
            return Err(fail("generic defaults apply only to functions"));
        };
        for value in defaults {
            match value {
                Expr::DictExpr { .. } => apply_keyword_defaults(parameters, value),
                Expr::TupleExpr { .. }
                | Expr::ConstantExpr {
                    value: Some(Value::Tuple(_)),
                } => apply_positional_defaults(parameters, value)?,
                _ => return Err(fail("invalid defaults for a generic function")),
            }
        }
    }
    Ok(result)
}

fn unpack_keywords(entries: Vec<(Option<Expr>, Expr)>) -> DecodeResult<KeywordSequence> {
    // The symbolic stack already charged for these values and their keys.
    entries
        .into_iter()
        .map(|(key, value)| match key {
            Some(Expr::ConstantExpr {
                value: Some(Value::String(name)),
            }) => Ok((Some(name), value)),
            Some(_) => Err(fail("keyword argument name is not a string")),
            None => Ok((None, value)),
        })
        .collect()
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
    type_params: &[TypeParameter],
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
    strip_class_scaffolding(&mut body, version)?;
    Ok(Expr::ClassExpr {
        name,
        bases,
        keywords,
        body,
        decorators: None,
        type_params: (!type_params.is_empty()).then_some(type_params),
    })
}

fn strip_class_scaffolding(body: &mut Vec<Stmt>, version: (u32, u32)) -> DecodeResult<()> {
    // Deferred annotations without an initializer can be inserted before the
    // compiler's class metadata assignments during recovery.
    let start = body
        .iter()
        .take_while(|stmt| {
            matches!(
                stmt,
                Stmt::GlobalStmt { .. }
                    | Stmt::NonlocalStmt { .. }
                    | Stmt::AnnotatedAssignStmt { value: None, .. }
            )
        })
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
        if body
            .get(end)
            .and_then(|stmt| class_assignment(stmt, "__type_params__"))
            .and_then(expression_name)
            == Some(".type_params")
        {
            end += 1;
        }
        if body
            .get(end)
            .and_then(|stmt| class_assignment(stmt, "__classdict__"))
            .is_some_and(is_locals_call)
        {
            has_class_dict = true;
            end += 1;
        }
        body.drain(start..end);
    }
    strip_class_epilogue(body, version, has_class_dict, 0)
}

fn strip_class_epilogue(
    body: &mut Vec<Stmt>,
    version: (u32, u32),
    has_class_dict: bool,
    depth: usize,
) -> DecodeResult<()> {
    if depth >= MAX_DEPTH {
        return Err(fail("class epilogue nesting exceeds 64 levels"));
    }
    // A class cannot return in source. The compiler can duplicate the class
    // epilogue at the ends of the last conditional's arms.
    if let Some(Stmt::IfStmt {
        then_body,
        else_body,
        ..
    }) = body.last_mut()
    {
        strip_class_epilogue(then_body, version, has_class_dict, depth + 1)?;
        return strip_class_epilogue(else_body, version, has_class_dict, depth + 1);
    }
    let Some(Stmt::ReturnStmt { value, .. }) = body.last() else {
        return Ok(());
    };
    let returns_class_cell = value.as_deref().and_then(expression_name) == Some("__class__");
    if !returns_class_cell && !value.as_deref().is_none_or(is_none) {
        return Err(fail("invalid class epilogue return value"));
    }
    body.pop();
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
    Ok(())
}

fn is_locals_call(value: &Expr) -> bool {
    matches!(value, Expr::CallExpr { function, arguments, keyword_arguments, keyword_sequence: None }
        if matches!(function.as_ref(), Expr::NameExpr { name } if name == "locals")
            && arguments.is_empty() && keyword_arguments.is_empty())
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

fn sequence(value: Expr) -> DecodeResult<Option<Vec<Expr>>> {
    if let Expr::TupleExpr { elements } = value {
        Ok(Some(elements))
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

fn annotation_pairs(value: Expr) -> DecodeResult<NamedValues> {
    if matches!(value, Expr::DictExpr { .. }) {
        return Ok(dict_pairs(value));
    }
    let mut items = sequence(value)?.unwrap_or_default().into_iter();
    let mut pairs = Vec::new();
    while let Some(key) = items.next() {
        let Some(value) = items.next() else {
            break;
        };
        if let Some(key) = expression_name(&key).filter(|key| !key.is_empty()) {
            pairs.push((key.to_owned(), value));
        }
    }
    Ok(pairs)
}

fn decoded_annotations(value: Expr, scope: &StructuralDecompiler<'_>) -> DecodeResult<NamedValues> {
    annotation_pairs(value)?
        .into_iter()
        .map(|(name, value)| Ok((name, scope.annotation_value(value)?)))
        .collect()
}

fn set_function_attribute(
    kind: i32,
    stack: &mut SymbolicStack,
    scope: &StructuralDecompiler<'_>,
) -> DecodeResult<Expr> {
    let mut function = stack.pop()?;
    let value = stack.pop()?;
    match &mut function {
        Expr::FunctionExpr {
            parameters,
            return_type,
            ..
        } => match kind {
            1 if scope.code.name.starts_with(GENERIC_PARAMETERS_PREFIX)
                && matches!(&value, Expr::NameExpr { name } if name == ".defaults") => {}
            1 => apply_positional_defaults(parameters, value)?,
            2 => apply_keyword_defaults(parameters, value),
            4 => apply_annotations(parameters, return_type, value, scope)?,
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
                        apply_annotations(parameters, return_type, value.clone(), scope)?;
                    }
                }
            }
            _ => {}
        },
        Expr::LambdaExpr { parameters, .. } => match kind {
            1 => apply_positional_defaults(parameters, value)?,
            2 => apply_keyword_defaults(parameters, value),
            _ => {}
        },
        _ => {}
    }
    Ok(function)
}

fn apply_positional_defaults(parameters: &mut [Parameter], value: Expr) -> DecodeResult<()> {
    let values = match value {
        Expr::TupleExpr { elements } => elements,
        value => constant_elements(&value)?.unwrap_or_else(|| vec![value]),
    };
    AstBudget::new().collection_items(parameters.len(), size_of::<&mut Option<Box<Expr>>>())?;
    let mut positions: Vec<_> = parameters
        .iter_mut()
        .map_while(|parameter| match parameter {
            Parameter::Named {
                stars: ParameterStars::None,
                default,
                ..
            } => Some(Some(default)),
            Parameter::PositionalOnlySeparator => Some(None),
            _ => None,
        })
        .flatten()
        .collect();
    let start = positions.len().saturating_sub(values.len());
    for (default, value) in positions.drain(start..).zip(values) {
        if default.is_none() {
            *default = Some(Box::new(value));
        }
    }
    Ok(())
}

fn apply_keyword_defaults(parameters: &mut [Parameter], value: Expr) {
    for (name, value) in dict_pairs(value) {
        if let Some(Parameter::Named { default, .. }) = parameters.iter_mut().find(|parameter| {
            matches!(parameter, Parameter::Named { name: param, stars: ParameterStars::None, default: None, .. } if *param == name)
        }) {
            *default = Some(Box::new(value));
        }
    }
}

fn apply_annotations(
    parameters: &mut [Parameter],
    return_type: &mut Option<Box<Expr>>,
    value: Expr,
    scope: &StructuralDecompiler<'_>,
) -> DecodeResult<()> {
    for (name, value) in decoded_annotations(value, scope)? {
        if name == "return" {
            *return_type = Some(Box::new(value));
        } else if let Some(Parameter::Named { annotation, .. }) = parameters.iter_mut().find(|parameter| {
            matches!(parameter, Parameter::Named { name: param, annotation: None, .. } if *param == name)
        }) {
            *annotation = Some(Box::new(value));
        }
    }
    Ok(())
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
