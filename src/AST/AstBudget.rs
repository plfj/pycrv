//! Bounds for ASTs assembled from bytecode before they can be cloned or emitted.

use super::ast_nodes::{
    ComprehensionClause, ExprNode as Expr, PatternNode as Pattern, StmtNode as Stmt,
};
use crate::model::fail_fast_exception::FailFastException;
use crate::model::python_code_object::PythonValue;

pub(crate) const MAX_AST_BYTES: usize = 32 * 1024 * 1024;
const MAX_DEPTH: usize = 64;

pub(crate) struct AstBudget {
    remaining: usize,
}

impl AstBudget {
    pub(crate) fn new() -> Self {
        Self {
            remaining: MAX_AST_BYTES,
        }
    }

    pub(crate) fn expression_size(expr: &Expr) -> Result<usize, FailFastException> {
        let mut budget = Self::new();
        budget.expr(expr, 0)?;
        Ok(MAX_AST_BYTES - budget.remaining)
    }

    fn charge(&mut self, bytes: usize) -> Result<(), FailFastException> {
        self.remaining = self.remaining.checked_sub(bytes).ok_or_else(size_error)?;
        Ok(())
    }

    fn node<T>(&mut self, depth: usize) -> Result<(), FailFastException> {
        if depth >= MAX_DEPTH {
            return Err(FailFastException::new(
                "syntax tree nesting exceeds 64 levels",
                None,
            ));
        }
        self.charge(size_of::<T>())
    }

    pub(crate) fn statements(&mut self, body: &[Stmt]) -> Result<(), FailFastException> {
        self.body(body, 0)
    }

    fn body(&mut self, body: &[Stmt], depth: usize) -> Result<(), FailFastException> {
        for stmt in body {
            self.statement(stmt, depth)?;
        }
        Ok(())
    }

    fn expressions<'a>(
        &mut self,
        items: impl IntoIterator<Item = &'a Expr>,
        depth: usize,
    ) -> Result<(), FailFastException> {
        for item in items {
            self.expr(item, depth)?;
        }
        Ok(())
    }

    fn strings(&mut self, items: &[String]) -> Result<(), FailFastException> {
        for item in items {
            self.charge(size_of::<String>() + item.len())?;
        }
        Ok(())
    }

    fn comprehension<'a>(
        &mut self,
        values: impl IntoIterator<Item = &'a Expr>,
        clauses: &[ComprehensionClause],
        depth: usize,
    ) -> Result<(), FailFastException> {
        self.expressions(values, depth)?;
        for clause in clauses {
            self.expressions([&clause.target, &clause.iterator], depth)?;
            self.expressions(&clause.filters, depth)?;
        }
        Ok(())
    }

    fn expr(&mut self, expr: &Expr, depth: usize) -> Result<(), FailFastException> {
        self.node::<Expr>(depth)?;
        let next = depth + 1;
        match expr {
            Expr::ConstantExpr { value } => self.value(value.as_ref(), next),
            Expr::NameExpr { name } => self.charge(name.len()),
            Expr::AttributeExpr { target, attribute } => {
                self.charge(attribute.len())?;
                self.expr(target, next)
            }
            Expr::UnaryExpr { op, operand } => {
                self.charge(op.len())?;
                self.expr(operand, next)
            }
            Expr::YieldFromExpr { value: operand }
            | Expr::AwaitExpr { value: operand }
            | Expr::StarredExpr { value: operand }
            | Expr::DoubleStarredExpr { value: operand } => self.expr(operand, next),
            Expr::BinaryExpr { left, op, right } => {
                self.charge(op.len())?;
                self.expressions([left.as_ref(), right.as_ref()], next)
            }
            Expr::SubscriptExpr {
                target: left,
                index: right,
            }
            | Expr::NamedExpr {
                target: left,
                value: right,
            } => self.expressions([left.as_ref(), right.as_ref()], next),
            Expr::CompareExpr { left, comparators } => {
                self.expr(left, next)?;
                for (op, value) in comparators {
                    self.charge(op.len())?;
                    self.expr(value, next)?;
                }
                Ok(())
            }
            Expr::BoolOpExpr { op, values } => {
                self.charge(op.len())?;
                self.expressions(values, next)
            }
            Expr::ListExpr { elements }
            | Expr::TupleExpr { elements }
            | Expr::SetExpr { elements }
            | Expr::JoinedStrExpr { parts: elements } => self.expressions(elements, next),
            Expr::TernaryExpr {
                condition,
                if_true,
                if_false,
            } => self.expressions(
                [condition.as_ref(), if_true.as_ref(), if_false.as_ref()],
                next,
            ),
            Expr::CallExpr {
                function,
                arguments,
                keyword_arguments,
                keyword_sequence,
            } => {
                self.expr(function, next)?;
                self.expressions(arguments, next)?;
                for (name, value) in keyword_arguments {
                    self.charge(name.len())?;
                    self.expr(value, next)?;
                }
                for (name, value) in keyword_sequence.iter().flatten() {
                    self.charge(name.as_ref().map_or(0, String::len))?;
                    self.expr(value, next)?;
                }
                Ok(())
            }
            Expr::SliceExpr { lower, upper, step } => self.expressions(
                [lower.as_deref(), upper.as_deref(), step.as_deref()]
                    .into_iter()
                    .flatten(),
                next,
            ),
            Expr::DictExpr { entries } => self.expressions(
                entries
                    .iter()
                    .flat_map(|(key, value)| key.iter().chain([value])),
                next,
            ),
            Expr::ListCompExpr { element, clauses }
            | Expr::SetCompExpr { element, clauses }
            | Expr::GeneratorExpr { element, clauses } => {
                self.comprehension([element.as_ref()], clauses, next)
            }
            Expr::DictCompExpr {
                key,
                value,
                clauses,
            } => self.comprehension([value.as_ref(), key.as_ref()], clauses, next),
            Expr::YieldExpr { value } => self.expressions(value.as_deref(), next),
            Expr::FormattedValueExpr {
                value, format_spec, ..
            } => {
                self.expr(value, next)?;
                self.expressions(format_spec.as_deref(), next)
            }
            Expr::LambdaExpr { parameters, body } => {
                self.strings(parameters)?;
                self.expr(body, next)
            }
            Expr::FunctionExpr {
                name,
                parameters,
                body,
                decorators,
                type_params,
                return_type,
                ..
            } => {
                self.charge(name.len() + return_type.as_ref().map_or(0, String::len))?;
                self.strings(parameters)?;
                self.strings(type_params.as_deref().unwrap_or_default())?;
                self.expressions(decorators.iter().flatten(), next)?;
                self.body(body, next)
            }
            Expr::ClassExpr {
                name,
                bases,
                keywords,
                body,
                decorators,
                type_params,
            } => {
                self.charge(name.len())?;
                self.strings(type_params.as_deref().unwrap_or_default())?;
                self.expressions(bases, next)?;
                self.expressions(decorators.iter().flatten(), next)?;
                for (name, value) in keywords {
                    self.charge(name.len())?;
                    self.expr(value, next)?;
                }
                self.body(body, next)
            }
            Expr::TypeAliasExpr {
                name,
                type_params,
                value,
            } => {
                self.charge(name.len())?;
                self.strings(type_params)?;
                self.expr(value, next)
            }
            Expr::GenericBaseExpr { type_params } => self.strings(type_params),
            Expr::AssertionErrorExpr => Ok(()),
        }
    }

    fn statement(&mut self, stmt: &Stmt, depth: usize) -> Result<(), FailFastException> {
        self.node::<Stmt>(depth)?;
        let next = depth + 1;
        match stmt {
            Stmt::ExprStmt { expression } => self.expr(expression, next),
            Stmt::TypeAliasStmt {
                name,
                type_params,
                value,
            } => {
                self.charge(name.len())?;
                self.strings(type_params)?;
                self.expr(value, next)
            }
            Stmt::AssignStmt { targets, value } => {
                self.expressions(targets, next)?;
                self.expr(value, next)
            }
            Stmt::AnnotatedAssignStmt {
                target,
                annotation,
                value,
            } => {
                self.expressions([target.as_ref(), annotation.as_ref()], next)?;
                self.expressions(value.as_deref(), next)
            }
            Stmt::AugAssignStmt { target, op, value } => {
                self.charge(op.len())?;
                self.expressions([target.as_ref(), value.as_ref()], next)
            }
            Stmt::DeleteStmt { targets } => self.expressions(targets, next),
            Stmt::IfStmt {
                condition,
                then_body: body,
                else_body,
            }
            | Stmt::WhileStmt {
                condition,
                body,
                else_body,
            } => {
                self.expr(condition, next)?;
                self.body(body, next)?;
                self.body(else_body, next)
            }
            Stmt::ForStmt {
                target,
                iterator,
                body,
                else_body,
                ..
            } => {
                self.expressions([target.as_ref(), iterator.as_ref()], next)?;
                self.body(body, next)?;
                self.body(else_body, next)
            }
            Stmt::TryStmt {
                body,
                handlers,
                else_body,
                finally_body,
            } => {
                self.body(body, next)?;
                for handler in handlers {
                    self.charge(handler.variable_name.as_ref().map_or(0, String::len))?;
                    self.expressions(handler.exception_type.as_ref(), next)?;
                    self.body(&handler.body, next)?;
                }
                self.body(else_body, next)?;
                self.body(finally_body.as_deref().unwrap_or_default(), next)
            }
            Stmt::RaiseStmt { exception, from } => self.expressions(
                exception.as_deref().into_iter().chain(from.as_deref()),
                next,
            ),
            Stmt::ReturnStmt { value, .. } => self.expressions(value.as_deref(), next),
            Stmt::AssertStmt { test, message } => {
                self.expr(test, next)?;
                self.expressions(message.as_deref(), next)
            }
            Stmt::NonlocalStmt { names } | Stmt::GlobalStmt { names } => self.strings(names),
            Stmt::FunctionDefStmt {
                name,
                parameters,
                decorators,
                body,
                type_params,
                return_type,
                ..
            } => {
                self.charge(name.len() + return_type.as_ref().map_or(0, String::len))?;
                self.strings(parameters)?;
                self.strings(type_params.as_deref().unwrap_or_default())?;
                self.expressions(decorators.iter().flatten(), next)?;
                self.body(body, next)
            }
            Stmt::ClassDefStmt {
                name,
                bases,
                keywords,
                decorators,
                body,
                type_params,
            } => {
                self.charge(name.len())?;
                self.strings(type_params.as_deref().unwrap_or_default())?;
                self.expressions(bases, next)?;
                for (name, value) in keywords {
                    self.charge(name.len())?;
                    self.expr(value, next)?;
                }
                self.expressions(decorators.iter().flatten(), next)?;
                self.body(body, next)
            }
            Stmt::WithStmt { items, body, .. } => {
                for item in items {
                    self.expr(&item.context_expr, next)?;
                    self.expressions(item.optional_vars.as_ref(), next)?;
                }
                self.body(body, next)
            }
            Stmt::MatchStmt { subject, cases } => {
                self.expr(subject, next)?;
                for case in cases {
                    self.pattern(&case.pattern, next)?;
                    self.expressions(case.guard.as_ref(), next)?;
                    self.body(&case.body, next)?;
                }
                Ok(())
            }
            Stmt::ImportStmt { names } | Stmt::ImportFromStmt { names, .. } => {
                if let Stmt::ImportFromStmt {
                    module: Some(module),
                    ..
                } = stmt
                {
                    self.charge(module.len())?;
                }
                for name in names {
                    self.charge(
                        size_of_val(name)
                            + name.name.len()
                            + name.as_name.as_ref().map_or(0, String::len),
                    )?;
                }
                Ok(())
            }
            Stmt::BreakStmt | Stmt::ContinueStmt | Stmt::PassStmt => Ok(()),
        }
    }

    fn pattern(&mut self, pattern: &Pattern, depth: usize) -> Result<(), FailFastException> {
        self.node::<Pattern>(depth)?;
        let next = depth + 1;
        match pattern {
            Pattern::MatchValuePattern { value } => self.expr(value, next)?,
            Pattern::MatchOrPattern { patterns }
            | Pattern::MatchSequencePattern { patterns, .. }
            | Pattern::MatchClassPattern { patterns, .. } => {
                if let Pattern::MatchClassPattern { class_name, .. } = pattern {
                    self.expr(class_name, next)?;
                }
                for item in patterns {
                    self.pattern(item, next)?;
                }
            }
            Pattern::MatchMappingPattern { entries, rest } => {
                for (key, item) in entries {
                    self.expr(key, next)?;
                    self.pattern(item, next)?;
                }
                if let Some(rest) = rest {
                    self.pattern(rest, next)?;
                }
            }
            Pattern::MatchKeywordPattern { attribute, pattern } => {
                self.charge(attribute.len())?;
                self.pattern(pattern, next)?;
            }
            Pattern::MatchAsPattern { name, pattern } => {
                self.charge(name.len())?;
                if let Some(pattern) = pattern {
                    self.pattern(pattern, next)?;
                }
            }
            Pattern::MatchStarPattern { name } => self.charge(name.len())?,
            Pattern::MatchWildcardPattern => {}
        }
        Ok(())
    }

    fn value(
        &mut self,
        value: Option<&PythonValue>,
        depth: usize,
    ) -> Result<(), FailFastException> {
        use PythonValue as V;

        self.node::<Option<V>>(depth)?;
        match value {
            Some(V::String(text) | V::BigInteger(text)) => self.charge(text.len())?,
            Some(V::Bytes(bytes)) => self.charge(bytes.len())?,
            Some(V::SurrogateString(points)) => self.charge(size_of_val(points.as_slice()))?,
            Some(V::Tuple(items) | V::Set(items)) => {
                for item in items {
                    self.value(item.as_ref(), depth + 1)?;
                }
            }
            Some(V::FrozenSet(set)) => {
                for item in &set.items {
                    self.value(item.as_ref(), depth + 1)?;
                }
            }
            Some(V::Slice(slice)) => {
                for item in [&slice.start, &slice.stop, &slice.step] {
                    self.value(item.as_ref(), depth + 1)?;
                }
            }
            _ => {}
        }
        Ok(())
    }
}

pub(crate) fn size_error() -> FailFastException {
    FailFastException::new("syntax tree exceeds the 32 MiB construction budget", None)
}
