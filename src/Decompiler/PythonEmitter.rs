//! Emission of Python source from the syntax tree.

use std::fmt::Write as _;

use super::structural_decompiler::PLACEHOLDER;
use crate::ast::ast_nodes::{
    ComprehensionClause, ExceptClause, ExprNode, ImportAlias, MatchCase, PatternNode, StmtNode,
    WithItem,
};
use crate::model::fail_fast_exception::FailFastException;
use crate::model::python_code_object::PythonValue;

const STRING_DELIMITERS: &[&str] = &["\"", "'", "\"\"\"", "'''"];

enum FStringPart<'a> {
    Text { text: &'a str, in_spec: bool },
    Surrogates(&'a PythonValue),
    FieldStart(String),
    FieldEnd,
}

/// Emits Python source in syntax tree order.
#[derive(Default)]
pub struct PythonEmitter {
    sb: String,
    indent: usize,
    fstring_fields: usize,
}

impl PythonEmitter {
    /// Emits the given statements as Python source with LF line endings.
    pub fn emit(statements: &[StmtNode]) -> Result<String, FailFastException> {
        let mut emitter = Self::default();
        emitter.emit_statements(statements, 0)?;
        Ok(emitter.sb)
    }

    /// Emits a single Python expression.
    pub fn emit_expr(expr: &ExprNode) -> Result<String, FailFastException> {
        let mut emitter = Self::default();
        emitter.write_expr(expr, 0, 0)?;
        Ok(emitter.sb)
    }

    fn emit_statements(
        &mut self,
        statements: &[StmtNode],
        depth: usize,
    ) -> Result<(), FailFastException> {
        if statements.is_empty() {
            self.write_line("pass");
            return Ok(());
        }
        for stmt in statements {
            self.emit_statement(stmt, depth)?;
        }
        Ok(())
    }

    fn emit_statement(&mut self, stmt: &StmtNode, depth: usize) -> Result<(), FailFastException> {
        use StmtNode as S;
        guard_depth(depth)?;
        match stmt {
            S::ExprStmt { expression } => {
                self.write_indent();
                self.write_expr(expression, 1, depth)?;
            }
            S::AssignStmt { targets, value } => {
                self.write_indent();
                for target in targets {
                    self.write_expr(target, 0, depth)?;
                    self.sb.push_str(" = ");
                }
                self.write_expr(value, 1, depth)?;
            }
            S::AnnotatedAssignStmt {
                target,
                annotation,
                value,
            } => {
                self.write_indent();
                self.write_expr(target, 0, depth)?;
                self.sb.push_str(": ");
                self.write_expr(annotation, 1, depth)?;
                if let Some(value) = value {
                    self.sb.push_str(" = ");
                    self.write_expr(value, 1, depth)?;
                }
            }
            S::AugAssignStmt { target, op, value } => {
                self.write_indent();
                self.write_expr(target, 0, depth)?;
                let _ = write!(self.sb, " {op} ");
                self.write_expr(value, 1, depth)?;
            }
            S::IfStmt { .. }
            | S::WhileStmt { .. }
            | S::ForStmt { .. }
            | S::TryStmt { .. }
            | S::FunctionDefStmt { .. }
            | S::ClassDefStmt { .. }
            | S::WithStmt { .. }
            | S::MatchStmt { .. } => {
                return self.emit_compound_statement(stmt, depth);
            }
            S::RaiseStmt { exception, from } => {
                self.write_indent();
                self.sb.push_str("raise");
                if let Some(exception) = exception {
                    self.sb.push(' ');
                    self.write_expr(exception, 1, depth)?;
                    if let Some(from) = from {
                        self.sb.push_str(" from ");
                        self.write_expr(from, 1, depth)?;
                    }
                }
            }
            S::ReturnStmt { value, .. } => {
                self.write_indent();
                self.sb.push_str("return");
                if let Some(value) = value {
                    self.sb.push(' ');
                    self.write_expr(value, 1, depth)?;
                }
            }
            S::BreakStmt => {
                self.write_indent();
                self.sb.push_str("break");
            }
            S::ContinueStmt => {
                self.write_indent();
                self.sb.push_str("continue");
            }
            S::PassStmt => {
                self.write_indent();
                self.sb.push_str("pass");
            }
            S::AssertStmt { test, message } => {
                self.write_indent();
                self.sb.push_str("assert ");
                self.write_expr(test, 1, depth)?;
                if let Some(message) = message {
                    self.sb.push_str(", ");
                    self.write_expr(message, 1, depth)?;
                }
            }
            S::NonlocalStmt { names } => {
                self.write_indent();
                self.sb.push_str("nonlocal ");
                self.sb.push_str(&names.join(", "));
            }
            S::GlobalStmt { names } => {
                self.write_indent();
                self.sb.push_str("global ");
                self.sb.push_str(&names.join(", "));
            }
            S::TypeAliasStmt {
                name,
                type_params,
                value,
            } => {
                Self::guard_identifier(name)?;
                for param in type_params {
                    Self::guard_identifier(param)?;
                }
                self.write_indent();
                let _ = write!(self.sb, "type {name}");
                self.write_type_params(type_params);
                self.sb.push_str(" = ");
                self.write_expr(value, 1, depth)?;
            }
            S::DeleteStmt { targets } => {
                self.write_indent();
                self.sb.push_str("del ");
                self.write_expr_list(targets, 0, depth)?;
            }
            S::ImportStmt { names } => {
                self.write_indent();
                self.sb.push_str("import ");
                self.write_import_aliases(names);
            }
            S::ImportFromStmt {
                module,
                names,
                level,
            } => {
                self.write_indent();
                self.sb.push_str("from ");
                if *level > 0 {
                    let level = usize::try_from(*level).map_err(|error| {
                        FailFastException::new(
                            "relative import level overflow",
                            Some(Box::new(error)),
                        )
                    })?;
                    self.sb.push_str(&".".repeat(level));
                }
                if let Some(module) = module {
                    self.sb.push_str(module);
                }
                self.sb.push_str(" import ");
                self.write_import_aliases(names);
            }
        }
        self.sb.push('\n');
        Ok(())
    }

    fn emit_compound_statement(
        &mut self,
        stmt: &StmtNode,
        depth: usize,
    ) -> Result<(), FailFastException> {
        use StmtNode as S;
        match stmt {
            S::IfStmt {
                condition,
                then_body,
                else_body,
            } => self.emit_if("if ", condition, then_body, else_body, depth),
            S::WhileStmt {
                condition,
                body,
                else_body,
            } => {
                self.write_indent();
                self.sb.push_str("while ");
                self.write_expr(condition, 0, depth)?;
                self.sb.push_str(":\n");
                self.emit_nested(body, depth)?;
                self.emit_else(else_body, depth)
            }
            S::ForStmt {
                target,
                iterator,
                body,
                else_body,
                is_async,
            } => {
                self.write_indent();
                if *is_async {
                    self.sb.push_str("async ");
                }
                self.sb.push_str("for ");
                self.write_expr(target, 0, depth)?;
                self.sb.push_str(" in ");
                self.write_expr(iterator, 1, depth)?;
                self.sb.push_str(":\n");
                self.emit_nested(body, depth)?;
                self.emit_else(else_body, depth)
            }
            S::TryStmt {
                body,
                handlers,
                else_body,
                finally_body,
            } => self.emit_try(body, handlers, else_body, finally_body.as_deref(), depth),
            S::FunctionDefStmt {
                name,
                parameters,
                body,
                decorators,
                is_async,
                type_params,
                return_type,
            } => self.emit_function(
                name,
                parameters,
                body,
                decorators.as_deref(),
                *is_async,
                type_params.as_deref(),
                return_type.as_deref(),
                depth,
            ),
            S::ClassDefStmt {
                name,
                bases,
                keywords,
                body,
                decorators,
                type_params,
            } => self.emit_class(
                name,
                bases,
                keywords,
                body,
                decorators.as_deref(),
                type_params.as_deref(),
                depth,
            ),
            S::WithStmt {
                items,
                body,
                is_async,
            } => self.emit_with(items, body, *is_async, depth),
            S::MatchStmt { subject, cases } => self.emit_match(subject, cases, depth),
            _ => Err(FailFastException::new(
                "unexpected compound statement",
                None,
            )),
        }
    }

    fn emit_nested(&mut self, body: &[StmtNode], depth: usize) -> Result<(), FailFastException> {
        self.indent += 1;
        let result = self.emit_statements(body, depth + 1);
        self.indent -= 1;
        result
    }

    fn emit_else(&mut self, body: &[StmtNode], depth: usize) -> Result<(), FailFastException> {
        if !body.is_empty() {
            self.write_line("else:");
            self.emit_nested(body, depth)?;
        }
        Ok(())
    }

    fn emit_if(
        &mut self,
        keyword: &str,
        condition: &ExprNode,
        then_body: &[StmtNode],
        else_body: &[StmtNode],
        depth: usize,
    ) -> Result<(), FailFastException> {
        guard_depth(depth)?;
        self.write_indent();
        self.sb.push_str(keyword);
        self.write_expr(condition, 0, depth)?;
        self.sb.push_str(":\n");
        self.emit_nested(then_body, depth)?;
        if let [
            StmtNode::IfStmt {
                condition,
                then_body,
                else_body,
            },
        ] = else_body
        {
            self.emit_elif(condition, then_body, else_body, depth + 1)
        } else {
            self.emit_else(else_body, depth)
        }
    }

    fn emit_elif(
        &mut self,
        condition: &ExprNode,
        then_body: &[StmtNode],
        else_body: &[StmtNode],
        depth: usize,
    ) -> Result<(), FailFastException> {
        self.emit_if("elif ", condition, then_body, else_body, depth)
    }

    fn emit_try(
        &mut self,
        body: &[StmtNode],
        handlers: &[ExceptClause],
        else_body: &[StmtNode],
        finally_body: Option<&[StmtNode]>,
        depth: usize,
    ) -> Result<(), FailFastException> {
        self.write_line("try:");
        self.emit_nested(body, depth)?;
        for handler in handlers {
            self.write_indent();
            self.sb
                .push_str(if handler.is_star { "except*" } else { "except" });
            if let Some(ty) = &handler.exception_type {
                self.sb.push(' ');
                self.write_expr(ty, 0, depth)?;
                if let Some(name) = handler
                    .variable_name
                    .as_deref()
                    .filter(|name| !name.is_empty())
                {
                    Self::guard_identifier(name)?;
                    let _ = write!(self.sb, " as {name}");
                }
            }
            self.sb.push_str(":\n");
            self.emit_nested(&handler.body, depth)?;
        }
        self.emit_else(else_body, depth)?;
        if let Some(finally) = finally_body {
            self.write_line("finally:");
            self.emit_nested(finally, depth)?;
        } else if handlers.is_empty() {
            self.write_line("except:");
            self.emit_nested(&[], depth)?;
        }
        Ok(())
    }

    fn emit_function(
        &mut self,
        name: &str,
        parameters: &[String],
        body: &[StmtNode],
        decorators: Option<&[ExprNode]>,
        is_async: bool,
        type_params: Option<&[String]>,
        return_type: Option<&str>,
        depth: usize,
    ) -> Result<(), FailFastException> {
        self.emit_decorators(decorators, depth)?;
        Self::guard_identifier(name)?;
        let type_params = type_params.unwrap_or_default();
        for param in type_params {
            Self::guard_identifier(param)?;
        }
        for param in parameters {
            if param.contains(PLACEHOLDER) {
                return Err(FailFastException::new(
                    format!("internal placeholder leaked into parameter: {param}"),
                    None,
                ));
            }
        }
        self.write_indent();
        if is_async {
            self.sb.push_str("async ");
        }
        let _ = write!(self.sb, "def {name}");
        self.write_type_params(type_params);
        let _ = write!(self.sb, "({})", parameters.join(", "));
        if let Some(ret) = return_type.filter(|ret| !ret.is_empty()) {
            let _ = write!(self.sb, " -> {ret}");
        }
        self.sb.push_str(":\n");
        self.emit_nested(body, depth)
    }

    fn emit_class(
        &mut self,
        name: &str,
        bases: &[ExprNode],
        keywords: &[(String, ExprNode)],
        body: &[StmtNode],
        decorators: Option<&[ExprNode]>,
        type_params: Option<&[String]>,
        depth: usize,
    ) -> Result<(), FailFastException> {
        self.emit_decorators(decorators, depth)?;
        Self::guard_identifier(name)?;
        let type_params = type_params.unwrap_or_default();
        for param in type_params {
            Self::guard_identifier(param)?;
        }
        self.write_indent();
        let _ = write!(self.sb, "class {name}");
        self.write_type_params(type_params);
        if !bases.is_empty() || !keywords.is_empty() {
            self.sb.push('(');
            self.write_expr_list(bases, 1, depth)?;
            for (index, (kw, val)) in keywords.iter().enumerate() {
                if index > 0 || !bases.is_empty() {
                    self.sb.push_str(", ");
                }
                let _ = write!(self.sb, "{kw}=");
                self.write_expr(val, 1, depth)?;
            }
            self.sb.push(')');
        }
        self.sb.push_str(":\n");
        self.emit_nested(body, depth)
    }

    fn emit_decorators(
        &mut self,
        decorators: Option<&[ExprNode]>,
        depth: usize,
    ) -> Result<(), FailFastException> {
        for decorator in decorators.unwrap_or_default() {
            self.write_indent();
            self.sb.push('@');
            self.write_expr(decorator, 0, depth)?;
            self.sb.push('\n');
        }
        Ok(())
    }

    fn write_type_params(&mut self, type_params: &[String]) {
        if !type_params.is_empty() {
            let _ = write!(self.sb, "[{}]", type_params.join(", "));
        }
    }

    fn write_import_aliases(&mut self, names: &[ImportAlias]) {
        for (i, alias) in names.iter().enumerate() {
            if i > 0 {
                self.sb.push_str(", ");
            }
            self.sb.push_str(&alias.name);
            if let Some(name) = alias.as_name.as_deref().filter(|name| !name.is_empty()) {
                let _ = write!(self.sb, " as {name}");
            }
        }
    }

    fn emit_with(
        &mut self,
        items: &[WithItem],
        body: &[StmtNode],
        is_async: bool,
        depth: usize,
    ) -> Result<(), FailFastException> {
        self.write_indent();
        if is_async {
            self.sb.push_str("async ");
        }
        self.sb.push_str("with ");
        for (i, item) in items.iter().enumerate() {
            if i > 0 {
                self.sb.push_str(", ");
            }
            self.write_expr(&item.context_expr, 1, depth)?;
            if let Some(vars) = &item.optional_vars {
                self.sb.push_str(" as ");
                self.write_expr(vars, 0, depth)?;
            }
        }
        self.sb.push_str(":\n");
        self.emit_nested(body, depth)
    }

    fn emit_match(
        &mut self,
        subject: &ExprNode,
        cases: &[MatchCase],
        depth: usize,
    ) -> Result<(), FailFastException> {
        self.write_indent();
        self.sb.push_str("match ");
        self.write_expr(subject, 0, depth)?;
        self.sb.push_str(":\n");
        self.indent += 1;
        for case in cases {
            self.write_indent();
            self.sb.push_str("case ");
            self.emit_pattern(&case.pattern, depth + 1)?;
            if let Some(guard) = &case.guard {
                self.sb.push_str(" if ");
                self.write_expr(guard, 0, depth + 1)?;
            }
            self.sb.push_str(":\n");
            self.emit_nested(&case.body, depth + 1)?;
        }
        self.indent -= 1;
        Ok(())
    }

    fn emit_pattern(
        &mut self,
        pattern: &PatternNode,
        depth: usize,
    ) -> Result<(), FailFastException> {
        use PatternNode as P;
        guard_depth(depth)?;
        let next = depth + 1;
        match pattern {
            P::MatchWildcardPattern => self.sb.push('_'),
            P::MatchValuePattern { value } => self.write_expr(value, 0, next)?,
            P::MatchStarPattern { name } => {
                self.sb.push('*');
                self.sb.push_str(name);
            }
            P::MatchAsPattern { pattern, name } => {
                if let Some(pattern) = pattern {
                    self.emit_pattern(pattern, next)?;
                    self.sb.push_str(" as ");
                }
                self.sb.push_str(name);
            }
            P::MatchOrPattern { patterns } => self.emit_pattern_list(patterns, " | ", next)?,
            P::MatchSequencePattern { patterns, is_list } => {
                self.sb.push(if *is_list { '[' } else { '(' });
                self.emit_pattern_list(patterns, ", ", next)?;
                if !is_list && patterns.len() == 1 {
                    self.sb.push(',');
                }
                self.sb.push(if *is_list { ']' } else { ')' });
            }
            P::MatchClassPattern {
                class_name,
                patterns,
            } => {
                self.write_expr(class_name, 0, next)?;
                self.sb.push('(');
                self.emit_pattern_list(patterns, ", ", next)?;
                self.sb.push(')');
            }
            P::MatchKeywordPattern { attribute, pattern } => {
                let _ = write!(self.sb, "{attribute}=");
                self.emit_pattern(pattern, next)?;
            }
            P::MatchMappingPattern { entries, rest } => {
                self.sb.push('{');
                for (index, (key, pattern)) in entries.iter().enumerate() {
                    if index > 0 {
                        self.sb.push_str(", ");
                    }
                    self.write_expr(key, 0, next)?;
                    self.sb.push_str(": ");
                    self.emit_pattern(pattern, next)?;
                }
                if let Some(rest) = rest.as_deref() {
                    if !entries.is_empty() {
                        self.sb.push_str(", ");
                    }
                    if let P::MatchStarPattern { name } = rest {
                        self.sb.push_str("**");
                        self.sb.push_str(name);
                    } else {
                        self.emit_pattern(rest, next)?;
                    }
                }
                self.sb.push('}');
            }
        }
        Ok(())
    }

    fn emit_pattern_list(
        &mut self,
        patterns: &[PatternNode],
        sep: &str,
        depth: usize,
    ) -> Result<(), FailFastException> {
        for (index, pattern) in patterns.iter().enumerate() {
            if index > 0 {
                self.sb.push_str(sep);
            }
            self.emit_pattern(pattern, depth)?;
        }
        Ok(())
    }

    fn guard_identifier(name: &str) -> Result<(), FailFastException> {
        if name.starts_with(PLACEHOLDER) {
            return Err(FailFastException::new(
                format!("internal placeholder leaked into output: {name:?}"),
                None,
            ));
        }
        Ok(())
    }

    fn write_expr(
        &mut self,
        expr: &ExprNode,
        parent_prec: u8,
        depth: usize,
    ) -> Result<(), FailFastException> {
        guard_depth(depth)?;
        let my_prec = Self::get_precedence(expr);
        let need_parens = my_prec < parent_prec;
        if need_parens {
            self.sb.push('(');
        }
        self.write_expr_inner(expr, my_prec, depth + 1)?;
        if need_parens {
            self.sb.push(')');
        }
        Ok(())
    }

    fn write_expr_inner(
        &mut self,
        expr: &ExprNode,
        my_prec: u8,
        depth: usize,
    ) -> Result<(), FailFastException> {
        use ExprNode as E;
        match expr {
            E::ConstantExpr { value } => self.write_constant(value.as_ref(), depth)?,
            E::NameExpr { name } => {
                Self::guard_identifier(name)?;
                self.sb.push_str(name);
            }
            E::AssertionErrorExpr => self.sb.push_str("AssertionError"),
            E::UnaryExpr { op, operand } => {
                self.sb.push_str(op);
                if op == "not" {
                    self.sb.push(' ');
                }
                self.write_expr(operand, my_prec, depth)?;
            }
            E::BinaryExpr { left, op, right } => {
                let (left_prec, right_prec) = if op == "**" {
                    (my_prec + 1, my_prec - 1)
                } else {
                    (my_prec, my_prec + 1)
                };
                self.write_expr(left, left_prec, depth)?;
                let _ = write!(self.sb, " {op} ");
                self.write_expr(right, right_prec, depth)?;
            }
            E::CompareExpr { left, comparators } => {
                self.write_expr(
                    left,
                    if matches!(**left, E::CompareExpr { .. }) {
                        99
                    } else {
                        my_prec
                    },
                    depth,
                )?;
                for (op, right) in comparators {
                    let _ = write!(self.sb, " {op} ");
                    self.write_expr(
                        right,
                        if matches!(right, E::CompareExpr { .. }) {
                            99
                        } else {
                            my_prec + 1
                        },
                        depth,
                    )?;
                }
            }
            E::BoolOpExpr { op, values } => {
                for (index, value) in values.iter().enumerate() {
                    if index > 0 {
                        let _ = write!(self.sb, " {op} ");
                    }
                    self.write_expr(value, my_prec, depth)?;
                }
            }
            E::TernaryExpr {
                condition,
                if_true,
                if_false,
            } => {
                self.write_expr(if_true, my_prec + 1, depth)?;
                self.sb.push_str(" if ");
                self.write_expr(condition, my_prec + 1, depth)?;
                self.sb.push_str(" else ");
                self.write_expr(if_false, my_prec, depth)?;
            }
            E::CallExpr {
                function,
                arguments,
                keyword_arguments,
                keyword_sequence,
            } => {
                self.write_call(
                    function,
                    arguments,
                    keyword_arguments,
                    keyword_sequence.as_deref(),
                    depth,
                )?;
            }
            E::SubscriptExpr { target, index } => {
                self.write_expr(target, 16, depth)?;
                self.sb.push('[');
                match index.as_ref() {
                    E::TupleExpr { elements } if !elements.is_empty() => {
                        self.write_expr_list(elements, 2, depth)?;
                        if elements.len() == 1 {
                            self.sb.push(',');
                        }
                    }
                    _ => self.write_expr(index, 2, depth)?,
                }
                self.sb.push(']');
            }
            E::AttributeExpr { target, attribute } => {
                self.write_attribute(target, attribute, depth)?;
            }
            E::SliceExpr { lower, upper, step } => {
                if let Some(lower) = lower {
                    self.write_expr(lower, 2, depth)?;
                }
                self.sb.push(':');
                if let Some(upper) = upper {
                    self.write_expr(upper, 2, depth)?;
                }
                if let Some(step) = step {
                    self.sb.push(':');
                    self.write_expr(step, 2, depth)?;
                }
            }
            E::ListExpr { .. }
            | E::TupleExpr { .. }
            | E::SetExpr { .. }
            | E::DictExpr { .. }
            | E::ListCompExpr { .. }
            | E::SetCompExpr { .. }
            | E::DictCompExpr { .. }
            | E::GeneratorExpr { .. } => {
                self.write_collection(expr, depth)?;
            }
            E::NamedExpr { .. }
            | E::LambdaExpr { .. }
            | E::YieldExpr { .. }
            | E::YieldFromExpr { .. }
            | E::AwaitExpr { .. }
            | E::FormattedValueExpr { .. }
            | E::StarredExpr { .. }
            | E::DoubleStarredExpr { .. }
            | E::JoinedStrExpr { .. } => self.write_special_expr(expr, my_prec, depth)?,
            E::FunctionExpr { .. }
            | E::ClassExpr { .. }
            | E::TypeAliasExpr { .. }
            | E::GenericBaseExpr { .. } => {
                return Err(FailFastException::new(
                    "unresolved definition in expression",
                    None,
                ));
            }
        }
        Ok(())
    }

    fn write_attribute(
        &mut self,
        target: &ExprNode,
        attribute: &str,
        depth: usize,
    ) -> Result<(), FailFastException> {
        Self::guard_identifier(attribute)?;
        let integer = matches!(
            target,
            ExprNode::ConstantExpr {
                value: Some(
                    PythonValue::Integer(_) | PythonValue::Long(_) | PythonValue::BigInteger(_)
                ),
            }
        );
        self.write_expr(target, if integer { 18 } else { 16 }, depth)?;
        let _ = write!(self.sb, ".{attribute}");
        Ok(())
    }

    fn write_special_expr(
        &mut self,
        expr: &ExprNode,
        my_prec: u8,
        depth: usize,
    ) -> Result<(), FailFastException> {
        use ExprNode as E;
        match expr {
            E::NamedExpr { target, value } => {
                self.sb.push('(');
                self.write_expr(target, 2, depth)?;
                self.sb.push_str(" := ");
                self.write_expr(value, 1, depth)?;
                self.sb.push(')');
            }
            E::LambdaExpr { parameters, body } => {
                self.sb.push_str("lambda");
                if !parameters.is_empty() {
                    self.sb.push(' ');
                    self.sb.push_str(&parameters.join(", "));
                }
                self.sb.push_str(": ");
                self.write_expr(body, 2, depth)?;
            }
            E::YieldExpr { value } => {
                self.sb.push_str("yield");
                if let Some(value) = value {
                    self.sb.push(' ');
                    self.write_expr(value, 1, depth)?;
                }
            }
            E::YieldFromExpr { value } => {
                self.sb.push_str("yield from ");
                self.write_expr(value, my_prec, depth)?;
            }
            E::AwaitExpr { value } => {
                self.sb.push_str("await ");
                self.write_expr(value, 16, depth)?;
            }
            E::FormattedValueExpr { .. } => {
                self.write_joined_str(std::slice::from_ref(expr), depth)?;
            }
            E::StarredExpr { value } => {
                self.sb.push('*');
                self.write_expr(value, 1, depth)?;
            }
            E::DoubleStarredExpr { value } => {
                self.sb.push_str("**");
                self.write_expr(value, 1, depth)?;
            }
            E::JoinedStrExpr { parts } => self.write_joined_str(parts, depth)?,
            _ => return Err(FailFastException::new("unexpected expression", None)),
        }
        Ok(())
    }

    fn write_call(
        &mut self,
        function: &ExprNode,
        arguments: &[ExprNode],
        keyword_arguments: &[(String, ExprNode)],
        keyword_sequence: Option<&[(Option<String>, ExprNode)]>,
        depth: usize,
    ) -> Result<(), FailFastException> {
        self.write_expr(function, 16, depth)?;
        self.sb.push('(');
        self.write_expr_list(arguments, 2, depth)?;
        let mut first = arguments.is_empty();
        if let Some(sequence) = keyword_sequence {
            for (kw, val) in sequence {
                self.write_separator(&mut first, ", ");
                if let Some(kw) = kw {
                    let _ = write!(self.sb, "{kw}=");
                } else {
                    self.sb.push_str("**");
                }
                self.write_expr(val, 2, depth)?;
            }
        } else {
            for (kw, val) in keyword_arguments {
                self.write_separator(&mut first, ", ");
                let _ = write!(self.sb, "{kw}=");
                self.write_expr(val, 2, depth)?;
            }
        }
        self.sb.push(')');
        Ok(())
    }

    fn write_collection(&mut self, expr: &ExprNode, depth: usize) -> Result<(), FailFastException> {
        use ExprNode as E;
        match expr {
            E::ListExpr { elements } => {
                self.sb.push('[');
                self.write_expr_list(elements, 2, depth)?;
                self.sb.push(']');
            }
            E::TupleExpr { elements } => {
                self.sb.push('(');
                self.write_expr_list(elements, 2, depth)?;
                if elements.len() == 1 {
                    self.sb.push(',');
                }
                self.sb.push(')');
            }
            E::SetExpr { elements } if elements.is_empty() => self.sb.push_str("set()"),
            E::SetExpr { elements } => {
                self.sb.push('{');
                self.write_expr_list(elements, 2, depth)?;
                self.sb.push('}');
            }
            E::DictExpr { entries } => {
                self.sb.push('{');
                for (index, (key, value)) in entries.iter().enumerate() {
                    if index > 0 {
                        self.sb.push_str(", ");
                    }
                    if let Some(key) = key {
                        self.write_expr(key, 2, depth)?;
                        self.sb.push_str(": ");
                    } else {
                        self.sb.push_str("**");
                    }
                    self.write_expr(value, 2, depth)?;
                }
                self.sb.push('}');
            }
            E::ListCompExpr { element, clauses } => {
                self.write_comprehension('[', element, clauses, ']', depth)?;
            }
            E::SetCompExpr { element, clauses } => {
                self.write_comprehension('{', element, clauses, '}', depth)?;
            }
            E::DictCompExpr {
                key,
                value,
                clauses,
            } => {
                self.sb.push('{');
                self.write_expr(key, 2, depth)?;
                self.sb.push_str(": ");
                self.write_expr(value, 2, depth)?;
                self.write_clauses(clauses, depth)?;
                self.sb.push('}');
            }
            E::GeneratorExpr { element, clauses } => {
                self.write_comprehension('(', element, clauses, ')', depth)?;
            }
            _ => {
                return Err(FailFastException::new(
                    "unexpected collection expression",
                    None,
                ));
            }
        }
        Ok(())
    }

    fn write_comprehension(
        &mut self,
        open: char,
        element: &ExprNode,
        clauses: &[ComprehensionClause],
        close: char,
        depth: usize,
    ) -> Result<(), FailFastException> {
        self.sb.push(open);
        self.write_expr(element, 1, depth)?;
        self.write_clauses(clauses, depth)?;
        self.sb.push(close);
        Ok(())
    }

    fn write_expr_list(
        &mut self,
        values: &[ExprNode],
        precedence: u8,
        depth: usize,
    ) -> Result<(), FailFastException> {
        for (index, value) in values.iter().enumerate() {
            if index > 0 {
                self.sb.push_str(", ");
            }
            self.write_expr(value, precedence, depth)?;
        }
        Ok(())
    }

    fn write_separator(&mut self, first: &mut bool, separator: &str) {
        if !*first {
            self.sb.push_str(separator);
        }
        *first = false;
    }

    fn write_constant(
        &mut self,
        value: Option<&PythonValue>,
        depth: usize,
    ) -> Result<(), FailFastException> {
        use PythonValue as V;
        guard_depth(depth)?;
        match value {
            None => self.sb.push_str("None"),
            Some(V::Ellipsis) => self.sb.push_str("..."),
            Some(V::Bool(flag)) => self.sb.push_str(if *flag { "True" } else { "False" }),
            Some(V::String(s)) => self.write_string_literal(s),
            Some(value @ V::SurrogateString(_)) => {
                let _ = write!(self.sb, "\"{value}\"");
            }
            Some(V::Bytes(bytes)) => {
                if let Some(text) = std::str::from_utf8(bytes)
                    .ok()
                    .filter(|text| self.fstring_fields != 0 && text.is_ascii())
                {
                    self.sb.push('b');
                    self.write_string_literal(text);
                } else {
                    self.sb.push_str(&Self::format_bytes(bytes));
                }
            }
            Some(V::Float(value)) if value.is_nan() => {
                let infinity = std::hint::black_box(f64::INFINITY);
                let native_nan = infinity - f64::INFINITY;
                if value.to_bits() == native_nan.to_bits() {
                    self.sb.push_str("(1e999 - 1e999)");
                } else if value.to_bits() == (-native_nan).to_bits() {
                    self.sb.push_str("(-(1e999 - 1e999))");
                } else {
                    return Err(FailFastException::new(
                        "NaN payload has no Python literal",
                        None,
                    ));
                }
            }
            Some(V::Float(value)) => self.sb.push_str(&Self::format_double(*value)),
            Some(V::Complex { real, imag }) => {
                if real.is_nan() || imag.is_nan() {
                    return Err(FailFastException::new(
                        "NaN complex component has no Python literal",
                        None,
                    ));
                }
                self.sb.push_str(&Self::format_complex(*real, *imag));
            }
            Some(V::Slice(slice)) => {
                self.sb.push_str("slice(");
                self.write_constant(slice.start.as_ref(), depth + 1)?;
                self.sb.push_str(", ");
                self.write_constant(slice.stop.as_ref(), depth + 1)?;
                self.sb.push_str(", ");
                self.write_constant(slice.step.as_ref(), depth + 1)?;
                self.sb.push(')');
            }
            Some(V::Tuple(list)) => {
                self.sb.push('(');
                self.write_constant_list(list, depth + 1)?;
                if list.len() == 1 {
                    self.sb.push(',');
                }
                self.sb.push(')');
            }
            Some(
                V::Set(items)
                | V::FrozenSet(crate::model::frozen_set_value::FrozenSetValue { items }),
            ) => {
                if items.is_empty() {
                    return Err(FailFastException::new(
                        "empty set constant has no Python literal",
                        None,
                    ));
                }
                self.sb.push('{');
                self.write_constant_list(items, depth + 1)?;
                self.sb.push('}');
            }
            Some(V::Code(_)) => {
                return Err(FailFastException::new(
                    "unexpected code object in expression",
                    None,
                ));
            }
            Some(value) => {
                let _ = write!(self.sb, "{value}");
            }
        }
        Ok(())
    }

    fn write_constant_list(
        &mut self,
        values: &[Option<PythonValue>],
        depth: usize,
    ) -> Result<(), FailFastException> {
        for (index, value) in values.iter().enumerate() {
            if index > 0 {
                self.sb.push_str(", ");
            }
            self.write_constant(value.as_ref(), depth)?;
        }
        Ok(())
    }

    fn format_complex(real: f64, imag: f64) -> String {
        if imag == 0.0 {
            if real == 0.0 {
                // These constant expressions retain both signs after CPython folds them.
                return match (real.is_sign_negative(), imag.is_sign_negative()) {
                    (false, false) => "0.0j",
                    (false, true) => "(1.0j * -0.0j)",
                    (true, false) => "((0.0-1.0j) * -0.0j)",
                    (true, true) => "(-0.0j)",
                }
                .to_owned();
            }
            if imag.is_sign_negative() {
                return format!("(-({}+0j))", Self::format_double(-real));
            }
            return format!("({}+0j)", Self::format_double(real));
        }
        let real_repr = Self::format_double(real);
        let imag_repr = Self::format_double(imag);
        if real == 0.0 {
            return match (real.is_sign_negative(), imag.is_sign_negative()) {
                (false, false) => format!("{imag_repr}j"),
                (false, true) => format!("(0.0{imag_repr}j)"),
                (true, false) => format!("(-(0.0-{imag_repr}j))"),
                (true, true) => format!("({imag_repr}j)"),
            };
        }
        let sign = if imag >= 0.0 || !imag.is_sign_negative() {
            "+"
        } else {
            ""
        };
        format!("({real_repr}{sign}{imag_repr}j)")
    }

    fn format_double(value: f64) -> String {
        if value.is_infinite() {
            return if value.is_sign_negative() {
                "-1e999"
            } else {
                "1e999"
            }
            .to_owned();
        }
        if value == 0.0 {
            return if value.is_sign_negative() {
                "-0.0"
            } else {
                "0.0"
            }
            .to_owned();
        }
        if !(0.0001..1e17).contains(&value.abs()) {
            let repr = format!("{value:E}");
            if let Some((mantissa, exponent)) = repr.split_once('E') {
                if let Ok(exponent) = exponent.parse::<i32>() {
                    return format!("{mantissa}E{exponent:+03}");
                }
            }
            return repr;
        }
        let mut s = value.to_string();
        if !s.contains(['.', 'E', 'e']) {
            s.push_str(".0");
        }
        s
    }

    fn format_bytes(bytes: &[u8]) -> String {
        let mut sb = String::from("b'");
        for &byte in bytes {
            match byte {
                b'\\' => sb.push_str("\\\\"),
                b'\'' => sb.push_str("\\'"),
                b'\n' => sb.push_str("\\n"),
                b'\r' => sb.push_str("\\r"),
                b'\t' => sb.push_str("\\t"),
                0x20..=0x7e => sb.push(char::from(byte)),
                _ => {
                    let _ = write!(sb, "\\x{byte:02x}");
                }
            }
        }
        sb.push('\'');
        sb
    }

    fn write_string_literal(&mut self, text: &str) {
        let delimiter = if self.fstring_fields == 0 {
            "\""
        } else {
            STRING_DELIMITERS
                .iter()
                .copied()
                .find(|delimiter| fits_delimiter(text, delimiter))
                .unwrap_or("\"")
        };
        self.sb.push_str(delimiter);
        self.write_string_content(text, delimiter, None);
        self.sb.push_str(delimiter);
    }

    fn write_string_content(&mut self, text: &str, delimiter: &str, format_spec: Option<bool>) {
        let escape_quote = delimiter.len() == 1 || !fits_delimiter(text, delimiter);
        for ch in text.chars() {
            match ch {
                '\\' => self.sb.push_str("\\\\"),
                '"' | '\'' if escape_quote && delimiter.starts_with(ch) => {
                    self.sb.push('\\');
                    self.sb.push(ch);
                }
                '\n' if self.fstring_fields != 0 && delimiter.len() == 3 => self.sb.push(ch),
                '\t' if self.fstring_fields != 0 => self.sb.push(ch),
                '\n' => self.sb.push_str("\\n"),
                '\r' => self.sb.push_str("\\r"),
                '\t' => self.sb.push_str("\\t"),
                '{' | '}' if format_spec == Some(false) => {
                    self.sb.push(ch);
                    self.sb.push(ch);
                }
                '{' | '}' if format_spec == Some(true) => {
                    // Doubled braces in a format spec would open or close a replacement field.
                    let _ = write!(self.sb, "\\x{:02x}", u32::from(ch));
                }
                '\0'..='\u{1f}' | '\u{7f}' => {
                    let _ = write!(self.sb, "\\x{:02x}", u32::from(ch));
                }
                _ => self.sb.push(ch),
            }
        }
    }

    fn get_precedence(expr: &ExprNode) -> u8 {
        use ExprNode as E;
        match expr {
            E::LambdaExpr { .. } | E::YieldExpr { .. } | E::YieldFromExpr { .. } => 1,
            E::TernaryExpr { .. } => 2,
            E::BoolOpExpr { op, .. } => {
                if op == "or" {
                    3
                } else {
                    4
                }
            }
            E::UnaryExpr { op, .. } if op == "not" => 5,
            E::CompareExpr { .. } => 6,
            E::BinaryExpr { op, .. } => match op.as_str() {
                "|" => 7,
                "^" => 8,
                "&" => 9,
                "<<" | ">>" => 10,
                "+" | "-" => 11,
                "*" | "/" | "//" | "%" | "@" => 12,
                "**" => 14,
                _ => 0,
            },
            E::UnaryExpr { .. } => 13,
            E::ConstantExpr { value: Some(value) } if is_negative_literal(value) => 13,
            E::AwaitExpr { .. } => 15,
            E::CallExpr { .. } | E::SubscriptExpr { .. } | E::AttributeExpr { .. } => 16,
            E::ConstantExpr { .. }
            | E::NameExpr { .. }
            | E::AssertionErrorExpr
            | E::ListExpr { .. }
            | E::TupleExpr { .. }
            | E::DictExpr { .. }
            | E::SetExpr { .. }
            | E::ListCompExpr { .. }
            | E::SetCompExpr { .. }
            | E::DictCompExpr { .. }
            | E::GeneratorExpr { .. }
            | E::SliceExpr { .. }
            | E::StarredExpr { .. }
            | E::DoubleStarredExpr { .. }
            | E::NamedExpr { .. }
            | E::FormattedValueExpr { .. }
            | E::JoinedStrExpr { .. } => 17,
            _ => 0,
        }
    }

    fn write_clauses(
        &mut self,
        clauses: &[ComprehensionClause],
        depth: usize,
    ) -> Result<(), FailFastException> {
        for clause in clauses {
            self.sb.push_str(if clause.is_async {
                " async for "
            } else {
                " for "
            });
            self.write_expr(&clause.target, 0, depth)?;
            self.sb.push_str(" in ");
            self.write_expr(&clause.iterator, 3, depth)?;
            for (index, filter) in clause.filters.iter().enumerate() {
                let threaded = clause
                    .filter_threaded
                    .as_ref()
                    .and_then(|flags| flags.get(index))
                    .copied()
                    .unwrap_or(true);
                if !threaded {
                    self.sb.push('\n');
                    self.sb.push_str(&"    ".repeat(self.indent + 1));
                }
                self.sb.push_str(" if ");
                self.write_expr(filter, 3, depth)?;
            }
        }
        Ok(())
    }

    fn write_joined_str(
        &mut self,
        parts: &[ExprNode],
        depth: usize,
    ) -> Result<(), FailFastException> {
        let mut rendered = Vec::with_capacity(parts.len());
        for part in parts {
            self.render_fstring_part(part, false, depth, &mut rendered)?;
        }
        // Before 3.12, a replacement expression cannot contain the enclosing quote
        // delimiter. Render fields first so nested strings can choose their own quotes.
        let delimiter = STRING_DELIMITERS
            .iter()
            .copied()
            .find(|delimiter| {
                rendered.iter().all(|part| match part {
                    FStringPart::Text { text, .. } => {
                        self.fstring_fields == 0 || fits_delimiter(text, delimiter)
                    }
                    FStringPart::FieldStart(source) => fits_delimiter(source, delimiter),
                    FStringPart::FieldEnd | FStringPart::Surrogates(_) => true,
                })
            })
            .unwrap_or("\"");
        self.sb.push('f');
        self.sb.push_str(delimiter);
        for part in rendered {
            match part {
                FStringPart::Text { text, in_spec } => {
                    self.write_string_content(text, delimiter, Some(in_spec));
                }
                FStringPart::FieldStart(source) => self.sb.push_str(&source),
                FStringPart::FieldEnd => self.sb.push('}'),
                FStringPart::Surrogates(value) => {
                    let _ = write!(self.sb, "{value}");
                }
            }
        }
        self.sb.push_str(delimiter);
        Ok(())
    }

    fn render_fstring_part<'a>(
        &mut self,
        part: &'a ExprNode,
        in_spec: bool,
        depth: usize,
        rendered: &mut Vec<FStringPart<'a>>,
    ) -> Result<(), FailFastException> {
        guard_depth(depth)?;
        let (value, conversion, spec) = match part {
            ExprNode::ConstantExpr {
                value: Some(PythonValue::String(text)),
            } => {
                rendered.push(FStringPart::Text { text, in_spec });
                return Ok(());
            }
            ExprNode::ConstantExpr {
                value: Some(value @ PythonValue::SurrogateString(_)),
            } => {
                rendered.push(FStringPart::Surrogates(value));
                return Ok(());
            }
            ExprNode::FormattedValueExpr {
                value,
                conversion,
                format_spec,
            } => (
                value.as_ref(),
                conversion.as_deref(),
                format_spec.as_deref(),
            ),
            value => (value, None, None),
        };
        let field = self.sb.len();
        self.sb.push('{');
        let start = self.sb.len();
        self.fstring_fields += 1;
        let result = self.write_expr(value, 2, depth);
        self.fstring_fields -= 1;
        result?;
        if self
            .sb
            .get(start..)
            .is_some_and(|text| text.starts_with('{'))
        {
            self.sb.insert(start, ' ');
        }
        if let Some(conversion) = conversion.filter(|conversion| !conversion.is_empty()) {
            self.sb.push('!');
            self.sb.push_str(conversion);
        }
        if spec.is_some() {
            self.sb.push(':');
        }
        rendered.push(FStringPart::FieldStart(self.sb.split_off(field)));
        if let Some(spec) = spec {
            let parts = match spec {
                ExprNode::JoinedStrExpr { parts } => parts.as_slice(),
                part => std::slice::from_ref(part),
            };
            for part in parts {
                self.render_fstring_part(part, true, depth + 1, rendered)?;
            }
        }
        rendered.push(FStringPart::FieldEnd);
        Ok(())
    }

    fn write_indent(&mut self) {
        self.sb.push_str(&"    ".repeat(self.indent));
    }

    fn write_line(&mut self, line: &str) {
        self.write_indent();
        self.sb.push_str(line);
        self.sb.push('\n');
    }
}

fn is_negative_literal(value: &PythonValue) -> bool {
    match value {
        PythonValue::Integer(value) => *value < 0,
        PythonValue::Long(value) => *value < 0,
        PythonValue::BigInteger(value) => value.starts_with('-'),
        PythonValue::Float(value) => value.is_sign_negative(),
        _ => false,
    }
}

fn fits_delimiter(text: &str, delimiter: &str) -> bool {
    !text.contains(delimiter)
        && if delimiter.len() == 1 {
            !text.contains('\n')
        } else {
            let quote = if delimiter.starts_with('\'') {
                '\''
            } else {
                '"'
            };
            !text.ends_with(quote)
        }
}

fn guard_depth(depth: usize) -> Result<(), FailFastException> {
    if depth > 64 {
        return Err(FailFastException::new(
            "emission nesting exceeds 64 levels",
            None,
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{ExprNode, PythonEmitter, PythonValue, StmtNode};

    #[test]
    fn bounds_expression_emission_and_preserves_signed_zero() {
        let mut expr = ExprNode::ConstantExpr {
            value: Some(PythonValue::Float(-0.0)),
        };
        assert_eq!(PythonEmitter::emit_expr(&expr).expect("expression"), "-0.0");
        for _ in 0..65 {
            expr = ExprNode::UnaryExpr {
                op: "-".to_owned(),
                operand: Box::new(expr),
            };
        }
        assert!(PythonEmitter::emit_expr(&expr).is_err());
    }

    #[test]
    fn emits_complex_constants_with_signed_components() {
        for (real, imag, source) in [
            (0.0, 0.0, "0.0j"),
            (0.0, -0.0, "(1.0j * -0.0j)"),
            (-0.0, 0.0, "((0.0-1.0j) * -0.0j)"),
            (-0.0, -0.0, "(-0.0j)"),
            (0.0, -2.0, "(0.0-2.0j)"),
            (-0.0, 2.0, "(-(0.0-2.0j))"),
            (2.0, -0.0, "(-(-2.0+0j))"),
        ] {
            let expr = ExprNode::ConstantExpr {
                value: Some(PythonValue::Complex { real, imag }),
            };
            assert_eq!(
                PythonEmitter::emit_expr(&expr).expect("complex constant"),
                source
            );
        }
    }

    #[test]
    fn emits_elif_at_the_parent_indentation() {
        let cond = || {
            Box::new(ExprNode::NameExpr {
                name: "x".to_owned(),
            })
        };
        let inner = StmtNode::IfStmt {
            condition: cond(),
            then_body: vec![],
            else_body: vec![StmtNode::PassStmt],
        };
        let outer = StmtNode::IfStmt {
            condition: cond(),
            then_body: vec![],
            else_body: vec![inner],
        };
        assert_eq!(
            PythonEmitter::emit(&[outer]).expect("statements"),
            "if x:\n    pass\nelif x:\n    pass\nelse:\n    pass\n"
        );
    }

    #[test]
    fn emits_nested_fstrings_and_format_fields() {
        let name = |name: &str| ExprNode::NameExpr {
            name: name.to_owned(),
        };
        let field = |value, format_spec| ExprNode::FormattedValueExpr {
            value: Box::new(value),
            conversion: None,
            format_spec,
        };
        let inner = field(name("value"), Some(Box::new(field(name("width"), None))));
        let outer = field(inner, None);
        assert_eq!(
            PythonEmitter::emit_expr(&outer).unwrap(),
            "f'{f\"{value:{width}}\"}'"
        );

        let literal = ExprNode::ConstantExpr {
            value: Some(PythonValue::String("a\"b".to_owned())),
        };
        assert_eq!(
            PythonEmitter::emit_expr(&field(literal, None)).unwrap(),
            "f\"\"\"{'a\"b'}\"\"\""
        );
    }
}
