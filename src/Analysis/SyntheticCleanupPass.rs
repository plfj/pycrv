//! Removal of synthetic statements and bindings.

use crate::ast::ast_nodes::{ExceptClause, ExprNode, StmtNode, WithItem};
use crate::model::fail_fast_exception::FailFastException;

/// Cleans compiler-generated exception, context manager, and class scaffolding.
pub struct SyntheticCleanupPass;

impl SyntheticCleanupPass {
    /// Cleans a sequence and its nested statement bodies.
    pub fn clean_statements(statements: Vec<StmtNode>) -> Result<Vec<StmtNode>, FailFastException> {
        Self::clean_statements_at(statements, 0)
    }

    fn clean_statements_at(
        statements: Vec<StmtNode>,
        depth: usize,
    ) -> Result<Vec<StmtNode>, FailFastException> {
        let mut result = Vec::with_capacity(statements.len());
        for stmt in statements {
            result.push(Self::clean_statement_at(stmt, depth)?);
        }
        Ok(result)
    }

    /// Cleans nested bodies of a single statement.
    pub fn clean_statement(statement: StmtNode) -> Result<StmtNode, FailFastException> {
        Self::clean_statement_at(statement, 0)
    }

    fn clean_statement_at(
        statement: StmtNode,
        depth: usize,
    ) -> Result<StmtNode, FailFastException> {
        if depth > 64 {
            return Err(FailFastException::new(
                "statement nesting exceeds 64 levels",
                None,
            ));
        }
        let next = depth + 1;
        let clean = |body| Self::clean_statements_at(body, next);
        Ok(match statement {
            StmtNode::TryStmt {
                body,
                handlers,
                else_body,
                finally_body,
            } => Self::clean_try(body, handlers, else_body, finally_body, next)?,
            StmtNode::WithStmt {
                items,
                body,
                is_async,
            } => Self::clean_with(items, body, is_async, next)?,
            StmtNode::MatchStmt { subject, mut cases } => {
                for case in &mut cases {
                    case.body = clean(std::mem::take(&mut case.body))?;
                }
                StmtNode::MatchStmt { subject, cases }
            }
            StmtNode::IfStmt {
                condition,
                then_body,
                else_body,
            } => StmtNode::IfStmt {
                condition,
                then_body: clean(then_body)?,
                else_body: clean(else_body)?,
            },
            StmtNode::WhileStmt {
                condition,
                body,
                else_body,
            } => StmtNode::WhileStmt {
                condition,
                body: clean(body)?,
                else_body: clean(else_body)?,
            },
            StmtNode::ForStmt {
                target,
                iterator,
                body,
                else_body,
                is_async,
            } => StmtNode::ForStmt {
                target,
                iterator,
                body: clean(body)?,
                else_body: clean(else_body)?,
                is_async,
            },
            StmtNode::FunctionDefStmt {
                name,
                parameters,
                body,
                decorators,
                is_async,
                type_params,
                return_type,
            } => StmtNode::FunctionDefStmt {
                name,
                parameters,
                body: clean(body)?,
                decorators,
                is_async,
                type_params,
                return_type,
            },
            StmtNode::ClassDefStmt {
                name,
                bases,
                keywords,
                body,
                decorators,
                type_params,
            } => StmtNode::ClassDefStmt {
                name,
                bases,
                keywords,
                body: clean(body)?,
                decorators,
                type_params,
            },
            statement => statement,
        })
    }

    /// Removes statements used to clear an exception binding.
    pub fn clean_exception_variable(
        statements: Vec<StmtNode>,
        variable_name: Option<&str>,
    ) -> Vec<StmtNode> {
        let mut result = Vec::new();
        let mut statements = statements.into_iter().peekable();
        while let Some(stmt) = statements.next() {
            if let Some(variable_name) = variable_name.filter(|name| !name.is_empty()) {
                if Self::is_exception_variable_cleanup(&stmt, variable_name) {
                    continue;
                }
            } else if let Some(next) = statements.peek() {
                if let Some(assign_name) = Self::is_exception_variable_assign(&stmt) {
                    if Self::is_exception_variable_delete(next, assign_name) {
                        statements.next();
                        continue;
                    }
                }
            }
            result.push(stmt);
        }
        result
    }

    /// Removes trailing synthetic context manager exit calls.
    pub fn clean_context_manager_exit(mut statements: Vec<StmtNode>) -> Vec<StmtNode> {
        while statements
            .last()
            .is_some_and(Self::is_synthetic_context_manager_exit)
        {
            statements.pop();
        }
        statements
    }

    /// Returns whether the statement has the shape of exception binding cleanup.
    pub fn is_synthetic_exception_cleanup(
        statement: &StmtNode,
        variable_name: Option<&str>,
    ) -> bool {
        let targets = match statement {
            StmtNode::AssignStmt { targets, value }
                if matches!(**value, ExprNode::ConstantExpr { value: None }) =>
            {
                targets
            }
            StmtNode::DeleteStmt { targets } => targets,
            _ => return false,
        };
        if targets.is_empty() {
            return false;
        }
        if let Some(name) = variable_name.filter(|name| !name.is_empty()) {
            return targets.iter().any(
                |target| matches!(target, ExprNode::NameExpr { name: target } if target == name),
            );
        }
        targets
            .iter()
            .all(|target| matches!(target, ExprNode::NameExpr { .. }))
    }

    /// Returns whether the statement calls a context manager exit with empty exception details.
    pub fn is_synthetic_context_manager_exit(statement: &StmtNode) -> bool {
        if let StmtNode::ExprStmt { expression } = statement {
            if let ExprNode::CallExpr {
                function,
                arguments,
                ..
            } = expression.as_ref()
            {
                match function.as_ref() {
                    ExprNode::AttributeExpr {
                        attribute: name, ..
                    }
                    | ExprNode::NameExpr { name }
                        if matches!(name.as_str(), "__exit__" | "__aexit__") =>
                    {
                        return arguments
                            .iter()
                            .all(|a| matches!(a, ExprNode::ConstantExpr { value: None }));
                    }
                    _ => {}
                }
            }
        }
        false
    }

    fn clean_try(
        body: Vec<StmtNode>,
        handlers: Vec<ExceptClause>,
        else_body: Vec<StmtNode>,
        finally_body: Option<Vec<StmtNode>>,
        depth: usize,
    ) -> Result<StmtNode, FailFastException> {
        let clean_body = Self::clean_statements_at(body, depth)?;
        let mut clean_handlers = Vec::new();
        for mut handler in handlers {
            handler.body = Self::clean_statements_at(handler.body, depth)?;
            clean_handlers.push(handler);
        }
        let clean_else = Self::clean_statements_at(else_body, depth)?;
        let clean_finally = finally_body
            .map(|body| Self::clean_statements_at(body, depth))
            .transpose()?;
        Ok(StmtNode::TryStmt {
            body: clean_body,
            handlers: clean_handlers,
            else_body: clean_else,
            finally_body: clean_finally,
        })
    }

    fn clean_with(
        items: Vec<WithItem>,
        body: Vec<StmtNode>,
        is_async: bool,
        depth: usize,
    ) -> Result<StmtNode, FailFastException> {
        let clean_body = Self::clean_statements_at(body, depth)?;
        Ok(StmtNode::WithStmt {
            items,
            body: clean_body,
            is_async,
        })
    }

    /// Cleans a class body and removes synthesized class metadata assignments.
    pub fn clean_class_body(statements: Vec<StmtNode>) -> Result<Vec<StmtNode>, FailFastException> {
        Self::clean_class_body_at(statements, 0)
    }

    fn clean_class_body_at(
        statements: Vec<StmtNode>,
        depth: usize,
    ) -> Result<Vec<StmtNode>, FailFastException> {
        let cleaned = Self::clean_statements_at(statements, depth)?;
        let mut result = Vec::with_capacity(cleaned.len());
        for stmt in cleaned {
            if Self::is_synthetic_class_statement(&stmt) {
                continue;
            }
            result.push(stmt);
        }
        Ok(result)
    }

    fn is_synthetic_class_statement(stmt: &StmtNode) -> bool {
        if let StmtNode::AssignStmt { targets, .. } = stmt {
            if let [ExprNode::NameExpr { name }] = targets.as_slice() {
                return matches!(
                    name.as_str(),
                    "__classdict__" | "__classdictcell__" | "__classcell__" | "__type_params__"
                );
            }
        }
        false
    }

    fn is_exception_variable_cleanup(stmt: &StmtNode, variable_name: &str) -> bool {
        if let StmtNode::AssignStmt { targets, value } = stmt {
            return matches!(**value, ExprNode::ConstantExpr { value: None })
                && targets.iter().any(
                    |target| matches!(target, ExprNode::NameExpr { name } if name == variable_name),
                );
        }
        if let StmtNode::DeleteStmt { targets } = stmt {
            return targets.iter().any(
                |target| matches!(target, ExprNode::NameExpr { name } if name == variable_name),
            );
        }
        false
    }

    fn is_exception_variable_assign(stmt: &StmtNode) -> Option<&str> {
        if let StmtNode::AssignStmt { targets, value } = stmt {
            if matches!(**value, ExprNode::ConstantExpr { value: None }) {
                if let [ExprNode::NameExpr { name }] = targets.as_slice() {
                    return Some(name);
                }
            }
        }
        None
    }

    fn is_exception_variable_delete(stmt: &StmtNode, var_name: &str) -> bool {
        matches!(stmt, StmtNode::DeleteStmt { targets } if matches!(targets.as_slice(), [ExprNode::NameExpr { name }] if name == var_name))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_excessively_nested_statements() {
        let mut statement = StmtNode::PassStmt;
        for _ in 0..65 {
            statement = StmtNode::WithStmt {
                items: Vec::new(),
                body: vec![statement],
                is_async: false,
            };
        }
        assert!(SyntheticCleanupPass::clean_statement(statement).is_err());
    }
}
