//! Symbolic evaluation stack.

use std::sync::Arc;

use crate::ast::ast_budget::{AstBudget, MAX_AST_BYTES, size_error};
use crate::ast::ast_nodes::ExprNode;
use crate::model::fail_fast_exception::FailFastException;

/// The symbolic values associated with a bytecode evaluation stack.
#[derive(Clone, Debug, Default)]
pub struct SymbolicStack {
    // Branch snapshots share values until a branch consumes or edits one.
    items: Vec<(Arc<ExprNode>, usize)>,
    bytes: usize,
}

impl SymbolicStack {
    /// Returns the number of values on the stack.
    pub fn count(&self) -> usize {
        self.items.len()
    }

    /// Removes all stack values.
    pub fn clear(&mut self) {
        self.items.clear();
        self.bytes = 0;
    }

    /// Appends a value to the top of the stack.
    pub fn push(&mut self, expr: ExprNode) {
        let bytes = AstBudget::expression_size(&expr).unwrap_or(MAX_AST_BYTES + 1);
        self.items.push((Arc::new(expr), bytes));
        self.bytes += bytes;
    }

    pub(super) fn push_checked(&mut self, expr: ExprNode) -> Result<(), FailFastException> {
        let bytes = AstBudget::expression_size(&expr)?;
        self.check_capacity(bytes)?;
        self.items.push((Arc::new(expr), bytes));
        self.bytes += bytes;
        Ok(())
    }

    fn check_capacity(&self, bytes: usize) -> Result<(), FailFastException> {
        if self.bytes.saturating_add(bytes) > MAX_AST_BYTES {
            return Err(size_error());
        }
        Ok(())
    }

    /// Removes and returns the topmost value.
    pub fn pop(&mut self) -> Result<ExprNode, FailFastException> {
        self.items
            .pop()
            .map(|(expr, bytes)| {
                self.bytes -= bytes;
                Arc::unwrap_or_clone(expr)
            })
            .ok_or_else(|| FailFastException::new("Stack underflow", None))
    }

    /// Returns the value `depth` positions below the top of the stack.
    pub fn peek(&self, depth: i32) -> Result<&ExprNode, FailFastException> {
        usize::try_from(depth)
            .ok()
            .and_then(|depth| self.items.iter().rev().nth(depth))
            .map(|(item, _)| item.as_ref())
            .ok_or_else(|| {
                FailFastException::new(
                    format!("Stack depth out of range: {depth} >= {}", self.count()),
                    None,
                )
            })
    }

    /// Exchanges the topmost value and the value `n` positions below it.
    pub fn swap(&mut self, n: i32) -> Result<(), FailFastException> {
        let count = self.count();
        let target = usize::try_from(n)
            .ok()
            .and_then(|n| count.checked_sub(1)?.checked_sub(n));
        let Some((top, target)) = count.checked_sub(1).zip(target) else {
            return Err(FailFastException::new(
                format!("Swap index out of range: {n} >= {count}"),
                None,
            ));
        };
        self.items.swap(top, target);
        Ok(())
    }

    /// Pushes a copy of the value at one-based depth `n`.
    pub fn copy(&mut self, n: i32) -> Result<(), FailFastException> {
        let count = self.count();
        let item = usize::try_from(n)
            .ok()
            .and_then(|n| count.checked_sub(n))
            .and_then(|index| self.items.get(index));
        let Some((item, bytes)) = item else {
            return Err(FailFastException::new(
                format!("Copy index out of range: {n} > {count}"),
                None,
            ));
        };
        let bytes = *bytes;
        self.check_capacity(bytes)?;
        self.items.push((Arc::clone(item), bytes));
        self.bytes += bytes;
        Ok(())
    }

    /// Removes the top `count` values and returns them in original stack order.
    pub fn pop_count(&mut self, count: i32) -> Result<Vec<ExprNode>, FailFastException> {
        let size = self.count();
        let Some(start) = usize::try_from(count)
            .ok()
            .and_then(|count| size.checked_sub(count))
        else {
            return Err(FailFastException::new(
                format!("Cannot pop {count} items from stack of {size}"),
                None,
            ));
        };
        Ok(self
            .items
            .drain(start..)
            .map(|(item, bytes)| {
                self.bytes -= bytes;
                Arc::unwrap_or_clone(item)
            })
            .collect())
    }

    /// Restores values from a saved evaluation stack.
    pub fn restore_from(&mut self, other: &Self) {
        self.items.clone_from(&other.items);
        self.bytes = other.bytes;
    }

    pub(super) fn update(
        &mut self,
        depth: usize,
        edit: impl FnOnce(&mut ExprNode),
    ) -> Result<(), FailFastException> {
        let Some((item, bytes)) = self.items.iter_mut().rev().nth(depth) else {
            return Ok(());
        };
        edit(Arc::make_mut(item));
        let measured = AstBudget::expression_size(item);
        self.bytes -= *bytes;
        *bytes = measured.as_ref().copied().unwrap_or(MAX_AST_BYTES + 1);
        self.bytes += *bytes;
        measured?;
        self.check_capacity(0)
    }
}

#[cfg(test)]
mod tests {
    use super::{ExprNode, SymbolicStack};

    #[test]
    fn invalid_depths_do_not_change_the_stack() {
        let mut stack = SymbolicStack::default();
        assert!(stack.pop().is_err());
        stack.push(ExprNode::NameExpr {
            name: "top".to_owned(),
        });
        assert!(stack.peek(-1).is_err());
        assert!(stack.copy(0).is_err());
        assert!(stack.swap(i32::MAX).is_err());
        assert!(stack.pop_count(-1).is_err());
        assert_eq!(stack.count(), 1);
        assert!(matches!(stack.pop(), Ok(ExprNode::NameExpr { name }) if name == "top"));
    }

    #[test]
    fn bounds_expression_growth_before_emission_or_copying() {
        let mut stack = SymbolicStack::default();
        stack.push(ExprNode::NameExpr {
            name: "x".to_owned(),
        });
        for depth in 1..=64 {
            let operand = Box::new(stack.pop().expect("operand"));
            let result = stack.push_checked(ExprNode::UnaryExpr {
                op: "-".to_owned(),
                operand,
            });
            assert_eq!(result.is_ok(), depth < 64);
        }
        assert_eq!(stack.count(), 0);
    }
}
