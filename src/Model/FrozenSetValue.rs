//! Immutable set constants.

use super::python_code_object::PythonValue;

/// A Python `frozenset` constant.
#[derive(Clone, Debug)]
pub struct FrozenSetValue {
    /// Set members in decode order.
    pub items: Vec<Option<PythonValue>>,
}
