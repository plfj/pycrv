//! Slice constants.

use super::python_code_object::PythonValue;

/// A Python `slice` constant.
#[derive(Clone, Debug)]
pub struct SliceValue {
    /// Start bound, if present.
    pub start: Option<PythonValue>,
    /// Stop bound, if present.
    pub stop: Option<PythonValue>,
    /// Stride, if present.
    pub step: Option<PythonValue>,
}
