//! Errors that halt decompilation.

use std::error::Error;
use std::fmt;

/// An invalid operation that requires halting decompilation.
#[derive(Debug)]
pub struct FailFastException {
    message: String,
    inner: Option<Box<dyn Error + Send + Sync>>,
}

impl FailFastException {
    /// Creates an error with a diagnostic message and an optional underlying cause.
    pub fn new(message: impl Into<String>, inner: Option<Box<dyn Error + Send + Sync>>) -> Self {
        Self {
            message: message.into(),
            inner,
        }
    }
}

impl fmt::Display for FailFastException {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.message)
    }
}

impl Error for FailFastException {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        self.inner
            .as_deref()
            .map(|inner| inner as &(dyn Error + 'static))
    }
}
