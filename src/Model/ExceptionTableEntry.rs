//! Protected ranges and exception handler targets.

/// A half-open protected bytecode range and its handler.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExceptionTableEntry {
    /// First protected instruction offset.
    pub start: i32,
    /// First offset outside the protected range.
    pub end: i32,
    /// Handler instruction offset.
    pub target: i32,
    /// Value stack depth to restore.
    pub depth: i32,
    /// Whether to push the last instruction offset.
    pub last_i: bool,
}

impl ExceptionTableEntry {
    /// Returns whether this entry protects the given offset.
    pub fn encloses(&self, offset: i32) -> bool {
        offset >= self.start && offset < self.end
    }
}

#[cfg(test)]
mod tests {
    use super::ExceptionTableEntry;

    #[test]
    fn protects_a_half_open_range() {
        let entry = ExceptionTableEntry {
            start: 2,
            end: 6,
            target: 8,
            depth: 0,
            last_i: false,
        };
        assert!(!entry.encloses(1));
        assert!(entry.encloses(2));
        assert!(entry.encloses(5));
        assert!(!entry.encloses(6));
    }
}
