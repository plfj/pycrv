//! Decoded Python bytecode instructions.

use std::fmt;

use super::python_code_object::PythonValue;

/// An instruction from a decoded code object.
#[derive(Clone, Debug)]
pub struct PythonInstruction {
    /// Instruction offset in bytes.
    pub offset: i32,
    /// Normalized numeric opcode.
    pub op_code: i32,
    /// Original instruction mnemonic.
    pub op_name: String,
    /// Encoded operand, if present.
    pub op_arg: Option<i32>,
    /// Resolved operand, if present.
    pub arg_val: Option<PythonValue>,
    /// Operand representation from the disassembler.
    pub arg_repr: Option<String>,
    /// Resolved jump destination.
    pub target_offset: Option<i32>,
    /// Whether another instruction can jump here.
    pub is_jump_target: bool,
    /// Source line that begins here, if any.
    pub starts_line: Option<i32>,
}

impl fmt::Display for PythonInstruction {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let target_str = self
            .target_offset
            .map_or_else(String::new, |target| format!(" -> {target}"));
        let arg_str = self.op_arg.map_or_else(String::new, |arg| {
            let repr = self.arg_repr.clone().unwrap_or_else(|| {
                self.arg_val
                    .as_ref()
                    .map_or_else(String::new, ToString::to_string)
            });
            format!(" {arg} ({repr})")
        });
        write!(
            formatter,
            "{:>6}: {:<26}{arg_str}{target_str}",
            self.offset, self.op_name
        )
    }
}
