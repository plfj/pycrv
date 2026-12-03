//! Instruction blocks and their edges.

use std::fmt;

use crate::model::python_instruction::PythonInstruction;

/// Index of a block in its control-flow graph.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct BlockId(pub usize);

/// A sequence of instructions and its incoming and outgoing edges.
#[derive(Debug)]
pub struct BasicBlock {
    /// Block number in graph order.
    pub id: i32,
    /// First instruction offset.
    pub start_offset: i32,
    /// Block instructions in bytecode order.
    pub instructions: Vec<PythonInstruction>,
    /// Incoming edges in insertion order.
    pub predecessors: Vec<BlockId>,
    /// Outgoing edges in insertion order.
    pub successors: Vec<BlockId>,
    /// Whether the block starts an exception handler.
    pub is_exception_target: bool,
    /// Exception stack depth associated with this block.
    pub exception_depth: i32,
}

impl BasicBlock {
    /// Returns the offset of the last instruction, or the start for an empty block.
    pub fn end_offset(&self) -> i32 {
        self.instructions
            .last()
            .map_or(self.start_offset, |last| last.offset)
    }
}

impl fmt::Display for BasicBlock {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "Block #{} [{}..{}] (Preds: {}, Succs: {})",
            self.id,
            self.start_offset,
            self.end_offset(),
            self.predecessors.len(),
            self.successors.len()
        )
    }
}
