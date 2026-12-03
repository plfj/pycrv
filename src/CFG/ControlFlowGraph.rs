//! Construction of the control-flow graph.

use std::collections::{BTreeMap, BTreeSet};

use super::basic_block::{BasicBlock, BlockId};
use crate::model::fail_fast_exception::FailFastException;
use crate::model::op_codes::OpCodes;
use crate::model::python_code_object::PythonCodeObject;

/// Normal control flow for a single code object.
#[derive(Debug)]
pub struct ControlFlowGraph<'a> {
    /// Input code object.
    pub code: &'a PythonCodeObject,
    /// Arena of blocks in creation order.
    pub blocks: Vec<BasicBlock>,
    /// Block containing each decoded instruction offset.
    pub offset_to_block: BTreeMap<i32, BlockId>,
}

impl<'a> ControlFlowGraph<'a> {
    /// Partitions the bytecode into blocks and adds jump and fallthrough edges.
    pub fn build(code: &'a PythonCodeObject) -> Result<Self, FailFastException> {
        let mut graph = Self {
            code,
            blocks: Vec::new(),
            offset_to_block: BTreeMap::new(),
        };
        code.validate_control_flow()?;
        let instrs = &code.instructions;
        let mut leaders = BTreeSet::new();
        let mut exc_targets = BTreeMap::new();
        for entry in &code.exception_table {
            leaders.extend([entry.start, entry.end, entry.target]);
            exc_targets.entry(entry.target).or_insert(entry.depth);
        }
        leaders.extend(instrs.iter().filter_map(|ins| ins.target_offset));

        let mut current = BlockId(0);
        let mut starts_block = true;
        let mut prev_offset = None;
        for ins in instrs {
            let new_offset = prev_offset != Some(ins.offset);
            if starts_block || (new_offset && leaders.contains(&ins.offset)) {
                let index = graph.blocks.len();
                current = BlockId(index);
                let id = i32::try_from(index).map_err(|error| {
                    FailFastException::new("block ID overflow", Some(Box::new(error)))
                })?;
                let exception_depth = new_offset.then(|| exc_targets.get(&ins.offset)).flatten();
                graph.blocks.push(BasicBlock {
                    id,
                    start_offset: ins.offset,
                    instructions: Vec::new(),
                    predecessors: Vec::new(),
                    successors: Vec::new(),
                    is_exception_target: exception_depth.is_some(),
                    exception_depth: exception_depth.copied().unwrap_or_default(),
                });
            }
            graph.block_mut(current)?.instructions.push(ins.clone());
            graph.offset_to_block.entry(ins.offset).or_insert(current);
            starts_block = OpCodes::is_jump(ins.op_code) || OpCodes::is_terminator(ins.op_code);
            prev_offset = Some(ins.offset);
        }

        for i in 0..graph.blocks.len() {
            let block = BlockId(i);
            let Some(last) = graph.block(block)?.instructions.last() else {
                continue;
            };
            let code = last.op_code;
            let target = last
                .target_offset
                .and_then(|offset| graph.offset_to_block.get(&offset))
                .copied();
            let next_block = i
                .checked_add(1)
                .filter(|&next| next < graph.blocks.len())
                .map(BlockId);
            if matches!(
                code,
                OpCodes::JUMP_FORWARD
                    | OpCodes::JUMP_BACKWARD
                    | OpCodes::JUMP_BACKWARD_NO_INTERRUPT
                    | OpCodes::LEGACY_CALL_FINALLY
            ) {
                if let Some(target) = target {
                    graph.add_edge(block, target)?;
                }
            } else if OpCodes::is_jump(code) {
                if let Some(target) = target {
                    graph.add_edge(block, target)?;
                }
                if let Some(next) = next_block {
                    graph.add_edge(block, next)?;
                }
            } else if !OpCodes::is_terminator(code) {
                if let Some(next) = next_block {
                    graph.add_edge(block, next)?;
                }
            }
        }
        Ok(graph)
    }

    fn add_edge(&mut self, from: BlockId, to: BlockId) -> Result<(), FailFastException> {
        let successors = &mut self.block_mut(from)?.successors;
        if !successors.contains(&to) {
            successors.push(to);
            self.block_mut(to)?.predecessors.push(from);
        }
        Ok(())
    }

    /// Resolves a block handle to a block in this graph.
    pub fn block(&self, block: BlockId) -> Result<&BasicBlock, FailFastException> {
        get_block(&self.blocks, block)
    }

    fn block_mut(&mut self, block: BlockId) -> Result<&mut BasicBlock, FailFastException> {
        self.blocks
            .get_mut(block.0)
            .ok_or_else(|| invalid_block(block))
    }
}

pub(super) fn validate_blocks(blocks: &[BasicBlock]) -> Result<(), FailFastException> {
    if blocks.is_empty() {
        return Err(FailFastException::new("empty control-flow graph", None));
    }
    let mut incoming = BTreeSet::new();
    let mut outgoing = BTreeSet::new();
    for (index, block) in blocks.iter().enumerate() {
        let id = BlockId(index);
        if usize::try_from(block.id) != Ok(index) {
            return Err(FailFastException::new(
                format!("block ID {} does not match its index {index}", block.id),
                None,
            ));
        }
        for &pred in &block.predecessors {
            get_block(blocks, pred)?;
            incoming.insert((pred, id));
        }
        for &succ in &block.successors {
            get_block(blocks, succ)?;
            outgoing.insert((id, succ));
        }
    }
    if incoming != outgoing {
        return Err(FailFastException::new(
            "inconsistent control-flow edges",
            None,
        ));
    }
    Ok(())
}

pub(super) fn get_block(
    blocks: &[BasicBlock],
    block: BlockId,
) -> Result<&BasicBlock, FailFastException> {
    blocks.get(block.0).ok_or_else(|| invalid_block(block))
}

fn invalid_block(block: BlockId) -> FailFastException {
    FailFastException::new(format!("block index {} out of bounds", block.0), None)
}
