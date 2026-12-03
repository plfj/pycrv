//! Natural loops and back edges.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use super::basic_block::{BasicBlock, BlockId};
use super::control_flow_graph::{ControlFlowGraph, get_block};
use super::dominator_tree::DominatorTree;
use crate::model::fail_fast_exception::FailFastException;

/// A natural loop discovered from back edges to a common header.
#[derive(Debug)]
pub struct NaturalLoop {
    /// Loop header.
    pub header: BlockId,
    /// Blocks within the loop.
    pub body: BTreeSet<BlockId>,
    /// Destinations of edges leaving the loop.
    pub exits: BTreeSet<BlockId>,
    /// Blocks that jump back to the header.
    pub latches: BTreeSet<BlockId>,
    /// Loop blocks with edges leaving the loop.
    pub exiting_blocks: BTreeSet<BlockId>,
}

impl NaturalLoop {
    /// Returns whether the block is part of the loop body.
    pub fn contains(&self, block: BlockId) -> bool {
        self.body.contains(&block)
    }
}

impl fmt::Display for NaturalLoop {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "Loop (Header: Block #{}, Body: {} blocks, Latches: {}, Exits: {})",
            self.header.0,
            self.body.len(),
            self.latches.len(),
            self.exits.len()
        )
    }
}

/// Natural loop analysis for a block arena.
#[derive(Debug)]
pub struct LoopAnalysis<'a> {
    /// Detected loops in header offset order.
    pub loops: Vec<NaturalLoop>,
    /// Dominator tree used to identify back edges.
    pub dominator_tree: DominatorTree<'a>,
}

impl<'a> LoopAnalysis<'a> {
    /// Analyzes loops using a new dominator tree for the graph.
    pub fn new(cfg: &'a ControlFlowGraph<'_>) -> Result<Self, FailFastException> {
        Self::from_blocks(&cfg.blocks, DominatorTree::new(cfg)?)
    }

    /// Analyzes a graph using the given dominator tree.
    pub fn with_dominator_tree(
        cfg: &'a ControlFlowGraph<'_>,
        dom_tree: DominatorTree<'a>,
    ) -> Result<Self, FailFastException> {
        Self::from_blocks(&cfg.blocks, dom_tree)
    }

    /// Analyzes a block arena using the given dominator tree.
    pub fn from_blocks(
        blocks: &'a [BasicBlock],
        dom_tree: DominatorTree<'a>,
    ) -> Result<Self, FailFastException> {
        if !std::ptr::eq(blocks, dom_tree.blocks) {
            return Err(FailFastException::new(
                "dominator tree belongs to a different graph",
                None,
            ));
        }
        let loops = Self::detect_loops(blocks, &dom_tree)?;
        Ok(Self {
            loops,
            dominator_tree: dom_tree,
        })
    }

    /// Returns whether the block is a loop header.
    pub fn is_loop_header(&self, block: BlockId) -> bool {
        self.loops.iter().any(|found| found.header == block)
    }

    /// Returns the loop starting at the header, if any.
    pub fn get_loop_by_header(&self, header: BlockId) -> Option<&NaturalLoop> {
        self.loops.iter().find(|found| found.header == header)
    }

    /// Returns the loops that contain the block.
    pub fn get_loops_for_block(&self, block: BlockId) -> Vec<&NaturalLoop> {
        self.loops
            .iter()
            .filter(|found| found.contains(block))
            .collect()
    }

    /// Returns the smallest loop that contains the block.
    pub fn get_innermost_loop(&self, block: BlockId) -> Option<&NaturalLoop> {
        self.loops
            .iter()
            .filter(|found| found.contains(block))
            .min_by_key(|found| found.body.len())
    }

    /// Returns whether any natural loop contains the block.
    pub fn is_in_loop(&self, block: BlockId) -> bool {
        self.loops.iter().any(|found| found.contains(block))
    }

    fn detect_loops(
        blocks: &[BasicBlock],
        dom_tree: &DominatorTree<'_>,
    ) -> Result<Vec<NaturalLoop>, FailFastException> {
        let mut back_edges: BTreeMap<_, BTreeSet<_>> = BTreeMap::new();
        let mut headers = Vec::new();
        for (i, tail) in blocks.iter().enumerate() {
            let tail_id = BlockId(i);
            for &head in &tail.successors {
                if dom_tree.dominates(head, tail_id) {
                    let latches = back_edges.entry(head).or_insert_with(|| {
                        headers.push(head);
                        BTreeSet::new()
                    });
                    latches.insert(tail_id);
                }
            }
        }
        let mut result = Vec::new();
        for header in headers {
            let latches = back_edges
                .remove(&header)
                .ok_or_else(|| FailFastException::new("loop header has no back edge", None))?;
            let mut body = BTreeSet::from([header]);
            let mut work_list = Vec::new();
            for &latch in &latches {
                if body.insert(latch) {
                    work_list.push(latch);
                }
            }
            while let Some(current) = work_list.pop() {
                for &pred in &get_block(blocks, current)?.predecessors {
                    if dom_tree.dominates(header, pred) && body.insert(pred) {
                        work_list.push(pred);
                    }
                }
            }
            let mut exits = BTreeSet::new();
            let mut exiting_blocks = BTreeSet::new();
            for &block in &body {
                for &succ in &get_block(blocks, block)?.successors {
                    if !body.contains(&succ) {
                        exits.insert(succ);
                        exiting_blocks.insert(block);
                    }
                }
            }
            result.push((
                get_block(blocks, header)?.start_offset,
                NaturalLoop {
                    header,
                    body,
                    exits,
                    latches,
                    exiting_blocks,
                },
            ));
        }
        result.sort_by_key(|&(offset, _)| offset);
        Ok(result.into_iter().map(|(_, found)| found).collect())
    }
}

#[cfg(test)]
mod tests {
    use super::{BasicBlock, BlockId, DominatorTree, LoopAnalysis};
    use std::collections::BTreeSet;

    fn block(id: i32, predecessors: Vec<BlockId>, successors: Vec<BlockId>) -> BasicBlock {
        BasicBlock {
            id,
            start_offset: id,
            instructions: Vec::new(),
            predecessors,
            successors,
            is_exception_target: false,
            exception_depth: 0,
        }
    }

    #[test]
    fn cyclic_graph_terminates_and_identifies_the_natural_loop() {
        let (entry, head, latch, exit) = (BlockId(0), BlockId(1), BlockId(2), BlockId(3));
        let blocks = [
            block(0, vec![], vec![head]),
            block(1, vec![entry, latch], vec![latch, exit]),
            block(2, vec![head], vec![head]),
            block(3, vec![head], vec![]),
        ];
        let dominators = DominatorTree::from_blocks(&blocks, None).expect("valid cyclic graph");
        assert!(dominators.dominates(head, latch));
        assert!(dominators.post_dominates(exit, head));
        assert_eq!(
            dominators.get_dominance_frontier(latch),
            BTreeSet::from([head])
        );
        assert_eq!(
            dominators.get_dominance_frontier(head),
            BTreeSet::from([head])
        );
        assert!(dominators.get_dominance_frontier(entry).is_empty());
        let analysis = LoopAnalysis::from_blocks(&blocks, dominators).expect("loop analysis");
        let found = analysis.get_loop_by_header(head).expect("loop");
        assert_eq!(found.body, BTreeSet::from([head, latch]));
        assert_eq!(found.exits, BTreeSet::from([exit]));
    }

    #[test]
    fn backedge_to_entry_is_on_its_dominance_frontier() {
        let entry = BlockId(0);
        let blocks = [block(0, vec![entry], vec![entry])];
        let dominators = DominatorTree::from_blocks(&blocks, None).expect("valid self-loop");
        assert_eq!(
            dominators.get_dominance_frontier(entry),
            BTreeSet::from([entry])
        );
    }

    #[test]
    fn out_of_bounds_edges_are_errors() {
        let blocks = [block(0, vec![], vec![BlockId(usize::MAX)])];
        assert!(DominatorTree::from_blocks(&blocks, None).is_err());
    }
}
