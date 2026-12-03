//! Dominator and post-dominator analysis.

use std::collections::{BTreeMap, BTreeSet};

use super::basic_block::{BasicBlock, BlockId};
use super::control_flow_graph::{ControlFlowGraph, get_block, validate_blocks};
use crate::model::fail_fast_exception::FailFastException;

/// Forward dominators, post-dominators, and dominance frontiers.
#[derive(Debug)]
pub struct DominatorTree<'a> {
    forward_engine: DominanceEngine,
    reverse_engine: DominanceEngine,
    artificial_exit: Option<BlockId>,
    /// Starting block, if the graph has one.
    pub entry: Option<BlockId>,
    /// Blocks in graph order.
    pub blocks: &'a [BasicBlock],
}

impl<'a> DominatorTree<'a> {
    /// Builds the trees for the supplied control-flow graph.
    pub fn new(cfg: &'a ControlFlowGraph<'_>) -> Result<Self, FailFastException> {
        Self::from_blocks(&cfg.blocks, None)
    }

    /// Builds the trees from a block arena and an optional entry handle.
    pub fn from_blocks(
        blocks: &'a [BasicBlock],
        entry: Option<BlockId>,
    ) -> Result<Self, FailFastException> {
        validate_blocks(blocks)?;
        let entry = Some(entry.unwrap_or(BlockId(0)));
        let predecessors = |block| Ok(get_block(blocks, block)?.predecessors.clone());
        let successors = |block| Ok(get_block(blocks, block)?.successors.clone());
        let forward_engine = DominanceEngine::new(entry, blocks.len(), predecessors, successors)?;
        let exit_blocks: Vec<_> = blocks
            .iter()
            .enumerate()
            .filter_map(|(i, block)| {
                let id = BlockId(i);
                (forward_engine.is_reachable(id) && block.successors.is_empty()).then_some(id)
            })
            .collect();
        let artificial_exit;
        let reverse_engine;
        if exit_blocks.len() > 1 {
            let exit = BlockId(blocks.len());
            artificial_exit = Some(exit);
            let exit_set: BTreeSet<_> = exit_blocks.iter().copied().collect();
            let get_reverse_predecessors = |block| {
                if block == exit {
                    return Ok(Vec::new());
                }
                let mut result = successors(block)?;
                if exit_set.contains(&block) {
                    result.push(exit);
                }
                Ok(result)
            };
            let get_reverse_successors = |block| {
                if block == exit {
                    return Ok(exit_blocks.clone());
                }
                predecessors(block)
            };
            let count = blocks.len().checked_add(1).ok_or_else(cyclic_dominance)?;
            reverse_engine = DominanceEngine::new(
                artificial_exit,
                count,
                get_reverse_predecessors,
                get_reverse_successors,
            )?;
        } else {
            artificial_exit = None;
            reverse_engine = DominanceEngine::new(
                exit_blocks.first().copied(),
                blocks.len(),
                successors,
                predecessors,
            )?;
        }

        Ok(Self {
            forward_engine,
            reverse_engine,
            artificial_exit,
            entry,
            blocks,
        })
    }

    /// Returns whether `a` dominates `b` in reachable forward control flow.
    pub fn dominates(&self, a: BlockId, b: BlockId) -> bool {
        self.forward_engine.dominates(a, b)
    }

    /// Returns whether `a` post-dominates `b` in the reverse tree.
    pub fn post_dominates(&self, a: BlockId, b: BlockId) -> bool {
        if a == b {
            return self.reverse_engine.is_reachable(a);
        }
        self.reverse_engine.dominates(a, b)
    }

    /// Returns the immediate forward dominator of `block`, if any.
    pub fn get_immediate_dominator(&self, block: BlockId) -> Option<BlockId> {
        self.forward_engine.get_immediate_dominator(block)
    }

    /// Returns the immediate post-dominator, excluding the artificial exit.
    pub fn get_immediate_post_dominator(&self, block: BlockId) -> Option<BlockId> {
        self.reverse_engine
            .get_immediate_dominator(block)
            .filter(|&node| Some(node) != self.artificial_exit)
    }

    /// Returns the blocks on `block`'s dominance frontier.
    pub fn get_dominance_frontier(&self, block: BlockId) -> BTreeSet<BlockId> {
        if !self.forward_engine.is_reachable(block) {
            return BTreeSet::new();
        }
        // A frontier join has a predecessor dominated by block, but block does
        // not dominate the join's immediate dominator. Compute only the requested frontier.
        self.blocks
            .iter()
            .enumerate()
            .filter_map(|(index, join)| {
                let id = BlockId(index);
                (self.forward_engine.is_reachable(id)
                    && !self
                        .get_immediate_dominator(id)
                        .is_some_and(|parent| self.dominates(block, parent))
                    && join
                        .predecessors
                        .iter()
                        .any(|&pred| self.dominates(block, pred)))
                .then_some(id)
            })
            .collect()
    }
}

#[derive(Debug, Default)]
struct DominanceEngine {
    idom: BTreeMap<BlockId, Option<BlockId>>,
    tin: BTreeMap<BlockId, usize>,
    tout: BTreeMap<BlockId, usize>,
    reachable: BTreeSet<BlockId>,
}

impl DominanceEngine {
    fn new(
        root: Option<BlockId>,
        all_nodes: usize,
        get_predecessors: impl Fn(BlockId) -> Result<Vec<BlockId>, FailFastException>,
        get_successors: impl Fn(BlockId) -> Result<Vec<BlockId>, FailFastException>,
    ) -> Result<Self, FailFastException> {
        let Some(root) = root else {
            return Ok(Self::default());
        };
        let mut post_order = Vec::new();
        let mut post_order_index = BTreeMap::new();
        let mut visited = BTreeSet::new();
        let mut stack = Vec::new();
        visited.insert(root);
        stack.push((root, get_successors(root)?.into_iter()));
        while let Some((node, enumerator)) = stack.last_mut() {
            if let Some(succ) = enumerator.next() {
                if visited.insert(succ) {
                    stack.push((succ, get_successors(succ)?.into_iter()));
                }
            } else {
                let node = *node;
                stack.pop();
                post_order_index.insert(node, post_order.len());
                post_order.push(node);
            }
        }

        let mut engine = Self {
            reachable: visited,
            ..Self::default()
        };
        let mut rpo = post_order;
        rpo.reverse();
        let mut doms = BTreeMap::from([(root, root)]);
        let limit = all_nodes.checked_add(1).ok_or_else(cyclic_dominance)?;
        let mut changed = true;
        let mut iteration = 0;
        while changed {
            if iteration >= limit {
                return Err(cyclic_dominance());
            }
            iteration += 1;
            changed = false;
            for &b in rpo.iter().skip(1) {
                let predecessors = get_predecessors(b)?;
                let mut new_idom = None;
                for &p in &predecessors {
                    if doms.contains_key(&p) {
                        new_idom = Some(p);
                        break;
                    }
                }
                let Some(mut new_idom) = new_idom else {
                    continue;
                };
                for p in predecessors {
                    if p != new_idom && doms.contains_key(&p) {
                        new_idom = Self::intersect(p, new_idom, &post_order_index, &doms)?;
                    }
                }
                if doms.get(&b) != Some(&new_idom) {
                    doms.insert(b, new_idom);
                    changed = true;
                }
            }
        }

        engine.idom.insert(root, None);
        for &b in rpo.iter().skip(1) {
            if let Some(&parent) = doms.get(&b) {
                engine.idom.insert(b, Some(parent));
            }
        }
        let mut dom_children: BTreeMap<_, Vec<_>> =
            engine.reachable.iter().map(|&b| (b, Vec::new())).collect();
        for &b in rpo.iter().skip(1) {
            if let Some(parent) = doms.get(&b) {
                dom_children
                    .get_mut(parent)
                    .ok_or_else(cyclic_dominance)?
                    .push(b);
            }
        }
        engine.number_tree(root, &dom_children)?;
        Ok(engine)
    }

    fn intersect(
        b1: BlockId,
        b2: BlockId,
        post_order_index: &BTreeMap<BlockId, usize>,
        doms: &BTreeMap<BlockId, BlockId>,
    ) -> Result<BlockId, FailFastException> {
        let index = |finger| {
            post_order_index
                .get(&finger)
                .copied()
                .ok_or_else(cyclic_dominance)
        };
        let advance = |finger| {
            let next = doms.get(&finger).copied().ok_or_else(cyclic_dominance)?;
            if index(next)? <= index(finger)? {
                return Err(cyclic_dominance());
            }
            Ok(next)
        };
        let mut finger1 = b1;
        let mut finger2 = b2;
        while finger1 != finger2 {
            while index(finger1)? < index(finger2)? {
                finger1 = advance(finger1)?;
            }
            while index(finger2)? < index(finger1)? {
                finger2 = advance(finger2)?;
            }
        }
        Ok(finger1)
    }

    fn number_tree(
        &mut self,
        root: BlockId,
        dom_children: &BTreeMap<BlockId, Vec<BlockId>>,
    ) -> Result<(), FailFastException> {
        let mut timer = 1_usize;
        let mut tree_stack = Vec::new();
        self.tin.insert(root, timer);
        tree_stack.push((
            root,
            dom_children.get(&root).ok_or_else(cyclic_dominance)?.iter(),
        ));
        while let Some((node, enumerator)) = tree_stack.last_mut() {
            timer = timer.checked_add(1).ok_or_else(cyclic_dominance)?;
            if let Some(&child) = enumerator.next() {
                if self.tin.insert(child, timer).is_some() {
                    return Err(cyclic_dominance());
                }
                tree_stack.push((
                    child,
                    dom_children
                        .get(&child)
                        .ok_or_else(cyclic_dominance)?
                        .iter(),
                ));
            } else {
                let node = *node;
                tree_stack.pop();
                self.tout.insert(node, timer);
            }
        }
        Ok(())
    }

    fn is_reachable(&self, block: BlockId) -> bool {
        self.reachable.contains(&block)
    }

    fn get_immediate_dominator(&self, block: BlockId) -> Option<BlockId> {
        self.idom.get(&block).copied().flatten()
    }

    fn dominates(&self, a: BlockId, b: BlockId) -> bool {
        if a == b {
            return self.reachable.contains(&a);
        }
        if let (Some(in_a), Some(in_b), Some(out_a), Some(out_b)) = (
            self.tin.get(&a),
            self.tin.get(&b),
            self.tout.get(&a),
            self.tout.get(&b),
        ) {
            return in_a <= in_b && out_a >= out_b;
        }
        false
    }
}

fn cyclic_dominance() -> FailFastException {
    FailFastException::new("invalid or cyclic dominator chain", None)
}
