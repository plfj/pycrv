//! Exception regions and handler structure.

use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use super::basic_block::BlockId;
use super::control_flow_graph::ControlFlowGraph;
use super::dominator_tree::DominatorTree;
use crate::model::exception_table_entry::ExceptionTableEntry;
use crate::model::fail_fast_exception::FailFastException;
use crate::model::op_codes::OpCodes;
use crate::model::python_instruction::PythonInstruction;

/// The kind of exception handler encoded by a block.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExceptionHandlerKind {
    /// An `except` handler.
    Except,
    /// An `except*` handler.
    ExceptStar,
    /// A `finally` handler.
    Finally,
}

/// A clause that handles exceptions in the associated range.
#[derive(Debug)]
pub struct ExceptionHandler {
    /// Handler kind.
    pub kind: ExceptionHandlerKind,
    /// Entry in the block arena.
    pub entry_block: BlockId,
    /// Handler bytecode offset.
    pub target_offset: i32,
    /// Blocks reachable within the clause.
    pub blocks: BTreeSet<BlockId>,
    /// Exception table entry describing this handler, if any.
    pub table_entry: Option<ExceptionTableEntry>,
}

impl ExceptionHandler {
    /// Returns whether this is a `finally` handler.
    pub fn is_finally(&self) -> bool {
        self.kind == ExceptionHandlerKind::Finally
    }

    /// Returns whether this is an `except*` handler.
    pub fn is_star(&self) -> bool {
        self.kind == ExceptionHandlerKind::ExceptStar
    }

    /// Returns the first instruction offset of the entry block.
    pub fn start_offset(&self, cfg: &ControlFlowGraph<'_>) -> Result<i32, FailFastException> {
        Ok(cfg.block(self.entry_block)?.start_offset)
    }

    /// Returns the last offset of any block in the handler.
    pub fn end_offset(&self, cfg: &ControlFlowGraph<'_>) -> Result<i32, FailFastException> {
        if self.blocks.is_empty() {
            return Ok(cfg.block(self.entry_block)?.end_offset());
        }
        let mut end = i32::MIN;
        for &block in &self.blocks {
            end = end.max(cfg.block(block)?.end_offset());
        }
        Ok(end)
    }

    /// Returns the instructions in the handler in offset order.
    pub fn get_instructions<'a>(
        &self,
        cfg: &'a ControlFlowGraph<'_>,
    ) -> Result<Vec<&'a PythonInstruction>, FailFastException> {
        scope_instructions(&self.blocks, cfg)
    }
}

/// Index of an exception scope in the analysis result.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ScopeId(pub usize);

/// A protected bytecode range with its associated clauses and nesting links.
#[derive(Debug)]
pub struct ExceptionScope {
    /// Index in the scope arena.
    pub id: ScopeId,
    /// First protected offset.
    pub start_offset: i32,
    /// First offset outside the protected range.
    pub end_offset: i32,
    /// Protected blocks.
    pub try_blocks: BTreeSet<BlockId>,
    /// Exception handlers in chain order.
    pub handlers: Vec<ExceptionHandler>,
    /// Finalization clause, if present.
    pub finally_handler: Option<ExceptionHandler>,
    /// Blocks in the success clause.
    pub else_blocks: BTreeSet<BlockId>,
    /// Block that resumes control after this scope.
    pub exit_block: Option<BlockId>,
    /// Immediately enclosing scope, if present.
    pub parent: Option<ScopeId>,
    /// Immediately nested scopes in analysis order.
    pub children: Vec<ScopeId>,
}

impl ExceptionScope {
    /// Returns whether the scope has any exception handlers.
    pub fn has_handlers(&self) -> bool {
        !self.handlers.is_empty()
    }

    /// Returns whether the scope has a finalization clause.
    pub fn has_finally(&self) -> bool {
        self.finally_handler.is_some()
    }

    /// Returns whether the scope has a success clause.
    pub fn has_else(&self) -> bool {
        !self.else_blocks.is_empty()
    }

    /// Returns whether the offset lies in the protected range.
    pub fn contains_offset(&self, offset: i32) -> bool {
        offset >= self.start_offset && offset < self.end_offset
    }

    /// Returns whether the block belongs to any clause in the scope.
    pub fn contains_block(&self, block: BlockId) -> bool {
        self.try_blocks.contains(&block)
            || self
                .handlers
                .iter()
                .any(|handler| handler.blocks.contains(&block))
            || self
                .finally_handler
                .as_ref()
                .is_some_and(|handler| handler.blocks.contains(&block))
            || self.else_blocks.contains(&block)
    }

    /// Returns the protected instructions in offset order.
    pub fn get_try_instructions<'a>(
        &self,
        cfg: &'a ControlFlowGraph<'_>,
    ) -> Result<Vec<&'a PythonInstruction>, FailFastException> {
        scope_instructions(&self.try_blocks, cfg)
    }

    /// Returns the success clause instructions in offset order.
    pub fn get_else_instructions<'a>(
        &self,
        cfg: &'a ControlFlowGraph<'_>,
    ) -> Result<Vec<&'a PythonInstruction>, FailFastException> {
        scope_instructions(&self.else_blocks, cfg)
    }

    /// Returns the finalization clause instructions in offset order.
    pub fn get_finally_instructions<'a>(
        &self,
        cfg: &'a ControlFlowGraph<'_>,
    ) -> Result<Vec<&'a PythonInstruction>, FailFastException> {
        self.finally_handler
            .as_ref()
            .map_or_else(|| Ok(Vec::new()), |handler| handler.get_instructions(cfg))
    }

    /// Finds exception regions and builds their handler and nesting links.
    pub fn analyze(
        cfg: &ControlFlowGraph<'_>,
        dom_tree: &DominatorTree<'_>,
    ) -> Result<Vec<Self>, FailFastException> {
        if !std::ptr::eq(cfg.blocks.as_slice(), dom_tree.blocks) {
            return Err(bad_scope());
        }
        if !cfg.blocks.is_sorted_by_key(|block| block.start_offset) {
            return Err(bad_scope());
        }
        let entries = &cfg.code.exception_table;
        let mut remaining = 1_000_000;
        charge_scope_work(&mut remaining, entries.len())?;
        let mut grouped_by_range: BTreeMap<_, Vec<_>> = BTreeMap::new();
        for &entry in entries {
            grouped_by_range
                .entry((entry.start, Reverse(entry.end)))
                .or_default()
                .push(entry);
        }
        let mut scopes = Vec::new();
        for ((start, Reverse(end)), entries) in grouped_by_range {
            if let Some(scope) = Self::analyze_group(
                cfg,
                dom_tree,
                ScopeId(scopes.len()),
                start,
                end,
                &entries,
                &mut remaining,
            )? {
                scopes.push(scope);
            }
        }
        Self::build_scope_hierarchy(&mut scopes, &mut remaining)?;
        Ok(scopes)
    }

    fn analyze_group(
        cfg: &ControlFlowGraph<'_>,
        dom_tree: &DominatorTree<'_>,
        id: ScopeId,
        start: i32,
        end: i32,
        entries: &[ExceptionTableEntry],
        remaining: &mut usize,
    ) -> Result<Option<Self>, FailFastException> {
        let first = cfg
            .blocks
            .partition_point(|block| block.start_offset < start);
        let last = cfg.blocks.partition_point(|block| block.start_offset < end);
        charge_scope_work(remaining, last.checked_sub(first).ok_or_else(bad_scope)?)?;
        let try_blocks: BTreeSet<_> = (first..last).map(BlockId).collect();
        if try_blocks.is_empty() {
            return Ok(None);
        }
        let mut except_entries = Vec::new();
        let mut table_by_target = BTreeMap::new();
        let mut finally_entries = Vec::new();
        for &entry in entries {
            let target = cfg
                .offset_to_block
                .get(&entry.target)
                .copied()
                .ok_or_else(bad_scope)?;
            let block = cfg.block(target)?;
            charge_scope_work(remaining, block.instructions.len())?;
            let mut handler = block.instructions.iter().filter(|ins| !is_padding(ins));
            if handler.next().map(|ins| ins.op_code) != Some(OpCodes::PUSH_EXC_INFO) {
                // Exception tables also protect compiler-generated cleanup code.
                continue;
            }
            if handler
                .next()
                .is_some_and(|ins| ins.op_code == OpCodes::WITH_EXCEPT_START)
            {
                continue;
            }
            if Self::is_finally_entry(cfg, entry, target, remaining)? {
                finally_entries.push((entry, target));
            } else {
                except_entries.push(target);
                table_by_target.entry(target).or_insert(entry);
            }
        }
        if except_entries.is_empty() && finally_entries.is_empty() {
            return Ok(None);
        }
        let (mut all_handler_entries, raw_handlers) =
            Self::handler_chains(cfg, &except_entries, remaining)?;
        let finally = finally_entries.first().copied();
        if let Some((_, block)) = finally {
            all_handler_entries.insert(block);
        }
        let mut all_clause_exits = Vec::new();
        let mut else_entries = Vec::new();
        let mut seen_exits = BTreeSet::new();
        let clauses = try_blocks
            .iter()
            .copied()
            .chain(raw_handlers.iter().map(|&(block, _)| block))
            .chain(finally.map(|(_, block)| block));
        for block in clauses {
            for &succ in &cfg.block(block)?.successors {
                if !try_blocks.contains(&succ)
                    && !all_handler_entries.contains(&succ)
                    && seen_exits.insert(succ)
                {
                    all_clause_exits.push(succ);
                    if try_blocks.contains(&block) {
                        else_entries.push(succ);
                    }
                }
            }
        }
        let exit_block = if all_clause_exits.is_empty() {
            finally.map(|(_, block)| block)
        } else {
            Self::find_convergence_block(&all_clause_exits, dom_tree, remaining)?
        };

        let mut handlers = Vec::new();
        for (h_entry, kind) in raw_handlers {
            let blocks = Self::collect_region_blocks(
                [h_entry],
                exit_block,
                &try_blocks,
                &all_handler_entries,
                cfg,
                remaining,
            )?;
            let target_offset = cfg.block(h_entry)?.start_offset;
            let table_entry = table_by_target.get(&h_entry).copied();
            handlers.push(ExceptionHandler {
                kind,
                entry_block: h_entry,
                target_offset,
                blocks,
                table_entry,
            });
        }
        let finally_handler = if let Some((entry, block)) = finally {
            let blocks = Self::collect_region_blocks(
                [block],
                exit_block,
                &try_blocks,
                &all_handler_entries,
                cfg,
                remaining,
            )?;
            Some(ExceptionHandler {
                kind: ExceptionHandlerKind::Finally,
                entry_block: block,
                target_offset: cfg.block(block)?.start_offset,
                blocks,
                table_entry: Some(entry),
            })
        } else {
            None
        };
        let else_blocks = if let Some(exit) = exit_block {
            Self::collect_region_blocks(
                else_entries.into_iter().filter(|&entry| entry != exit),
                Some(exit),
                &try_blocks,
                &all_handler_entries,
                cfg,
                remaining,
            )?
        } else {
            BTreeSet::new()
        };
        Ok(Some(Self {
            id,
            start_offset: start,
            end_offset: end,
            try_blocks,
            handlers,
            finally_handler,
            else_blocks,
            exit_block,
            parent: None,
            children: Vec::new(),
        }))
    }

    fn handler_chains(
        cfg: &ControlFlowGraph<'_>,
        except_entries: &[BlockId],
        remaining: &mut usize,
    ) -> Result<HandlerChains, FailFastException> {
        let mut all_handler_entries = BTreeSet::new();
        let mut raw_handlers = Vec::new();
        for &head in except_entries {
            let mut cur = head;
            loop {
                if !all_handler_entries.insert(cur) {
                    break;
                }
                let block = cfg.block(cur)?;
                charge_scope_work(remaining, 1 + block.instructions.len())?;
                let check_match = block.instructions.iter().find(|ins| {
                    matches!(
                        ins.op_code,
                        OpCodes::CHECK_EXC_MATCH | OpCodes::CHECK_EG_MATCH
                    )
                });
                let kind = if check_match.is_some_and(|ins| ins.op_code == OpCodes::CHECK_EG_MATCH)
                {
                    ExceptionHandlerKind::ExceptStar
                } else {
                    ExceptionHandlerKind::Except
                };
                raw_handlers.push((cur, kind));
                if check_match.is_none() {
                    break;
                }
                let jump = block.instructions.iter().find(|ins| match kind {
                    ExceptionHandlerKind::ExceptStar => ins.op_code == OpCodes::POP_JUMP_IF_NONE,
                    _ => matches!(
                        ins.op_code,
                        OpCodes::POP_JUMP_IF_FALSE | OpCodes::POP_JUMP_IF_TRUE
                    ),
                });
                let Some(&next) = jump
                    .and_then(|ins| ins.target_offset)
                    .and_then(|target| cfg.offset_to_block.get(&target))
                else {
                    break;
                };
                let next = if kind == ExceptionHandlerKind::ExceptStar {
                    Self::star_next_clause(cfg, next, &mut all_handler_entries, remaining)?
                } else {
                    next
                };
                let next_block = cfg.block(next)?;
                charge_scope_work(remaining, next_block.instructions.len())?;
                if next_block.instructions.iter().any(is_reraise)
                    || (kind == ExceptionHandlerKind::ExceptStar
                        && !next_block
                            .instructions
                            .iter()
                            .any(|ins| ins.op_code == OpCodes::CHECK_EG_MATCH))
                {
                    break;
                }
                cur = next;
            }
        }
        Ok((all_handler_entries, raw_handlers))
    }

    fn star_next_clause(
        cfg: &ControlFlowGraph<'_>,
        mut next: BlockId,
        visited: &mut BTreeSet<BlockId>,
        remaining: &mut usize,
    ) -> Result<BlockId, FailFastException> {
        loop {
            let block = cfg.block(next)?;
            charge_scope_work(remaining, 1 + block.instructions.len())?;
            // The nonmatching path drops the missing result before the next
            // clause, whose type check can begin in a separate block.
            let [successor] = block.successors.as_slice() else {
                return Ok(next);
            };
            if *successor <= next
                || !block.instructions.iter().all(|ins| {
                    is_padding(ins)
                        || matches!(ins.op_code, OpCodes::POP_TOP | OpCodes::JUMP_FORWARD)
                })
            {
                return Ok(next);
            }
            visited.insert(next);
            next = *successor;
        }
    }

    fn is_finally_entry(
        cfg: &ControlFlowGraph<'_>,
        entry: ExceptionTableEntry,
        target: BlockId,
        remaining: &mut usize,
    ) -> Result<bool, FailFastException> {
        let instructions = &cfg.block(target)?.instructions;
        let mut body = instructions.iter().filter(|ins| !is_padding(ins)).skip(1);
        let Some(first) = body.next() else {
            return Ok(false);
        };
        if first.op_code == OpCodes::POP_TOP {
            // A bare except discards the exception on its own header line. A
            // finalizer that immediately returns does so on the normal copy's line.
            let normal = cfg.offset_to_block.get(&entry.end).copied();
            return Ok(first.starts_line.is_some()
                && normal
                    .and_then(|block| cfg.blocks.get(block.0))
                    .is_some_and(|block| {
                        first.starts_line
                            == block.instructions.first().and_then(|ins| ins.starts_line)
                    }));
        }
        // The check or reraise can be in a successor block when the handler
        // starts with a conditional expression or a nested protected suite.
        let cleanup = cfg
            .code
            .exception_table
            .iter()
            .find(|row| row.encloses(entry.target));
        charge_scope_work(remaining, cfg.code.exception_table.len())?;
        let limit = cleanup.map_or(entry.target, |row| row.target);
        for block in cfg.blocks.iter().skip(target.0) {
            if block.start_offset >= limit && block.start_offset > entry.target {
                break;
            }
            charge_scope_work(remaining, block.instructions.len())?;
            for ins in &block.instructions {
                match ins.op_code {
                    OpCodes::CHECK_EXC_MATCH | OpCodes::CHECK_EG_MATCH => return Ok(false),
                    OpCodes::RERAISE if ins.op_arg == Some(0) => return Ok(true),
                    _ => {}
                }
            }
        }
        Ok(true)
    }

    fn find_convergence_block(
        candidate_exits: &[BlockId],
        dom_tree: &DominatorTree<'_>,
        remaining: &mut usize,
    ) -> Result<Option<BlockId>, FailFastException> {
        // A terminal handler that reraises cannot join the normal-flow paths.
        let mut candidates = candidate_exits
            .iter()
            .copied()
            .filter(|&block| dom_tree.post_dominates(block, block));
        let mut lca = candidates.next();
        for target in candidates {
            let mut visited = BTreeSet::new();
            while let Some(block) = lca.filter(|&block| !dom_tree.post_dominates(block, target)) {
                charge_scope_work(remaining, 1)?;
                if !visited.insert(block) {
                    return Err(bad_scope());
                }
                lca = dom_tree.get_immediate_post_dominator(block);
            }
            if lca.is_none() {
                break;
            }
        }
        Ok(lca)
    }

    fn collect_region_blocks(
        entries: impl IntoIterator<Item = BlockId>,
        exit_block: Option<BlockId>,
        try_blocks: &BTreeSet<BlockId>,
        all_handler_entries: &BTreeSet<BlockId>,
        cfg: &ControlFlowGraph<'_>,
        remaining: &mut usize,
    ) -> Result<BTreeSet<BlockId>, FailFastException> {
        let mut result = BTreeSet::new();
        let mut queue = VecDeque::new();
        for entry in entries {
            if result.insert(entry) {
                queue.push_back(entry);
            }
        }
        while let Some(cur) = queue.pop_front() {
            let successors = &cfg.block(cur)?.successors;
            charge_scope_work(remaining, 1 + successors.len())?;
            for &succ in successors {
                if Some(succ) == exit_block
                    || try_blocks.contains(&succ)
                    || all_handler_entries.contains(&succ)
                {
                    continue;
                }
                if result.insert(succ) {
                    queue.push_back(succ);
                }
            }
        }
        Ok(result)
    }

    fn build_scope_hierarchy(
        scopes: &mut [Self],
        remaining: &mut usize,
    ) -> Result<(), FailFastException> {
        for i in 0..scopes.len() {
            for j in i + 1..scopes.len() {
                charge_scope_work(remaining, 1)?;
                let a = scopes.get(i).ok_or_else(bad_scope)?;
                let b = scopes.get(j).ok_or_else(bad_scope)?;
                if b.start_offset >= a.end_offset {
                    break;
                }
                if a.end_offset >= b.end_offset {
                    let parent = b.parent;
                    if let Some(parent) = parent {
                        let enclosing = scopes.get(parent.0).ok_or_else(bad_scope)?;
                        if enclosing.start_offset > a.start_offset
                            || enclosing.end_offset < a.end_offset
                        {
                            continue;
                        }
                    }
                    scopes.get_mut(j).ok_or_else(bad_scope)?.parent = Some(ScopeId(i));
                }
            }
        }
        for i in 0..scopes.len() {
            if let Some(parent) = scopes.get(i).ok_or_else(bad_scope)?.parent {
                scopes
                    .get_mut(parent.0)
                    .ok_or_else(bad_scope)?
                    .children
                    .push(ScopeId(i));
            }
        }
        Ok(())
    }
}

type HandlerChains = (BTreeSet<BlockId>, Vec<(BlockId, ExceptionHandlerKind)>);

fn scope_instructions<'a>(
    blocks: &BTreeSet<BlockId>,
    cfg: &'a ControlFlowGraph<'_>,
) -> Result<Vec<&'a PythonInstruction>, FailFastException> {
    let mut blocks = blocks
        .iter()
        .map(|&block| cfg.block(block))
        .collect::<Result<Vec<_>, _>>()?;
    blocks.sort_by_key(|block| block.start_offset);
    Ok(blocks
        .into_iter()
        .flat_map(|block| &block.instructions)
        .collect())
}

fn is_reraise(ins: &PythonInstruction) -> bool {
    ins.op_code == OpCodes::RERAISE && ins.op_arg.unwrap_or_default() == 0
}

fn is_padding(ins: &PythonInstruction) -> bool {
    matches!(
        ins.op_code,
        OpCodes::NOP | OpCodes::NOT_TAKEN | OpCodes::EXTENDED_ARG | OpCodes::CACHE
    )
}

fn charge_scope_work(remaining: &mut usize, steps: usize) -> Result<(), FailFastException> {
    *remaining = remaining.checked_sub(steps).ok_or_else(|| {
        FailFastException::new("exception scope analysis exceeds its traversal limit", None)
    })?;
    Ok(())
}

fn bad_scope() -> FailFastException {
    FailFastException::new("invalid exception scope or handler handle", None)
}
