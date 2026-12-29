//! Reuse VM states after identical prefixes of MIR items.

use std::rc::Rc;

use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{BasicBlock, Local, Place},
    ty::Ty,
};

use crate::analysis::path::CallArg;
use crate::compat::FxHashMap;
use crate::contract::Property;
use crate::limit::VM_CACHE_MAX_ENTRIES;

use super::{LoopContractStep, RelevantItem, VmExecutor, outcome::ExecutionOutcome};

#[derive(Clone, Hash, PartialEq, Eq)]
pub(crate) enum PrefixItemKey<'tcx> {
    /// Verification entry facts that determine the initial VM state.
    EntryFacts(Vec<Property<'tcx>>),
    /// SafeDrop states with memory-event recording enabled.
    MemoryEvents,
    LoopContract(LoopContractStep<'tcx>),
    ExchangeGuard(DefId, BasicBlock, usize, bool),
    LoopBufferWrite(Local, Local, Ty<'tcx>, bool),
    LoopBufferLen(Local, Local),
    LoopBufferRead(Local, Local, Ty<'tcx>),
    LoopScalarLoad(Place<'tcx>),
    /// Function, MIR block, and statement index.
    Statement(DefId, BasicBlock, usize),
    /// Function, MIR block, and selected successor.
    Terminator(DefId, BasicBlock, Option<BasicBlock>),
    /// Inlined callee, selected body and its typing owner, and argument bindings.
    CalleeEntry(DefId, Option<(usize, DefId)>, Vec<CallArg>),
    /// Caller local receiving an inlined return value.
    CalleeExit(usize),
}

#[derive(Hash, PartialEq, Eq)]
struct PrefixEdge<'tcx> {
    parent: usize,
    chunk: Vec<PrefixItemKey<'tcx>>,
}

/// Cache replay outcomes at caller-selected boundaries within one target and
/// Z3 context. Initialization and cleanup/recovery policy must remain fixed
/// for this cache's lifetime; entry facts are separated by the root key.
pub(crate) struct PrefixStateCache<'tcx> {
    /// Each edge identifies a MIR chunk after its parent prefix.
    edges: FxHashMap<PrefixEdge<'tcx>, (usize, Rc<ExecutionOutcome<'tcx>>)>,
}

impl<'tcx> PrefixStateCache<'tcx> {
    pub(crate) fn new() -> Self {
        Self {
            edges: FxHashMap::default(),
        }
    }

    /// Cache only the requested boundaries; execute the remaining items without storing them.
    pub(crate) fn states_for(
        &mut self,
        root: PrefixItemKey<'tcx>,
        items: &[RelevantItem<'tcx>],
        chunk_ends: &[usize],
        initial: impl FnOnce() -> Vec<VmExecutor<'tcx>>,
        mut execute: impl FnMut(Vec<VmExecutor<'tcx>>, &[RelevantItem<'tcx>]) -> ExecutionOutcome<'tcx>,
    ) -> Rc<ExecutionOutcome<'tcx>> {
        let max_edges = VM_CACHE_MAX_ENTRIES.saturating_mul(4).max(1);
        debug_assert!(chunk_ends.last().copied().unwrap_or(0) <= items.len());
        if self.edges.len() >= max_edges {
            self.edges.clear();
        }

        let root_edge = PrefixEdge {
            parent: 0,
            chunk: vec![root],
        };
        let (mut parent, mut states) = if let Some((id, states)) = self.edges.get(&root_edge) {
            (*id, Rc::clone(states))
        } else {
            let states = Rc::new(ExecutionOutcome::new(initial()));
            let id = self.edges.len() + 1;
            self.edges.insert(root_edge, (id, Rc::clone(&states)));
            (id, states)
        };

        let mut start = 0;
        for &end in chunk_ends {
            debug_assert!(start < end && end <= items.len());
            let edge = PrefixEdge {
                parent,
                chunk: item_keys(&items[start..end]),
            };
            if let Some((id, cached)) = self.edges.get(&edge) {
                parent = *id;
                states = Rc::clone(cached);
            } else {
                if self.edges.len() >= max_edges {
                    let owned =
                        Rc::try_unwrap(states).unwrap_or_else(|shared| shared.as_ref().clone());
                    return Rc::new(execute(owned.into_states(), &items[start..]));
                }
                let owned = Rc::try_unwrap(states).unwrap_or_else(|shared| shared.as_ref().clone());
                states = Rc::new(execute(owned.into_states(), &items[start..end]));
                let id = self.edges.len() + 1;
                self.edges.insert(edge, (id, Rc::clone(&states)));
                parent = id;
            }
            start = end;
        }
        if start == items.len() {
            states
        } else {
            let owned = Rc::try_unwrap(states).unwrap_or_else(|shared| shared.as_ref().clone());
            Rc::new(execute(owned.into_states(), &items[start..]))
        }
    }
}

pub(crate) fn item_keys<'tcx>(items: &[RelevantItem<'tcx>]) -> Vec<PrefixItemKey<'tcx>> {
    items
        .iter()
        .map(|item| match item {
            RelevantItem::LoopContract(step) => PrefixItemKey::LoopContract(step.clone()),
            RelevantItem::ExchangeGuard {
                def_id,
                block,
                frame_entry,
                inlined_call,
            } => PrefixItemKey::ExchangeGuard(*def_id, *block, *frame_entry, *inlined_call),
            RelevantItem::LoopBufferWrite {
                buffer,
                index,
                element,
                initialized,
            } => PrefixItemKey::LoopBufferWrite(*buffer, *index, *element, *initialized),
            RelevantItem::LoopBufferRead {
                buffer,
                index,
                element,
            } => PrefixItemKey::LoopBufferRead(*buffer, *index, *element),
            RelevantItem::LoopScalarLoad { dest } => PrefixItemKey::LoopScalarLoad(*dest),
            RelevantItem::LoopBufferLen { buffer, dest } => {
                PrefixItemKey::LoopBufferLen(*buffer, *dest)
            }
            RelevantItem::Statement {
                def_id,
                block,
                stmt_index,
                ..
            } => PrefixItemKey::Statement(*def_id, *block, *stmt_index),
            RelevantItem::Terminator {
                def_id,
                block,
                switch_succ,
                ..
            } => PrefixItemKey::Terminator(*def_id, *block, *switch_succ),
            RelevantItem::CalleeEntry { callee, body, args } => PrefixItemKey::CalleeEntry(
                *callee,
                body.map(|body| (body.body as *const _ as usize, body.typing_owner)),
                args.clone(),
            ),
            RelevantItem::CalleeExit { dest } => PrefixItemKey::CalleeExit(*dest),
        })
        .collect()
}
