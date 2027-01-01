//! Symbolic VM state and execution rules.

pub(crate) mod array_map;
mod const_alignment;
mod constraints;
pub(crate) mod constructor_policy;
mod contract;
mod contract_eval;
pub(crate) mod diagnostics;
pub(crate) mod display;
pub(crate) mod entry_value;
pub(crate) mod exec;
mod frame;
mod inline;
pub(crate) mod integer;
mod iterator;
mod layout;
pub(crate) mod liveness;
pub(crate) mod materialize;
pub(crate) mod memory;
pub(crate) mod method_cache;
mod mir_rules;
pub(crate) mod origin;
pub(crate) mod outcome;
pub(crate) mod parameters;
mod pointer;
pub(crate) mod prefix_cache;
mod query;
pub(crate) mod query_context;
mod range_exchange;
mod received;
pub(crate) mod recursive;
mod relevant_item;
pub(crate) mod session;
mod slice;
pub(crate) mod state;
pub(crate) mod traversal;
mod value;
pub(crate) use contract::call_arg_binding;
pub(crate) use frame::InstantiatedBody;
pub(crate) use integer::u128_term;
pub(crate) use iterator::{ByteOrder, CursorStorage, SliceCursor};
pub(crate) use range_exchange::transfer_chunks;
pub(crate) use relevant_item::{
    LoopContractStep, LoopProofTarget, LoopRangeExchange, LoopResult, LoopStepEffect, RelevantItem,
    ValuedLoopExit,
};

use rustc_hir::def_id::DefId;
use rustc_middle::{mir::Body, ty::TyCtxt};
use std::cell::RefCell;
use z3::ast::Int;

use crate::{
    compat::{FxHashMap, FxHashSet},
    vm::session::ExecutionPolicy,
};

use self::{
    diagnostics::Diagnostics,
    method_cache::CachedMethodResult,
    state::{
        AllocId, Constraints, FrameState, InlineCtx, MemoryEvent, MemoryUnit, RawOwnerShare,
        SavedCallerFrame,
    },
};

/// Executes MIR with a shared compiler context and path-local symbolic state.
///
/// # Agent Rules
/// Do not add new fields without human approval.
#[derive(Clone)]
pub(crate) struct VmExecutor<'tcx> {
    /// Verification target, unchanged across inlined calls.
    target_def_id: DefId,
    /// Instantiated target MIR, or `None` to use the original optimized MIR.
    instantiated_target_body: Option<&'tcx Body<'tcx>>,
    /// Rust compiler type context.
    pub(crate) tcx: TyCtxt<'tcx>,
    /// Fixed execution policy shared by all paths of this target.
    policy: ExecutionPolicy,
    /// Symbolic state cloned at path branches.
    path_state: VmState<'tcx>,
}

/// Path-local memory, constraints, frames, and diagnostics.
///
/// # Agent Rules
/// Do not add new fields without human approval.
#[derive(Clone)]
struct VmState<'tcx> {
    /// Currently executing MIR frame and its local allocation bindings.
    current_frame: FrameState<'tcx>,
    /// Caller frames saved by path-replay inlining.
    caller_frames: Vec<SavedCallerFrame<'tcx>>,
    /// Allocation units indexed by `AllocId`.
    mem_units: Vec<MemoryUnit<'tcx>>,
    /// Stable allocation for each static across MIR locals and frames.
    static_allocs: FxHashMap<DefId, AllocId>,
    /// Path conditions and term caches.
    constraints: Constraints<'tcx>,
    /// Scratch state for recursive inlining.
    inline: InlineCtx<'tcx>,
    /// Refcount shares carried by raw pointers returned from owners.
    raw_owner_shares: Vec<RawOwnerShare>,
    /// Bitwise copies of values that need a single owner, in execution order.
    value_copies: Vec<memory::ValueCopy>,
    /// Allocation roots licensed by declared `Alias` contract sources.
    alias_hazard_allocs: FxHashSet<AllocId>,
    /// Optional trace of memory uses and drops on this path.
    memory_events: Option<RefCell<Vec<MemoryEvent>>>,
    /// Stable `&self` results reused by contracts only when the method, caller,
    /// receiver allocation and offset, fields, and slice length still match.
    method_result_cache: Vec<CachedMethodResult<'tcx>>,
    /// Path diagnostics and the MIR location used to attribute new records.
    diagnostics: Diagnostics,
}

impl<'tcx> VmExecutor<'tcx> {
    /// Whether a declared alias contract accepts this allocation's root.
    pub(crate) fn has_alias_hazard(&self, alloc_id: AllocId) -> bool {
        self.path_state
            .alias_hazard_allocs
            .contains(&self.root_alloc(alloc_id))
    }

    /// Create an executor with fresh state for one path.
    pub(crate) fn new(
        tcx: TyCtxt<'tcx>,
        target_def_id: DefId,
        instantiated_target_body: Option<&'tcx Body<'tcx>>,
        policy: ExecutionPolicy,
    ) -> Self {
        // All byte arrays use the same out-of-range sentinel for unwritten bytes.
        let mut constraints = Constraints::default();
        let uninit = Int::fresh_const("uninit_byte");
        constraints.term_caches.uninit_byte = Some(uninit.clone());
        constraints.assertions.push(uninit.ge(&Int::from_u64(256)));
        Self {
            target_def_id,
            instantiated_target_body,
            tcx,
            policy,
            path_state: VmState {
                current_frame: FrameState {
                    current_def_id: target_def_id,
                    instantiated_body: instantiated_target_body.map(|body| InstantiatedBody {
                        body,
                        typing_owner: target_def_id,
                    }),
                    local_alloc: FxHashMap::default(),
                },
                caller_frames: Vec::default(),
                mem_units: Vec::default(),
                static_allocs: FxHashMap::default(),
                constraints,
                inline: InlineCtx::default(),
                raw_owner_shares: Vec::new(),
                value_copies: Vec::new(),
                alias_hazard_allocs: FxHashSet::default(),
                memory_events: policy.memory_events.then(RefCell::default),
                method_result_cache: Vec::default(),
                diagnostics: Diagnostics::default(),
            },
        }
    }
}
