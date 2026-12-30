//! MIR items retained by the backward slicer for VM execution.

use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{BasicBlock, Local, Location, Place},
    ty::Ty,
};

use super::InstantiatedBody;
use crate::contract::{Property, loop_annotations::LoopAnnotationKind};

/// Identity of a loop whose obligations are checked before its contract is used.
/// The proof obligations are initiation from all incoming edges, preservation
/// across all backedges, and the postconditions on every normal exit.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct LoopProofTarget {
    pub(crate) def_id: rustc_hir::def_id::DefId,
    pub(crate) header: BasicBlock,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum LoopRangeExchange {
    Chunks {
        left: Local,
        right: Local,
        count: Local,
    },
    /// Only initialization survives an arbitrary sequence of typed swaps.
    SlicePermutation(Vec<Local>),
    /// All temporarily removed elements have been restored at normal return.
    RestoredElements { cursor: Local, inputs: Vec<Local> },
    /// A permutation with a remaining subrange [cursor - before, cursor + after).
    ShrinkingWindow {
        cursor: Local,
        before: Local,
        after: Local,
    },
}

/// MIR that reconstructs an exit's scalar or Option result.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct LoopResult {
    pub(crate) statements: Vec<Location>,
    pub(crate) inputs: Vec<Local>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct ValuedLoopExit<'tcx> {
    pub(crate) facts: Vec<Property<'tcx>>,
    pub(crate) result: LoopResult,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum LoopStepEffect<'tcx> {
    Facts {
        havoc: Vec<Local>,
        /// Mutable buffer parameters whose backing contents the loop may change.
        buffers: Vec<Local>,
        facts: Vec<Property<'tcx>>,
        /// The private range iterator whose start is fresh at an arbitrary visit.
        range_start: Option<Local>,
        valued_exits: Vec<ValuedLoopExit<'tcx>>,
    },
    InitializedArray {
        havoc: Vec<Local>,
        array: Local,
    },
    Exchange(LoopRangeExchange),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct LoopContractStep<'tcx> {
    pub(crate) target: LoopProofTarget,
    /// Entry block of the call frame in the composed path.
    pub(crate) frame_entry: usize,
    pub(crate) kind: LoopAnnotationKind,
    pub(crate) proved: bool,
    pub(crate) effect: LoopStepEffect<'tcx>,
}

impl<'tcx> LoopContractStep<'tcx> {
    pub(crate) fn havoc(&self) -> &[Local] {
        match &self.effect {
            LoopStepEffect::Facts { havoc, .. }
            | LoopStepEffect::InitializedArray { havoc, .. } => havoc,
            LoopStepEffect::Exchange(_) => &[],
        }
    }

    pub(crate) fn facts(&self) -> &[Property<'tcx>] {
        match &self.effect {
            LoopStepEffect::Facts { facts, .. } => facts,
            _ => &[],
        }
    }

    pub(crate) fn buffers(&self) -> &[Local] {
        match &self.effect {
            LoopStepEffect::Facts { buffers, .. } => buffers,
            _ => &[],
        }
    }

    pub(crate) fn valued_exits(&self) -> &[ValuedLoopExit<'tcx>] {
        match &self.effect {
            LoopStepEffect::Facts { valued_exits, .. } => valued_exits,
            _ => &[],
        }
    }

    pub(crate) fn initialized_array(&self) -> Option<Local> {
        match &self.effect {
            LoopStepEffect::InitializedArray { array, .. } => Some(*array),
            _ => None,
        }
    }

    pub(crate) fn exchange(&self) -> Option<&LoopRangeExchange> {
        match &self.effect {
            LoopStepEffect::Exchange(exchange) => Some(exchange),
            _ => None,
        }
    }

    pub(crate) fn range_start(&self) -> Option<Local> {
        match &self.effect {
            LoopStepEffect::Facts { range_start, .. } => *range_start,
            _ => None,
        }
    }
}

/// One relevant item kept from the backward slice.
#[derive(Clone, Debug)]
pub(crate) enum RelevantItem<'tcx> {
    LoopContract(LoopContractStep<'tcx>),
    /// Check the full MIR block while a partial exchange is pending.
    ExchangeGuard {
        def_id: DefId,
        block: BasicBlock,
        frame_entry: usize,
        inlined_call: bool,
    },
    /// A checked indexed store in an independent loop proof.
    LoopBufferWrite {
        buffer: Local,
        index: Local,
        element: Ty<'tcx>,
        initialized: bool,
    },
    /// Check the read's precondition before replaying its scalar loads.
    LoopBufferRead {
        buffer: Local,
        index: Local,
        element: Ty<'tcx>,
    },
    /// Replace a scalar local or tuple field by a fresh value.
    LoopScalarLoad {
        dest: Place<'tcx>,
    },
    /// Read metadata from a stable buffer during loop proof replay.
    LoopBufferLen {
        buffer: Local,
        dest: Local,
    },
    /// A MIR statement retained from a basic block. `def_id` identifies the
    /// function owning `block` (differs from the caller for inlined callees).
    Statement {
        def_id: DefId,
        block: BasicBlock,
        global_block: Option<usize>,
        stmt_index: usize,
    },
    /// A MIR terminator retained from a basic block.  For a `SwitchInt`, `block`
    /// is the switch block and `switch_succ` is the successor taken along this
    /// path (so the VM need not re-resolve it from the path). A `Call` keeps its
    /// cleanup successor if it cannot unwind, so the VM drops the path. For any
    /// other terminator — or when the path ends at the checkpoint — `switch_succ`
    /// is `None`.
    Terminator {
        def_id: DefId,
        block: BasicBlock,
        global_block: Option<usize>,
        switch_succ: Option<BasicBlock>,
    },
    /// Enter an inlined callee: bind each argument to its parameter position.
    CalleeEntry {
        callee: DefId,
        body: Option<InstantiatedBody<'tcx>>,
        args: Vec<crate::analysis::path::CallArg>,
    },
    /// Return from an inlined callee: write the callee's `_0` to the caller's
    /// destination local.
    CalleeExit {
        dest: usize,
    },
}
impl RelevantItem<'_> {
    pub(crate) fn set_global_block(&mut self, global_block: usize) {
        match self {
            Self::Statement {
                global_block: slot, ..
            }
            | Self::Terminator {
                global_block: slot, ..
            } => *slot = Some(global_block),
            _ => {}
        }
    }
}
