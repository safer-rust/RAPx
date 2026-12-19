//! MIR items retained by the backward slicer for VM execution.

use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{BasicBlock, Body, Local, Location},
    ty::Ty,
};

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
pub(crate) struct LoopContractStep<'tcx> {
    pub(crate) target: LoopProofTarget,
    pub(crate) kind: LoopAnnotationKind,
    pub(crate) proved: bool,
    pub(crate) havoc: Vec<Local>,
    /// Mutable buffer parameters whose backing contents the loop may change.
    pub(crate) buffers: Vec<Local>,
    pub(crate) facts: Vec<Property<'tcx>>,
    pub(crate) result: Option<LoopResult>,
}

/// Pure scalar or Option construction replayed in the summarized exit state.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct LoopResult {
    pub(crate) statements: Vec<Location>,
    pub(crate) inputs: Vec<Local>,
}

/// One relevant item kept from the backward slice.
#[derive(Clone, Debug)]
pub(crate) enum RelevantItem<'tcx> {
    LoopContract(LoopContractStep<'tcx>),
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
    /// A scalar loaded through a checked shared reference.
    LoopScalarLoad {
        dest: Local,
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
    /// path (so the VM need not re-resolve it from the path); for any other
    /// terminator — or when the path ends at the checkpoint — `switch_succ` is
    /// `None`.
    Terminator {
        def_id: DefId,
        block: BasicBlock,
        global_block: Option<usize>,
        switch_succ: Option<BasicBlock>,
    },
    /// Enter an inlined callee: bind each argument to its parameter position.
    CalleeEntry {
        callee: DefId,
        body: Option<&'tcx Body<'tcx>>,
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
