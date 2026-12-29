//! Diagnostics and summaries for the staged verifier pipeline.
//!
//! The driver and later checking stages report their per-path property results
//! through the types in this module.  Keeping these types here leaves the driver
//! focused on orchestration.

use crate::contract::Property;
use crate::verify::checkpoint::CheckpointLocation;

/// Incomplete coverage of a verification target, separate from property results.
#[derive(Clone, Copy, Default)]
pub(crate) struct VerificationLimits {
    pub timed_out: bool,
    pub path_limited: bool,
    pub loop_bounded: bool,
    pub mono_limited: bool,
    pub array_length_limited: bool,
    pub assumed_loop_contract: bool,
}

impl VerificationLimits {
    pub(crate) fn has_coverage_limit(&self) -> bool {
        self.path_limited || self.loop_bounded || self.mono_limited || self.array_length_limited
    }

    pub(crate) fn merge(&mut self, other: Self) {
        self.timed_out |= other.timed_out;
        self.path_limited |= other.path_limited;
        self.loop_bounded |= other.loop_bounded;
        self.mono_limited |= other.mono_limited;
        self.array_length_limited |= other.array_length_limited;
        self.assumed_loop_contract |= other.assumed_loop_contract;
    }
}

pub(crate) use crate::proof::result::{CheckResult, Soundness, UnknownReason};

/// The two exit checks apply different preservation and liveness rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum ExitKind {
    Invariant,
    Postcondition,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum Obligation {
    Checkpoint(String, Option<rustc_hir::def_id::DefId>),
    Exit(ExitKind),
    Loop(LoopContract),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum LoopContract {
    Annotation(String),
    Clause { phase: &'static str, clause: String },
}

/// Result for one property on a path to a checkpoint or function exit.
#[derive(Clone, Debug)]
pub(crate) struct PropertyCheckResult<'tcx> {
    /// MIR block containing the checked operation or exit.
    pub checkpoint: CheckpointLocation,
    /// Whether the checkpoint belongs to a MIR cleanup block.
    pub is_cleanup: bool,
    /// Distinguishes checks sharing a MIR block; exit checks use the block index.
    pub checkpoint_index: usize,
    /// Property checked on this path, or a synthetic Unknown obligation.
    pub property: Property<'tcx>,
    /// Current verification status.
    pub result: CheckResult,
    /// Human-readable path description.
    pub path_desc: String,
    pub(super) obligation: Obligation,
}
