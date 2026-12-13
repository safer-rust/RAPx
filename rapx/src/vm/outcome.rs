//! Results of replaying a requested MIR prefix, independent of any checker.
//!
//! Execution completeness is not path coverage. Even a complete state only
//! describes the supplied prefix; the caller owns loop and path coverage.

use super::VmExecutor;

/// Whether replay can continue and how its state was obtained.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ExecutionStatus {
    /// The supplied items were processed without an incomplete inline fallback.
    Complete,
    /// Inlining fell back to an abstract result; replay may still continue.
    /// Consumers must justify using that abstraction for their property.
    InlineFallback,
    /// Unsupported MIR or effects stopped replay. Diagnostics retain the cause.
    Unsupported,
    /// An inline execution budget stopped replay.
    InlineTruncated,
}

impl ExecutionStatus {
    pub(crate) fn can_continue(self) -> bool {
        matches!(self, Self::Complete | Self::InlineFallback)
    }
}

/// Surviving states after replay, including stopped states and their events.
///
/// A state excluded by the existing MIR rules is absent. This does not imply
/// SMT-proved infeasibility: a non-returning call also excludes its normal
/// continuation. In particular, an empty result is not a coverage certificate.
#[must_use]
#[derive(Clone)]
pub(crate) struct ExecutionOutcome<'z3, 'tcx> {
    states: Vec<VmExecutor<'z3, 'tcx>>,
}

impl<'z3, 'tcx> ExecutionOutcome<'z3, 'tcx> {
    pub(crate) fn new(states: Vec<VmExecutor<'z3, 'tcx>>) -> Self {
        Self { states }
    }

    /// Includes incomplete states; inspect `execution_status` before treating
    /// any of them as the state at the requested endpoint.
    pub(crate) fn states(&self) -> &[VmExecutor<'z3, 'tcx>] {
        &self.states
    }

    /// Preserve every surviving state when resuming or applying a caller's
    /// recovery policy. Recovery must not discard earlier diagnostic evidence.
    pub(crate) fn into_states(self) -> Vec<VmExecutor<'z3, 'tcx>> {
        self.states
    }
}

impl VmExecutor<'_, '_> {
    /// Shared replay status; detailed causes remain in `diagnostics()`.
    pub(crate) fn execution_status(&self) -> ExecutionStatus {
        if self.diagnostics().is_unsupported() {
            ExecutionStatus::Unsupported
        } else if self.inline_truncated() {
            ExecutionStatus::InlineTruncated
        } else if self.diagnostics().has_incomplete_inline_branch() {
            ExecutionStatus::InlineFallback
        } else {
            ExecutionStatus::Complete
        }
    }
}
