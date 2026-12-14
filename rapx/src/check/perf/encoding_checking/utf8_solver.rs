//! UTF-8 proof queries over the existing VM constraints and shared UTF-8 DFA.

use super::candidate::ByteInput;
use crate::limit::UTF8_MAX_BYTES;
use crate::proof::checker::PropertyChecker;
use crate::vm::VmExecutor;
use z3::{
    SatResult, Solver,
    ast::{Ast, Bool, Int},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Verdict {
    ProvedValid,
    /// At least one feasible input fails the UTF-8 check.
    ProvedInvalid,
    Unknown,
}

impl Verdict {
    /// Partial coverage can reveal a counterexample but cannot prove validity.
    pub(super) fn combine(results: &[Self], complete: bool) -> Self {
        if results.contains(&Self::ProvedInvalid) {
            Self::ProvedInvalid
        } else if complete && !results.is_empty() && results.iter().all(|&v| v == Self::ProvedValid)
        {
            Self::ProvedValid
        } else {
            Self::Unknown
        }
    }
}

pub(super) fn check<'z3, 'tcx>(
    state: &VmExecutor<'z3, 'tcx>,
    input: &ByteInput<'z3, 'tcx>,
) -> Verdict {
    let len = &input.len;
    let solver = Solver::new(state.z3_ctx);
    state.assert_all(&solver);
    if len.simplify().as_u64() == Some(0) {
        return valid_if_feasible(&solver);
    }
    let Some(origin) = &input.data.provenance else {
        return Verdict::Unknown;
    };
    let id = origin.alloc_id;
    if input.data.facts.dangling || state.allocation_is_dead(id) {
        return Verdict::Unknown;
    }

    // A slice view has its own bounds. Its bytes and String invariant live in storage.
    let (root, start) = state.storage_location(id, &origin.offset);
    let zero = Int::from_u64(state.z3_ctx, 0);
    let mut in_bounds = len.ge(&zero);
    let backing = (root != id).then_some((root, &start));
    for (alloc, offset) in std::iter::once((id, &origin.offset)).chain(backing) {
        let memory = state.alloc(alloc);
        let facts = &state.content(alloc).facts;
        if memory.function_var_may_free
            || memory.drop_may_free
            || facts.may_be_uninit
            || facts.inner_uninit
        {
            return Verdict::Unknown;
        }
        in_bounds = in_bounds & offset.ge(&zero) & (offset + len).le(&memory.size);
    }
    if state.is_utf8_trusted(root, &start, len)
        && solver.check_assumptions(&[in_bounds.not()]) == SatResult::Unsat
    {
        return valid_if_feasible(&solver);
    }

    let unique = |term| PropertyChecker::path_unique_u64(&solver, state.z3_ctx, term);
    let (Some(len), Some(offset)) = (unique(len), unique(&origin.offset)) else {
        return Verdict::Unknown;
    };
    let (Some(end), Ok(start)) = (offset.checked_add(len), usize::try_from(offset)) else {
        return Verdict::Unknown;
    };
    if len > UTF8_MAX_BYTES {
        return Verdict::Unknown;
    }

    let bytes = (offset..end).map(|i| state.byte_read(id, &Int::from_u64(state.z3_ctx, i)));
    classify_bytes(&solver, bytes, &in_bounds, || {
        state.utf8_validity(id, start, len as usize, crate::vm::ByteOrder::Forward)
    })
}

// Inconsistent VM constraints would trivially rule out every counterexample.
fn valid_if_feasible(solver: &Solver<'_>) -> Verdict {
    match solver.check() {
        SatResult::Sat => Verdict::ProvedValid,
        _ => Verdict::Unknown,
    }
}

/// Byte-domain and bounds facts must be implied, not assumed for convenience.
/// This also prevents UNINIT (>= 256) from being reported as invalid UTF-8.
fn classify_bytes<'z3>(
    solver: &Solver<'z3>,
    bytes: impl Iterator<Item = Int<'z3>>,
    in_bounds: &Bool<'z3>,
    validity: impl FnOnce() -> Option<Bool<'z3>>,
) -> Verdict {
    let Some(valid) = validity() else {
        return Verdict::Unknown;
    };
    let ctx = in_bounds.get_ctx();
    let zero = Int::from_u64(ctx, 0);
    let max_byte = Int::from_u64(ctx, 255);
    let mut readable = in_bounds.clone();
    for byte in bytes {
        if !byte.as_u64().is_some_and(|b| b <= 255) {
            readable = readable & byte.ge(&zero) & byte.le(&max_byte);
        }
    }
    if solver.check_assumptions(&[readable.not()]) != SatResult::Unsat {
        return Verdict::Unknown;
    }
    match solver.check_assumptions(&[valid.not()]) {
        SatResult::Sat => Verdict::ProvedInvalid,
        SatResult::Unsat => valid_if_feasible(solver),
        SatResult::Unknown => Verdict::Unknown,
    }
}
