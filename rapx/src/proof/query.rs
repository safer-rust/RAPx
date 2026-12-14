//! State predicates shared by verification and performance proofs.

use z3::{SatResult, Solver, ast::Bool};

use crate::vm::{VmExecutor, diagnostics::Diagnostics, outcome::ExecutionStatus};

use super::{
    cache::PropertyCache,
    result::{CheckResult, UnknownReason},
};

/// Explain unsupported execution without tying diagnostics to a checkpoint.
pub(crate) fn unsupported_reason(diagnostics: &Diagnostics) -> UnknownReason {
    let mut details: Vec<_> = diagnostics.unsupported_details().iter().cloned().collect();
    let mut effects: Vec<_> = diagnostics.unsupported_effects().iter().cloned().collect();
    let mut missing: Vec<_> = diagnostics.missing_mir().iter().cloned().collect();
    details.sort();
    effects.sort();
    missing.sort();
    let mut reasons = Vec::new();
    if !missing.is_empty() {
        reasons.push(UnknownReason::MissingMir(missing));
    }
    if details.is_empty() && effects.is_empty() && reasons.is_empty() {
        details.push("MIR operation could not be modeled (location unavailable)".to_string());
    }
    if !details.is_empty() {
        reasons.push(UnknownReason::UnsupportedMir(details));
    }
    if !effects.is_empty() {
        reasons.push(UnknownReason::UnsupportedEffect(effects));
    }
    if reasons.len() == 1 {
        reasons.pop().unwrap()
    } else {
        UnknownReason::Multiple(reasons)
    }
}

/// Prove a negated obligation impossible, preserving the caller's solver scope.
/// A satisfiable query is a possible violation, not a concrete execution trace.
pub(crate) fn check_negated<'z3>(solver: &Solver<'z3>, negated: &Bool<'z3>) -> CheckResult {
    solver.push();
    solver.assert(negated);
    let result = match crate::vm::solver::check(solver) {
        SatResult::Unsat => CheckResult::ProvedBySmt,
        SatResult::Sat => CheckResult::Failed,
        SatResult::Unknown => CheckResult::Unknown(UnknownReason::from_solver(solver)),
    };
    solver.pop(1);
    result
}

/// Keep unreachable prefixes distinct from proved optimization opportunities.
pub(crate) enum PredicateProof {
    Unreachable,
    Checked(CheckResult),
}

/// Check a contract property only after complete, reachable replay.
/// As with predicate proofs, callers must separately establish path coverage.
pub(crate) fn prove_property<'z3, 'tcx>(
    state: &VmExecutor<'z3, 'tcx>,
    query: &crate::vm::query_context::QueryContext<'tcx>,
    property: &crate::contract::Property<'tcx>,
    cache: &PropertyCache<'z3>,
) -> PredicateProof {
    match reachable_solver(state, cache) {
        Ok(_) => PredicateProof::Checked(
            super::checker::PropertyChecker.check(state, query, property, cache),
        ),
        Err(result) => result,
    }
}

/// Prove a predicate over a complete state, without assuming the predicate.
/// This strict entry point rejects inline fallbacks as well as stopped replay.
/// Path coverage and the validity of any rewrite remain the caller's duty.
pub(crate) fn prove_predicate<'z3>(
    state: &VmExecutor<'z3, '_>,
    predicate: &Bool<'z3>,
    cache: &PropertyCache<'z3>,
) -> PredicateProof {
    match reachable_solver(state, cache) {
        Ok(solver) => PredicateProof::Checked(check_negated(&solver, &predicate.not())),
        Err(result) => result,
    }
}

/// Prepare a solver only for complete, reachable execution states.
fn reachable_solver<'z3>(
    state: &VmExecutor<'z3, '_>,
    cache: &PropertyCache<'z3>,
) -> Result<Solver<'z3>, PredicateProof> {
    let failure = match state.execution_status() {
        ExecutionStatus::Complete => None,
        ExecutionStatus::Unsupported => Some(unsupported_reason(state.diagnostics())),
        ExecutionStatus::InlineTruncated | ExecutionStatus::InlineFallback => {
            Some(UnknownReason::IncompleteInline)
        }
    };
    if let Some(reason) = failure {
        return Err(PredicateProof::Checked(CheckResult::Unknown(reason)));
    }
    let solver = Solver::new(state.z3_ctx);
    state.assert_path_constraints(&solver);
    let reachable = cache.reachability.get().unwrap_or_else(|| {
        let result = crate::vm::solver::check(&solver);
        if result != SatResult::Unknown {
            cache.reachability.set(Some(result));
        }
        result
    });
    match reachable {
        SatResult::Unsat => Err(PredicateProof::Unreachable),
        SatResult::Unknown => Err(PredicateProof::Checked(CheckResult::Unknown(
            UnknownReason::from_solver(&solver),
        ))),
        SatResult::Sat => Ok(solver),
    }
}
