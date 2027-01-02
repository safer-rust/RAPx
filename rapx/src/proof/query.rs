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

/// The caller has asserted the violation. SAT yields a candidate failure.
pub(super) fn check_violation(solver: &Solver) -> CheckResult {
    match crate::solver::check(solver) {
        SatResult::Unsat => CheckResult::ProvedBySmt,
        SatResult::Sat => CheckResult::Failed,
        SatResult::Unknown => CheckResult::Unknown(UnknownReason::from_solver(solver)),
    }
}

/// Prove a negated obligation impossible, preserving the caller's solver scope.
/// A satisfiable query is a possible violation, not a concrete execution trace.
pub(crate) fn check_negated(solver: &Solver, negated: &Bool) -> CheckResult {
    solver.push();
    solver.assert(negated);
    let result = check_violation(solver);
    solver.pop(1).expect("solver scope was pushed");
    result
}

/// Keep unreachable prefixes distinct from proved optimization opportunities.
pub(crate) enum PredicateProof {
    Unreachable,
    Checked(CheckResult),
}

/// Check a contract property only after complete, reachable replay.
/// As with predicate proofs, callers must separately establish path coverage.
pub(crate) fn prove_property<'tcx>(
    state: &VmExecutor<'tcx>,
    query: &crate::vm::query_context::QueryContext<'tcx>,
    property: &crate::contract::Property<'tcx>,
    cache: &PropertyCache,
) -> PredicateProof {
    match reachable_solver(state, cache) {
        Ok(_) => PredicateProof::Checked(
            super::checker::PropertyChecker::default().check(state, query, property, cache),
        ),
        Err(result) => result,
    }
}

/// Prove a predicate over a complete state, without assuming the predicate.
/// This strict entry point rejects inline fallbacks as well as stopped replay.
/// Path coverage and the validity of any rewrite remain the caller's duty.
pub(crate) fn prove_predicate(
    state: &VmExecutor<'_>,
    predicate: &Bool,
    cache: &PropertyCache,
) -> PredicateProof {
    match reachable_solver(state, cache) {
        Ok(solver) => PredicateProof::Checked(check_negated(&solver, &predicate.not())),
        Err(result) => result,
    }
}

/// A feasible counterexample requires complete execution of its prefix.
pub(super) fn incomplete_reason(state: &VmExecutor<'_>) -> Option<UnknownReason> {
    match state.execution_status() {
        ExecutionStatus::Complete => None,
        ExecutionStatus::Unsupported => Some(unsupported_reason(state.diagnostics())),
        ExecutionStatus::InlineTruncated | ExecutionStatus::InlineFallback => {
            Some(UnknownReason::IncompleteInline)
        }
    }
}

/// Prepare a solver only for complete, reachable execution states.
fn reachable_solver(
    state: &VmExecutor<'_>,
    cache: &PropertyCache,
) -> Result<Solver, PredicateProof> {
    if let Some(reason) = incomplete_reason(state) {
        return Err(PredicateProof::Checked(CheckResult::Unknown(reason)));
    }
    let solver = Solver::new();
    state.assert_path_constraints(&solver);
    match cache.reachability(&solver) {
        SatResult::Unsat => Err(PredicateProof::Unreachable),
        SatResult::Unknown => Err(PredicateProof::Checked(CheckResult::Unknown(
            UnknownReason::from_solver(&solver),
        ))),
        SatResult::Sat => Ok(solver),
    }
}
