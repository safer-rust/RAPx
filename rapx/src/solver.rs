//! Shared Z3 context and solver strategies for analysis and verification.

pub(crate) mod numeric;

use std::cell::Cell;

use crate::compat::FxHashSet;
use crate::limit::{verify_budget_expired, verify_smt_timeout_ms};
use z3::{
    AstKind, Config, DeclKind, Model, Params, SatResult, Solver, Tactic,
    ast::{Ast, Bool, Dynamic},
};

scoped_tls_hkt::scoped_thread_local!(static SOLVER_WORK: for<'a> &'a dyn Fn());

/// Run one analysis with an independent Z3 context on its compiler thread.
pub(crate) fn with_solver_context<R>(timeout_ms: Option<u64>, run: impl FnOnce() -> R) -> R {
    let mut config = Config::new();
    if let Some(timeout_ms) = timeout_ms {
        config.set_timeout_msec(timeout_ms);
    }
    let work = Cell::new(Some(run));
    let result = Cell::new(None);
    // Z3's callback must be Send and Sync. The compiler data stays on this
    // thread and is accessed only while the synchronous callback runs.
    SOLVER_WORK.set(&|| result.set(work.take().map(|run| run())), || {
        z3::with_z3_config(&config, || SOLVER_WORK.with(|run| run()));
    });
    result.into_inner().expect("Z3 context callback ran")
}

/// Share the simplification pipeline across general and arithmetic queries.
fn preprocess() -> Tactic {
    Tactic::new("simplify")
        .and_then(&Tactic::new("propagate-values"))
        .and_then(&Tactic::new("solve-eqs"))
}

fn limit_inline_gomory_cuts() -> bool {
    let version = z3::full_version();
    let version = version.strip_prefix("Z3 ").unwrap_or(version);
    version == "5.5.0" || version.starts_with("5.5.0.")
}

/// Retain the configured solver strategy while capping its verification time.
pub(crate) fn check_original(solver: &Solver) -> SatResult {
    check_original_with_arithmetic(solver, false)
}

fn check_original_with_arithmetic(solver: &Solver, limit_gomory_cuts: bool) -> SatResult {
    match verify_smt_timeout_ms() {
        Some(0) => SatResult::Unknown,
        None if !limit_gomory_cuts => solver.check(),
        timeout => {
            let mut params = Params::new();
            if let Some(timeout) = timeout {
                params.set_u32("timeout", timeout);
            }
            if limit_gomory_cuts {
                params.set_u32("arith.branch_cut_ratio", 5);
            }
            if solver.set_params(&params).is_err() {
                return SatResult::Unknown;
            }
            solver.check()
        }
    }
}

/// Bound optional arithmetic proofs and individual induction queries.
pub(crate) fn check_range_probe(solver: &Solver) -> SatResult {
    let timeout = verify_smt_timeout_ms()
        .unwrap_or(crate::limit::Z3_RANGE_PROBE_TIMEOUT_MS)
        .min(crate::limit::Z3_RANGE_PROBE_TIMEOUT_MS);
    if timeout == 0 {
        return SatResult::Unknown;
    }
    let mut params = Params::new();
    params.set_u32("timeout", timeout);
    if solver.set_params(&params).is_err() {
        return SatResult::Unknown;
    }
    solver.check()
}

fn check_prepared(solver: &Solver, mut params: Params) -> SatResult {
    match verify_smt_timeout_ms() {
        Some(0) => return SatResult::Unknown,
        Some(timeout) => params.set_u32("timeout", timeout),
        None => {}
    }
    if solver.set_params(&params).is_err() {
        return SatResult::Unknown;
    }
    solver.check()
}

/// Copy only the current assertions, leaving the caller's scopes and
/// timeout settings intact. Reuse its context so a model can be read back.
fn prepared_solver(solver: &Solver, tactic: Tactic, resource_limit: u32) -> (Solver, Params) {
    let prepared = tactic.solver();
    let mut params = Params::new();
    params.set_u32("rlimit", resource_limit);
    // On older Z3 versions setting rlimit before the first assertion can
    // drop that assertion from a tactic solver. Load the full goal first.
    for assertion in solver.get_assertions() {
        prepared.assert(&assertion);
    }
    (prepared, params)
}

/// Reduce integer division and remainders before search. This avoids
/// expensive mixed arithmetic reasoning for masked and shifted offsets.
fn arithmetic_solver(solver: &Solver, strategy: &str) -> (Solver, Params) {
    let tactic = preprocess()
        .and_then(&Tactic::new("purify-arith"))
        .and_then(&Tactic::new(strategy));
    prepared_solver(solver, tactic, crate::limit::Z3_ARITH_RLIMIT)
}

/// Prefer linear arithmetic for inline feasibility queries.
pub(crate) fn check_inline(solver: &Solver) -> SatResult {
    if verify_budget_expired() {
        return SatResult::Unknown;
    }
    let (prepared, params) = arithmetic_solver(solver, "qflia");
    match check_prepared(&prepared, params) {
        // Z3 5.5.0 can crash in Gomory cuts during the default fallback
        // for inline feasibility. Keep the bounded tactic passes first.
        SatResult::Unknown => check_with_fallback(solver, |solver| {
            check_original_with_arithmetic(solver, limit_inline_gomory_cuts())
        }),
        result => result,
    }
}

/// Read the model from the solver that actually established satisfiability.
pub(crate) fn model(solver: &Solver) -> Option<Model> {
    if verify_budget_expired() {
        return None;
    }
    let (prepared, params) = arithmetic_solver(solver, "smt");
    match check_prepared(&prepared, params) {
        SatResult::Sat => prepared.get_model(),
        SatResult::Unknown if check_original(solver) == SatResult::Sat => solver.get_model(),
        _ => None,
    }
}

/// Status-only queries share a bounded tactic pass. The original solver
/// supplies diagnostics if all strategies return UNKNOWN.
pub(crate) fn check(solver: &Solver) -> SatResult {
    check_with_fallback(solver, check_original)
}

fn check_with_fallback(solver: &Solver, fallback: impl FnOnce(&Solver) -> SatResult) -> SatResult {
    if verify_budget_expired() {
        return SatResult::Unknown;
    }
    let (prepared, params) = arithmetic_solver(solver, "smt");
    match check_prepared(&prepared, params) {
        SatResult::Unknown => check_fallbacks(solver, fallback),
        result => result,
    }
}

/// Collect ground applications once. A binder prevents ground-only optimizations.
pub(crate) fn referenced_terms(solver: &Solver) -> Option<FxHashSet<Dynamic>> {
    let mut seen = FxHashSet::default();
    let mut pending: Vec<_> = solver
        .get_assertions()
        .iter()
        .map(|term| Dynamic::from_ast(term))
        .collect();
    while let Some(term) = pending.pop() {
        match term.kind() {
            AstKind::Quantifier | AstKind::Var => return None,
            AstKind::App if seen.insert(term.clone()) => pending.extend(term.children()),
            _ => {}
        }
    }
    Some(seen)
}

/// First try a weaker formula for a proof and a stronger, specialized
/// formula for a witness. All inconclusive attempts fall through to the
/// original solver with its usual timeout and diagnostics.
/// Callers must use only the returned status, as a fast result does not
/// populate the original solver's model or unsat core.
fn check_fallbacks(solver: &Solver, fallback: impl FnOnce(&Solver) -> SatResult) -> SatResult {
    if verify_budget_expired() {
        return SatResult::Unknown;
    }
    let Some(terms) = referenced_terms(solver) else {
        return fallback(solver);
    };
    let conversions: Vec<_> = terms
        .into_iter()
        .filter(|term| matches!(term.decl().kind(), DeclKind::Bv2int | DeclKind::Int2bv))
        .collect();
    if conversions.is_empty() {
        return fallback(solver);
    }

    let conversion_params = || {
        let mut params = Params::new();
        params.set_u32("rlimit", crate::limit::Z3_CONVERSION_RLIMIT);
        params
    };
    let assertions = solver.get_assertions();
    let relaxed = Solver::new();
    let replacements: Vec<_> = conversions
        .iter()
        .map(|term| Dynamic::fresh_const("word_value", &term.get_sort()))
        .collect();
    let substitutions: Vec<_> = conversions.iter().zip(&replacements).collect();
    for assertion in &assertions {
        relaxed.assert(&assertion.substitute(&substitutions));
    }
    match check_prepared(&relaxed, conversion_params()) {
        // Every model of the original ground formula interprets each fresh
        // value as the concrete result of its corresponding conversion.
        SatResult::Unsat => return SatResult::Unsat,
        SatResult::Unknown => return fallback(solver),
        SatResult::Sat => {}
    }
    let Some(model) = relaxed.get_model() else {
        return fallback(solver);
    };

    // Fix only inputs to the bitwise computation using the candidate model.
    // Simplification can then evaluate the bitwise computation before solving
    // the rest of the original formula. A failed candidate proves nothing.
    let mut visited = FxHashSet::default();
    let mut values = Vec::new();
    let mut pending = conversions;
    while let Some(term) = pending.pop() {
        if term.kind() != AstKind::App || !visited.insert(term.clone()) {
            continue;
        }
        if term.decl().kind() == DeclKind::Uninterpreted && term.num_children() == 0 {
            if let Some(value) = model.eval(&term, true)
                && (value.kind() == AstKind::Numeral
                    || value
                        .as_bool()
                        .is_some_and(|value| value.as_bool().is_some()))
            {
                values.push((term, value));
            }
        } else {
            pending.extend(term.children());
        }
    }
    if !values.is_empty() {
        let substitutions: Vec<_> = values.iter().map(|(term, value)| (term, value)).collect();
        let specialized = Solver::new();
        for assertion in &assertions {
            specialized.assert(&assertion.substitute(&substitutions).simplify());
        }
        if check_prepared(&specialized, conversion_params()) == SatResult::Sat {
            return SatResult::Sat;
        }
    }
    fallback(solver)
}

/// Try another arithmetic strategy on a byte bound with a symbolic divisor.
/// Only a proof discharges the bound. The original assertions are unchanged.
pub(crate) fn prove_symbolic_division_bound(solver: &Solver, negated_bound: &Bool) -> bool {
    let mut pending = vec![Dynamic::from_ast(negated_bound)];
    let mut visited = FxHashSet::default();
    while let Some(term) = pending.pop() {
        if term.kind() != AstKind::App || !visited.insert(term.clone()) {
            continue;
        }
        if term.decl().kind() == DeclKind::Idiv
            && term
                .nth_child(1)
                .is_some_and(|divisor| divisor.kind() != AstKind::Numeral)
        {
            let tactic = preprocess().and_then(&Tactic::new("qfnia"));
            let (prepared, params) =
                prepared_solver(solver, tactic, crate::limit::Z3_DIVISION_RLIMIT);
            return check_prepared(&prepared, params) == SatResult::Unsat;
        }
        pending.extend(term.children());
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;
    use z3::ast::Int;

    #[test]
    fn tactic_preserves_scopes_and_reconstructs_model() {
        let solver = Solver::new();
        let x = Int::new_const("x");
        let equality = x.eq(&Int::from_i64(42));
        solver.assert(&equality);
        solver.push();
        solver.assert(&equality.not());
        assert_eq!(check(&solver), SatResult::Unsat);
        assert!(model(&solver).is_none());
        solver.pop(1).expect("solver scope was pushed");
        assert_eq!(check(&solver), SatResult::Sat);
        let value = model(&solver).unwrap().eval(&x, true).unwrap();
        assert_eq!(value.as_i64(), Some(42));
    }
}
