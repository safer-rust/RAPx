//! Solver strategies for VM and property queries.

use crate::compat::FxHashSet;
use crate::limit::{verify_budget_expired, verify_smt_timeout_ms};
use z3::{
    AstKind, Context, DeclKind, Model, Params, SatResult, Solver, Tactic,
    ast::{Ast, Bool, Dynamic},
};

/// Share the simplification pipeline across general and arithmetic queries.
fn preprocess(ctx: &Context) -> Tactic<'_> {
    Tactic::new(ctx, "simplify")
        .and_then(&Tactic::new(ctx, "propagate-values"))
        .and_then(&Tactic::new(ctx, "solve-eqs"))
}

/// Retain the configured solver strategy while capping its verification time.
pub(crate) fn check_original(solver: &Solver<'_>) -> SatResult {
    match verify_smt_timeout_ms() {
        Some(0) => SatResult::Unknown,
        Some(timeout) => {
            let mut params = Params::new(solver.get_context());
            params.set_u32("timeout", timeout);
            solver.set_params(&params);
            solver.check()
        }
        None => solver.check(),
    }
}

fn check_prepared(solver: &Solver<'_>, mut params: Params<'_>) -> SatResult {
    match verify_smt_timeout_ms() {
        Some(0) => return SatResult::Unknown,
        Some(timeout) => params.set_u32("timeout", timeout),
        None => {}
    }
    solver.set_params(&params);
    solver.check()
}

/// Copy only the current assertions, leaving the caller's scopes and
/// timeout settings intact. Reuse its context so a model can be read back.
fn prepared_solver<'ctx>(
    solver: &Solver<'ctx>,
    tactic: Tactic<'ctx>,
    resource_limit: u32,
) -> (Solver<'ctx>, Params<'ctx>) {
    let prepared = tactic.solver();
    let mut params = Params::new(solver.get_context());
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
fn arithmetic_solver<'ctx>(solver: &Solver<'ctx>, strategy: &str) -> (Solver<'ctx>, Params<'ctx>) {
    let ctx = solver.get_context();
    let tactic = preprocess(ctx)
        .and_then(&Tactic::new(ctx, "purify-arith"))
        .and_then(&Tactic::new(ctx, strategy));
    prepared_solver(solver, tactic, crate::limit::Z3_ARITH_RLIMIT)
}

/// Prefer linear arithmetic for inline feasibility queries.
pub(crate) fn check_inline(solver: &Solver<'_>) -> SatResult {
    if verify_budget_expired() {
        return SatResult::Unknown;
    }
    let (prepared, params) = arithmetic_solver(solver, "qflia");
    match check_prepared(&prepared, params) {
        SatResult::Unknown => check(solver),
        result => result,
    }
}

/// Read the model from the solver that actually established satisfiability.
pub(crate) fn model<'ctx>(solver: &Solver<'ctx>) -> Option<Model<'ctx>> {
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
pub(crate) fn check(solver: &Solver<'_>) -> SatResult {
    if verify_budget_expired() {
        return SatResult::Unknown;
    }
    let (prepared, params) = arithmetic_solver(solver, "smt");
    match check_prepared(&prepared, params) {
        SatResult::Unknown => check_fallbacks(solver),
        result => result,
    }
}

/// Collect ground applications once. A binder prevents ground-only optimizations.
pub(super) fn referenced_terms<'z3>(solver: &Solver<'z3>) -> Option<FxHashSet<Dynamic<'z3>>> {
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
fn check_fallbacks<'z3>(solver: &Solver<'z3>) -> SatResult {
    if verify_budget_expired() {
        return SatResult::Unknown;
    }
    let Some(terms) = referenced_terms(solver) else {
        return check_original(solver);
    };
    let conversions: Vec<_> = terms
        .into_iter()
        .filter(|term| matches!(term.decl().kind(), DeclKind::BV2INT | DeclKind::INT2BV))
        .collect();
    if conversions.is_empty() {
        return check_original(solver);
    }

    let ctx = solver.get_context();
    let conversion_params = || {
        let mut params = Params::new(ctx);
        params.set_u32("rlimit", crate::limit::Z3_CONVERSION_RLIMIT);
        params
    };
    let assertions = solver.get_assertions();
    let relaxed = Solver::new(ctx);
    let replacements: Vec<_> = conversions
        .iter()
        .map(|term| Dynamic::fresh_const(ctx, "word_value", &term.get_sort()))
        .collect();
    let substitutions: Vec<_> = conversions.iter().zip(&replacements).collect();
    for assertion in &assertions {
        relaxed.assert(&assertion.substitute(&substitutions));
    }
    match check_prepared(&relaxed, conversion_params()) {
        // Every model of the original ground formula interprets each fresh
        // value as the concrete result of its corresponding conversion.
        SatResult::Unsat => return SatResult::Unsat,
        SatResult::Unknown => return check_original(solver),
        SatResult::Sat => {}
    }
    let Some(model) = relaxed.get_model() else {
        return check_original(solver);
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
        if term.decl().kind() == DeclKind::UNINTERPRETED && term.num_children() == 0 {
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
        let specialized = Solver::new(ctx);
        for assertion in &assertions {
            specialized.assert(&assertion.substitute(&substitutions).simplify());
        }
        if check_prepared(&specialized, conversion_params()) == SatResult::Sat {
            return SatResult::Sat;
        }
    }
    check_original(solver)
}

/// Try another arithmetic strategy on a byte bound with a symbolic divisor.
/// Only a proof discharges the bound. The original assertions are unchanged.
pub(crate) fn prove_symbolic_division_bound<'z3>(
    solver: &Solver<'z3>,
    negated_bound: &Bool<'z3>,
) -> bool {
    let mut pending = vec![Dynamic::from_ast(negated_bound)];
    let mut visited = FxHashSet::default();
    while let Some(term) = pending.pop() {
        if term.kind() != AstKind::App || !visited.insert(term.clone()) {
            continue;
        }
        if term.decl().kind() == DeclKind::IDIV
            && term
                .nth_child(1)
                .is_some_and(|divisor| divisor.kind() != AstKind::Numeral)
        {
            let ctx = solver.get_context();
            let tactic = preprocess(ctx).and_then(&Tactic::new(ctx, "qfnia"));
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
    use z3::{Config, ast::Int};

    #[test]
    fn tactic_preserves_scopes_and_reconstructs_model() {
        let ctx = Context::new(&Config::new());
        let solver = Solver::new(&ctx);
        let x = Int::new_const(&ctx, "x");
        let equality = x._eq(&Int::from_i64(&ctx, 42));
        solver.assert(&equality);
        solver.push();
        solver.assert(&equality.not());
        assert_eq!(check(&solver), SatResult::Unsat);
        assert!(model(&solver).is_none());
        solver.pop(1);
        assert_eq!(check(&solver), SatResult::Sat);
        let value = model(&solver).unwrap().eval(&x, true).unwrap();
        assert_eq!(value.as_i64(), Some(42));
    }
}
