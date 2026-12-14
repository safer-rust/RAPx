//! Solver strategies for VM and property queries.

use crate::compat::FxHashSet;
use z3::{
    AstKind, Config, Context, DeclKind, Params, SatResult, Solver, Tactic,
    ast::{Ast, Bool, Dynamic},
};

/// Preprocess a query before SMT search, falling back to the original solver
/// when the bounded attempt is inconclusive. Only the returned status is valid;
/// the original solver's model and unsat core are not populated by this attempt.
pub(crate) fn check_preprocessed(solver: &Solver<'_>) -> SatResult {
    match check_with_tactic(solver, "smt", 50_000) {
        SatResult::Unknown => solver.check(),
        result => result,
    }
}

fn check_with_tactic(solver: &Solver<'_>, tactic: &str, resource_limit: u32) -> SatResult {
    let ctx = Context::new(&Config::new());
    let prepared = Tactic::new(&ctx, "simplify")
        .and_then(&Tactic::new(&ctx, "propagate-values"))
        .and_then(&Tactic::new(&ctx, "solve-eqs"))
        .and_then(&Tactic::new(&ctx, tactic))
        .solver();
    let mut params = Params::new(&ctx);
    params.set_u32("rlimit", resource_limit);
    prepared.set_params(&params);
    for assertion in solver.get_assertions() {
        prepared.assert(&assertion.translate(&ctx));
    }
    prepared.check()
}

/// First try a weaker formula for a proof and a stronger, specialized
/// formula for a witness. All inconclusive attempts fall through to the
/// original solver with its usual timeout and diagnostics.
/// Callers must use only the returned status, as a fast result does not
/// populate the original solver's model or unsat core.
pub(crate) fn check<'z3>(solver: &Solver<'z3>) -> SatResult {
    let assertions = solver.get_assertions();
    let mut visited = FxHashSet::default();
    let mut pending: Vec<_> = assertions
        .iter()
        .map(|term| Dynamic::from_ast(term))
        .collect();
    let mut conversions = Vec::new();
    while let Some(term) = pending.pop() {
        match term.kind() {
            AstKind::Quantifier | AstKind::Var => return solver.check(),
            AstKind::App if visited.insert(term.clone()) => {
                if matches!(term.decl().kind(), DeclKind::BV2INT | DeclKind::INT2BV) {
                    conversions.push(term.clone());
                }
                pending.extend(term.children());
            }
            _ => {}
        }
    }
    if conversions.is_empty() {
        return solver.check();
    }

    let ctx = solver.get_context();
    let mut params = Params::new(ctx);
    // Use a deterministic work budget for each speculative solve. This also
    // avoids arming a short timeout alongside the context's existing timeout.
    params.set_u32("rlimit", 50_000);
    let relaxed = Solver::new(ctx);
    relaxed.set_params(&params);
    let replacements: Vec<_> = conversions
        .iter()
        .map(|term| Dynamic::fresh_const(ctx, "word_value", &term.get_sort()))
        .collect();
    let substitutions: Vec<_> = conversions.iter().zip(&replacements).collect();
    for assertion in &assertions {
        relaxed.assert(&assertion.substitute(&substitutions));
    }
    match relaxed.check() {
        // Every model of the original ground formula interprets each fresh
        // value as the concrete result of its corresponding conversion.
        SatResult::Unsat => return SatResult::Unsat,
        SatResult::Unknown => return solver.check(),
        SatResult::Sat => {}
    }
    let Some(model) = relaxed.get_model() else {
        return solver.check();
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
        specialized.set_params(&params);
        for assertion in &assertions {
            specialized.assert(&assertion.substitute(&substitutions).simplify());
        }
        if specialized.check() == SatResult::Sat {
            return SatResult::Sat;
        }
    }
    solver.check()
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
            return check_with_tactic(solver, "qfnia", 3_000_000) == SatResult::Unsat;
        }
        pending.extend(term.children());
    }
    false
}
