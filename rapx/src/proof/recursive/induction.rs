//! Houdini inference over the return paths of a recursive function.

use super::{Fact, ReturnPath, remainder_rule};
use crate::{limit::verify_budget_expired, solver};
use z3::{
    SatResult, Solver,
    ast::{Ast, Int},
};

impl ReturnPath {
    fn induction_solver(&self, facts: &[Fact]) -> Solver {
        let s = Solver::new();
        for condition in &self.conditions {
            s.assert(condition);
        }
        // Only smaller invocations may assume the current conjunction.
        for (args, value) in &self.calls {
            for fact in facts {
                s.assert(fact.instantiate(args, value));
            }
        }
        // For any positive d dividing y, d divides x iff it divides x % y.
        // Instantiate this arithmetic lemma at each observed remainder.
        if !facts
            .iter()
            .any(|fact| matches!(fact, Fact::Divides(_) | Fact::Declared { .. }))
        {
            return s;
        }
        for (x, y, rem) in &self.remainders {
            let d = &self.result;
            s.assert(remainder_rule(d, x, y, rem));
        }
        s
    }
}

fn check_paths(inputs: &[Int], paths: &[ReturnPath], facts: &[Fact]) -> Vec<bool> {
    let mut keep = vec![true; facts.len()];
    for path in paths {
        if verify_budget_expired() {
            return Vec::new();
        }
        if !keep.contains(&true) {
            break;
        }
        let solver = std::cell::LazyCell::new(|| path.induction_solver(facts));
        let mut equal = vec![false; inputs.len()];
        for (fact, proved) in facts.iter().zip(&mut keep) {
            if !*proved {
                continue;
            }
            // Equality proves both bounds and guarded divisibility on this
            // path. Recompute the implication in every round.
            if let Fact::AtMost(i) | Fact::AtLeast(i) | Fact::Divides(i) = fact
                && equal[*i]
            {
                continue;
            }
            let goal = fact.instantiate(inputs, &path.result).simplify();
            // A false goal still holds on a path excluded by induction.
            if goal.as_bool() != Some(true) {
                solver.push();
                solver.assert(goal.not());
                *proved = solver::check_range_probe(&solver) == SatResult::Unsat;
                solver.pop(1).expect("recursive fact scope was pushed");
            }
            if let Fact::Equal(i) = fact {
                equal[*i] = *proved;
            }
        }
    }
    keep
}

pub(super) fn infer(inputs: &[Int], paths: &mut [ReturnPath], facts: Vec<Fact>) -> Vec<Fact> {
    // Base cases never assume candidates, so their proofs survive eliminations.
    paths.sort_by_key(|path| path.calls.len());
    let (base, steps) = paths.split_at(paths.partition_point(|path| path.calls.is_empty()));
    let initial = check_paths(inputs, base, &facts);
    let candidates = facts
        .into_iter()
        .zip(initial)
        .filter_map(|(fact, proved)| proved.then_some(fact))
        .collect();
    crate::proof::houdini::infer(
        candidates,
        verify_budget_expired,
        |facts| check_paths(inputs, steps, facts),
        |&proved| proved,
    )
    .map_or_else(Vec::new, |(proved, _)| proved)
}
