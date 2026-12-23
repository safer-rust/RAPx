//! Houdini inference over the return paths of a recursive function.

use super::{Fact, ReturnPath, divides};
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
        for (x, y, rem) in &self.remainders {
            let d = &self.result;
            s.assert(divides(d, y).implies(divides(d, x).eq(divides(d, rem))));
        }
        s
    }

    fn retain_proved(&self, inputs: &[Int], facts: &mut Vec<Fact>) {
        if verify_budget_expired() || facts.is_empty() {
            facts.clear();
            return;
        }
        let solver = self.induction_solver(facts);
        facts.retain(|fact| {
            let goal = fact.instantiate(inputs, &self.result).simplify();
            if let Some(value) = goal.as_bool() {
                return value;
            }
            solver.push();
            solver.assert(goal.not());
            let proved = solver::check_range_probe(&solver) == SatResult::Unsat;
            solver.pop(1).expect("recursive fact scope was pushed");
            proved
        });
    }
}

pub(super) fn infer(inputs: &[Int], mut paths: Vec<ReturnPath>, mut facts: Vec<Fact>) -> Vec<Fact> {
    // Base cases never assume candidates, so their proofs survive eliminations.
    paths.sort_by_key(|path| path.calls.len());
    let (base, steps) = paths.split_at(paths.partition_point(|path| path.calls.is_empty()));
    for path in base {
        path.retain_proved(inputs, &mut facts);
    }
    // Only the inductive steps can depend on a discarded hypothesis.
    loop {
        let before = facts.len();
        for path in steps {
            path.retain_proved(inputs, &mut facts);
        }
        if facts.len() == before {
            return facts;
        }
    }
}
