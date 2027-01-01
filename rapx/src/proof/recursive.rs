//! Inductive postconditions for pure recursive functions.
//! Only return paths with proven descent may assume candidate facts.

mod ensures;
mod induction;

use crate::vm::{
    VmExecutor,
    recursive::{ReturnPath, Summary},
};
use std::{cell::OnceCell, rc::Rc};

use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;
use z3::{
    AstKind, DeclKind, FuncDecl, SatResult, Solver, Sort,
    ast::{Ast, Bool, Dynamic, Int},
};

#[derive(Clone, Debug)]
enum Fact {
    Declared { formals: Vec<Int>, condition: Bool },
    Zero,
    Positive,
    ZeroIffInputsZero,
    Equal(usize),
    AtMost(usize),
    AtLeast(usize),
    Divides(usize),
}

impl Fact {
    fn instantiate(&self, args: &[Int], result: &Int) -> Bool {
        match self {
            Self::Declared { formals, condition } => {
                let bindings: Vec<_> = formals
                    .iter()
                    .zip(std::iter::once(result).chain(args))
                    .collect();
                condition.substitute(&bindings)
            }
            Self::Zero => result.eq(0),
            Self::Positive => result.gt(0),
            Self::ZeroIffInputsZero => result.eq(0).eq(Bool::and(
                &args.iter().map(|arg| arg.eq(0)).collect::<Vec<_>>(),
            )),
            Self::Equal(i) => result.eq(&args[*i]),
            Self::AtMost(i) => result.le(&args[*i]),
            Self::AtLeast(i) => result.ge(&args[*i]),
            Self::Divides(i) => divides(result, &args[*i]),
        }
    }
}

fn divides(d: &Int, n: &Int) -> Bool {
    d.gt(0).implies(n.modulo(d).eq(0))
}

// If d divides y, reducing x modulo nonzero y preserves divisibility by d.
fn remainder_rule(d: &Int, x: &Int, y: &Int, rem: &Int) -> Bool {
    Bool::and(&[y.eq(0).not(), divides(d, y)]).implies(divides(d, x).eq(divides(d, rem)))
}

/// Inlining may expose the first recursive step before the VM applies the
/// summary. Instantiate the same lemma for remainders in actual arguments,
/// including those below a definedness guard.
fn argument_remainders(args: &[Int], result: &Int, constraints: &mut Vec<Bool>) {
    let mut pending: Vec<_> = args.iter().map(|arg| Dynamic::from_ast(arg)).collect();
    let mut seen = crate::compat::FxHashSet::default();
    while let Some(term) = pending.pop() {
        if term.kind() != AstKind::App || !seen.insert(term.clone()) {
            continue;
        }
        if term.decl().kind() == DeclKind::Mod
            && let Some(x) = term.nth_child(0).and_then(|v| v.as_int())
            && let Some(y) = term.nth_child(1).and_then(|v| v.as_int())
            && let Some(rem) = term.as_int()
        {
            constraints.push(remainder_rule(result, &x, &y, &rem));
        }
        pending.extend(term.children());
    }
}

/// Verified templates. The VM can cache and apply them without handling
/// individual candidate kinds or unproved hypotheses.
struct VerifiedSummary {
    function: FuncDecl,
    facts: Vec<Fact>,
    inputs: Vec<Int>,
    paths: Vec<ReturnPath>,
    unique_result: OnceCell<bool>,
}

impl VerifiedSummary {
    fn application(&self, args: &[Int]) -> Int {
        let actuals: Vec<_> = args.iter().map(|a| a as &dyn Ast).collect();
        self.function
            .apply(&actuals)
            .as_int()
            .expect("integer summary")
    }

    // Complete MIR replay and strict descent establish existence on valid
    // inputs. Check uniqueness using only the surviving inductive facts,
    // without the function symbol whose congruence would make this vacuous.
    fn determines_result(&self) -> bool {
        *self.unique_result.get_or_init(|| {
            let solver = Solver::new();
            let left = Int::fresh_const("summary_left");
            let right = Int::fresh_const("summary_right");
            for fact in &self.facts {
                solver.assert(fact.instantiate(&self.inputs, &left));
                solver.assert(fact.instantiate(&self.inputs, &right));
            }
            solver.assert(left.ne(&right));
            crate::solver::check_range_probe(&solver) == SatResult::Unsat
        })
    }

    fn unfold(&self, args: &[Int], result: &Int, depth: usize, budget: &mut usize) -> Bool {
        let mut alternatives = Vec::new();
        // Base paths precede steps. An exhausted branch contributes no witness.
        for path in &self.paths {
            if *budget == 0 || crate::limit::verify_budget_expired() {
                break;
            }
            if depth == 0 && !path.calls.is_empty() {
                break;
            }
            *budget -= 1;
            let mut bindings: Vec<_> = self.inputs.iter().zip(args).collect();
            let returns: Vec<_> = path
                .calls
                .iter()
                .map(|_| Int::fresh_const("witness_return"))
                .collect();
            let mut conditions = Vec::new();
            for ((inputs, output), value) in path.calls.iter().zip(&returns) {
                let actual: Vec<_> = inputs.iter().map(|arg| arg.substitute(&bindings)).collect();
                conditions.push(self.unfold(&actual, value, depth - 1, budget));
                bindings.push((output, value));
            }
            conditions.extend(path.conditions.iter().map(|b| b.substitute(&bindings)));
            conditions.push(result.eq(path.result.substitute(&bindings)));
            alternatives.push(Bool::and(&conditions));
        }
        Bool::or(&alternatives)
    }
}

impl Summary for VerifiedSummary {
    fn arity(&self) -> usize {
        self.function.arity()
    }

    /// Only incomplete summaries need a bounded execution witness.
    fn witness(&self, args: &[Int], result: &Int) -> Option<Bool> {
        if args.len() != self.arity() || self.application(args) != *result {
            return None;
        }
        if self.determines_result() {
            return Some(Bool::and(
                &self
                    .facts
                    .iter()
                    .map(|fact| fact.instantiate(args, result))
                    .collect::<Vec<_>>(),
            ));
        }
        let mut budget = crate::limit::PATH_LIMIT;
        Some(self.unfold(args, result, crate::limit::MAX_INLINE_DEPTH, &mut budget))
    }

    fn constraints(&self, args: &[Int], result: &Int) -> Vec<Bool> {
        // Replay accepts only deterministic scalar computations. Equal inputs
        // must give equal results even when the proved facts are incomplete.
        let value = self.application(args);
        let mut constraints = Vec::with_capacity(self.facts.len() + 1);
        constraints.push(result.eq(value));
        let mut divisibles: Vec<&Int> = Vec::new();
        for fact in &self.facts {
            constraints.push(fact.instantiate(args, result));
            if let Fact::Divides(i) = fact {
                // Z3 does not always derive the quotient identity from two
                // nonlinear divisibility assertions alone.
                let a = &args[*i];
                for &b in &divisibles {
                    let lhs = a.div(result) * b;
                    let rhs = b.div(result) * a;
                    constraints.push(result.gt(0).implies(lhs.eq(&rhs)));
                }
                divisibles.push(a);
            }
        }
        if divisibles.len() >= 2 {
            argument_remainders(args, result, &mut constraints);
        }
        constraints
    }
}

/// A model of necessary postconditions may choose an impossible return value.
/// Only use bounded replay to confirm a failing query.
pub(super) fn confirm_failure<'tcx>(
    vm: &VmExecutor<'tcx>,
    recheck: impl FnOnce(&VmExecutor<'tcx>) -> bool,
) -> bool {
    let summaries = vm.recursive_summaries();
    if summaries.is_empty() {
        return true;
    }
    let solver = Solver::new();
    vm.assert_all(&solver);
    let Some(terms) = crate::solver::referenced_terms(&solver) else {
        return false;
    };
    let mut witnesses = Vec::new();
    for term in terms {
        if term.decl().kind() != DeclKind::Uninterpreted || term.num_children() == 0 {
            continue;
        }
        let Some(result) = term.as_int() else {
            continue;
        };
        let Some(args) = term
            .children()
            .iter()
            .map(|a| a.as_int())
            .collect::<Option<Vec<_>>>()
        else {
            continue;
        };
        if let Some(witness) = summaries.iter().find_map(|s| s.witness(&args, &result)) {
            witnesses.push(witness);
        }
    }
    if witnesses.is_empty() {
        return true;
    }
    // Rule-based failures need a feasible path. A feasible path alone
    // does not establish that the same property can still fail.
    let condition = Bool::and(&witnesses);
    solver.assert(&condition);
    if crate::solver::check(&solver) != SatResult::Sat {
        return false;
    }
    let mut replay = vm.clone();
    replay.push_path_constraint(condition);
    recheck(&replay)
}

fn candidates(arity: usize) -> Vec<Fact> {
    let mut facts = vec![Fact::Zero, Fact::Positive, Fact::ZeroIffInputsZero];
    for i in 0..arity {
        facts.extend([
            Fact::Equal(i),
            Fact::AtMost(i),
            Fact::AtLeast(i),
            Fact::Divides(i),
        ]);
    }
    facts
}

/// Keep unsupported clauses in the total so they are still reported as unproved.
#[derive(Default)]
struct DeclaredGoals {
    count: usize,
    goals: Vec<Fact>,
}

pub(crate) fn infer(
    tcx: TyCtxt<'_>,
    id: DefId,
    ctfe: bool,
    inputs: &[Int],
    mut paths: Vec<ReturnPath>,
) -> Option<Rc<dyn Summary>> {
    let declared = ensures::declared_goals(tcx, id, inputs, |function, formals| {
        VmExecutor::recursive_postcondition(tcx, id, function, formals)
    });
    // An explicit promise may need ordinary bounds as auxiliary
    // invariants. Check both together and recheck after any elimination.
    let mut goals = candidates(inputs.len());
    goals.extend(declared.goals);
    let proved = induction::infer(inputs, &mut paths, goals);
    let proved_count = proved
        .iter()
        .filter(|fact| matches!(fact, Fact::Declared { .. }))
        .count();
    if proved_count < declared.count {
        rap_warn!(
            "{}: {} recursive ensures clause(s) unproved",
            tcx.def_path_str(id),
            declared.count - proved_count
        );
    }
    // Complete, deterministic replay justifies congruence even if no
    // numeric template survives. Never cache a timed-out inference.
    (!crate::limit::verify_budget_expired()).then(|| {
        let sort = Sort::int();
        let name = format!("recursive_{}_{ctfe}", id.index.as_u32());
        Rc::new(VerifiedSummary {
            function: FuncDecl::new(name, &vec![&sort; inputs.len()], &sort),
            facts: proved,
            inputs: inputs.to_vec(),
            paths,
            unique_result: OnceCell::new(),
        }) as Rc<dyn Summary>
    })
}
