//! Inductive postconditions for pure recursive integer functions.
//! Only templates survive inference. Symbolic inputs belong to a single proof
//! and are never shared between a callee and its callers.

mod constants;
mod ensures;
mod replay;

use rustc_hir::def_id::DefId;
use rustc_middle::mir::{Body, Local, Operand};
use rustc_middle::ty::{TyCtxt, TyKind};
use z3::{
    SatResult, Solver,
    ast::{Ast, Bool, Int},
};

use super::{VmExecutor, solver, value::VmValue};
use crate::{analysis::callgraph::has_static_cycle, limit::verify_budget_expired};

#[derive(Clone, Debug)]
pub(super) enum Fact {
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

fn scalar_body<'tcx>(tcx: TyCtxt<'tcx>, id: DefId, ctfe: bool) -> Option<&'tcx Body<'tcx>> {
    if !id.is_local()
        || !matches!(
            tcx.def_kind(id),
            rustc_hir::def::DefKind::Fn | rustc_hir::def::DefKind::AssocFn
        )
        || !tcx.is_mir_available(id)
        || tcx.fn_sig(id).skip_binder().safety().is_unsafe()
        || tcx.trait_of_assoc(id).is_some()
        || crate::compat::get_all_attrs(tcx, id)
            .iter()
            .any(|attr| crate::contract::attr::is_rapx_named_attr(attr, "requires"))
        || (ctfe && !tcx.is_const_fn(id))
    {
        return None;
    }
    let body = if ctfe {
        tcx.mir_for_ctfe(id)
    } else {
        tcx.optimized_mir(id)
    };
    if body.arg_count == 0
        || !matches!(body.return_ty().kind(), TyKind::Uint(_))
        || !body
            .local_decls
            .iter()
            .take(body.arg_count + 1)
            .all(|decl| decl.ty == body.return_ty())
    {
        return None;
    }
    Some(body)
}

struct ReturnPath {
    conditions: Vec<Bool>,
    calls: Vec<(Vec<Int>, Int)>,
    result: Int,
    remainders: Vec<(Int, Int, Int)>,
}

impl ReturnPath {
    fn retain_proved(&self, inputs: &[Int], facts: &mut Vec<Fact>) {
        let s = Solver::new();
        for condition in &self.conditions {
            s.assert(condition);
        }
        // Only smaller invocations may assume the current conjunction.
        for (args, value) in &self.calls {
            for fact in facts.iter() {
                s.assert(fact.instantiate(args, value));
            }
        }
        // For any positive d dividing y, d divides x iff it divides x % y.
        // Instantiate this arithmetic lemma at each observed remainder.
        for (x, y, rem) in &self.remainders {
            let d = &self.result;
            s.assert(divides(d, y).implies(divides(d, x).eq(divides(d, rem))));
        }
        facts.retain(|fact| {
            let goal = fact.instantiate(inputs, &self.result).simplify();
            if let Some(value) = goal.as_bool() {
                return value;
            }
            s.push();
            s.assert(goal.not());
            let proved = solver::check_range_probe(&s) == SatResult::Unsat;
            s.pop(1).expect("recursive fact scope was pushed");
            proved
        });
    }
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

fn infer(inputs: &[Int], mut paths: Vec<ReturnPath>, mut facts: Vec<Fact>) -> Vec<Fact> {
    // Base cases first: remove false hypotheses before checking recursive paths.
    paths.sort_by_key(|path| path.calls.len());
    // Houdini: a proof depending on a discarded hypothesis must be repeated.
    loop {
        let before = facts.len();
        for path in &paths {
            if verify_budget_expired() || facts.is_empty() {
                return Vec::new();
            }
            path.retain_proved(inputs, &mut facts);
        }
        if facts.len() == before {
            return facts;
        }
    }
}

impl<'tcx> VmExecutor<'tcx> {
    fn recursive_facts(&mut self, id: DefId, ctfe: bool) -> Vec<Fact> {
        if let Some(facts) = self
            .path_state
            .constraints
            .term_caches
            .recursive
            .get(&(id, ctfe))
        {
            return facts.clone();
        }
        let facts = self.infer_recursive(id, ctfe).unwrap_or_default();
        self.path_state
            .constraints
            .term_caches
            .recursive
            .insert((id, ctfe), facts.clone());
        facts
    }

    fn infer_recursive(&self, id: DefId, ctfe: bool) -> Option<Vec<Fact>> {
        let tcx = self.tcx;
        let body = scalar_body(tcx, id, ctfe)?;
        if !has_static_cycle(id, |callee| {
            if verify_budget_expired() {
                return None;
            }
            scalar_body(tcx, callee, ctfe).filter(|b| b.return_ty() == body.return_ty())
        }) {
            return None;
        }
        let (inputs, paths) = replay::collect(tcx, id, body, ctfe)?;
        let (count, declared) = self.recursive_ensures(id, &inputs);
        // An explicit promise may need ordinary bounds as auxiliary
        // invariants. Check both together and recheck after any elimination.
        let mut goals = candidates(inputs.len());
        goals.extend(declared);
        let proved = infer(&inputs, paths, goals);
        let proved_count = proved
            .iter()
            .filter(|fact| matches!(fact, Fact::Declared { .. }))
            .count();
        if proved_count < count {
            rap_warn!(
                "{}: {} recursive ensures clause(s) unproved",
                tcx.def_path_str(id),
                count - proved_count
            );
        }
        Some(proved)
    }

    fn apply_recursive_facts(&mut self, facts: &[Fact], args: &[Int], result: &Int) {
        let mut divisibles: Vec<&Int> = Vec::new();
        for fact in facts {
            self.push_path_constraint(fact.instantiate(args, result));
            if let Fact::Divides(i) = fact {
                // Z3 does not always derive the quotient identity from two
                // nonlinear divisibility assertions alone.
                let a = &args[*i];
                for &b in &divisibles {
                    let lhs = a.div(result) * b;
                    let rhs = b.div(result) * a;
                    self.push_path_constraint(result.gt(0).implies(lhs.eq(&rhs)));
                }
                divisibles.push(a);
            }
        }
    }

    pub(super) fn summarize_recursive_call(
        &mut self,
        id: DefId,
        func: &Operand<'tcx>,
        values: &[VmValue<'tcx>],
        dest: Local,
    ) -> bool {
        let ty = self.frame_body().local_decls[dest].ty;
        if !id.is_local()
            || self.path_state.memory_events.is_some()
            || !matches!(ty.kind(), TyKind::Uint(_))
            || !values.iter().all(|v| v.ty == ty)
            || func.const_fn_def().map(|(target, _)| target) != Some(id)
        {
            return false;
        }
        let facts = self.recursive_facts(id, false);
        if facts.is_empty() || self.tcx.optimized_mir(id).arg_count != values.len() {
            return false;
        }
        let args: Vec<_> = values.iter().map(|v| v.z3_term.clone()).collect();
        let result = self.fresh_integer_input("recursive_return", ty);
        self.apply_recursive_facts(&facts, &args, &result);
        self.set_local(dest, VmValue::new(result, ty));
        true
    }
}
