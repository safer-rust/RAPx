//! Select and replay recursive MIR, then apply verified summaries at call sites.

mod constants;
mod replay;

use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    Body, Local, Operand, START_BLOCK, Statement, StatementKind, TerminatorKind,
};
use rustc_middle::ty::{TyCtxt, TyKind};
use std::{cell::RefCell, rc::Rc};
use z3::{
    DeclKind, Solver,
    ast::{Ast, Bool, Int},
};

use super::{VmExecutor, value::VmValue};
use crate::{
    analysis::callgraph::has_static_cycle,
    compat::{FxHashMap, MirTerminatorExt as _},
    limit::verify_budget_expired,
};

pub(crate) struct ReturnPath {
    pub(crate) conditions: Vec<Bool>,
    pub(crate) calls: Vec<(Vec<Int>, Int)>,
    pub(crate) result: Int,
    pub(crate) remainders: Vec<(Int, Int, Int)>,
}

/// An opaque proved summary. Witnesses may only confirm counterexamples.
pub(crate) trait Summary {
    fn arity(&self) -> usize;
    fn constraints(&self, args: &[Int], result: &Int) -> Vec<Bool>;
    fn witness(&self, args: &[Int], result: &Int) -> Option<Bool>;
}

pub(crate) type Infer =
    fn(TyCtxt<'_>, DefId, bool, &[Int], Vec<ReturnPath>) -> Option<Rc<dyn Summary>>;

/// Cache both proved summaries and misses across paths in one Z3 session.
/// Inference starts with fresh inputs and never assumes caller constraints.
type Entries = FxHashMap<(DefId, bool), Option<Rc<dyn Summary>>>;
pub(super) type SummaryCache = Rc<RefCell<Entries>>;

fn bookkeeping(stmt: &Statement<'_>) -> bool {
    matches!(
        stmt.kind,
        StatementKind::StorageLive(_)
            | StatementKind::StorageDead(_)
            | StatementKind::ConstEvalCounter
            | StatementKind::Nop
    )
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
            .any(crate::contract::attr::has_requirement)
        || (ctfe && !tcx.is_const_fn(id))
    {
        return None;
    }
    let body = if ctfe {
        tcx.mir_for_ctfe(id)
    } else {
        tcx.optimized_mir(id)
    };
    let ty = body.return_ty();
    if body.arg_count == 0 || !matches!(ty.kind(), TyKind::Uint(_)) {
        return None;
    }
    // Parameters must match the return type. Only temporaries may also
    // hold comparisons, checked arithmetic pairs or a never-typed
    // temporary emitted for an explicit tail call.
    let mut locals = body.local_decls.iter().skip(1);
    if !locals.by_ref().take(body.arg_count).all(|d| d.ty == ty) {
        return None;
    }
    locals
        .all(|d| {
            d.ty == ty
                || d.ty == tcx.types.bool
                || d.ty.is_never()
                || super::layout::overflow_pair(d.ty, ty)
        })
        .then_some(body)
}

impl<'tcx> VmExecutor<'tcx> {
    /// Evaluate a Rust postcondition with fresh formal inputs, independently
    /// of the caller. Only closed expressions can be reused at recursive calls.
    pub(crate) fn recursive_postcondition(
        tcx: TyCtxt<'tcx>,
        id: DefId,
        function: DefId,
        formals: &[Int],
    ) -> Option<Bool> {
        let (result, args) = formals.split_first()?;
        let mut vm = Self::new(tcx, id, None, Default::default());
        let ty = vm.frame_body().return_ty();
        for term in formals {
            vm.constrain_integer_input(term, ty);
        }
        vm.path_state.constraints.predicate_inputs = Some(
            args.iter()
                .map(|term| VmValue::new(term.clone(), ty))
                .collect(),
        );
        vm.set_local(
            rustc_middle::mir::RETURN_PLACE,
            VmValue::new(result.clone(), ty),
        );
        let predicate = crate::contract::RustPredicate::Ensures { function };
        let condition = vm.eval_rust_predicate(predicate, None)?.simplify();
        let solver = Solver::new();
        solver.assert(&condition);
        for term in crate::solver::referenced_terms(&solver)? {
            if term.decl().kind() == DeclKind::Uninterpreted
                && !term.as_int().is_some_and(|value| formals.contains(&value))
            {
                return None;
            }
        }
        Some(condition)
    }

    fn recursive_summary(
        &self,
        cache: &SummaryCache,
        id: DefId,
        ctfe: bool,
        arity: usize,
    ) -> Option<Rc<dyn Summary>> {
        let infer = self.policy.recursive_summaries?;
        cache
            .borrow_mut()
            .entry((id, ctfe))
            .or_insert_with(|| Self::infer_recursive(self.tcx, id, ctfe, infer))
            .as_ref()
            .filter(|s| s.arity() == arity)
            .cloned()
    }

    fn infer_recursive(
        tcx: TyCtxt<'tcx>,
        id: DefId,
        ctfe: bool,
        infer: Infer,
    ) -> Option<Rc<dyn Summary>> {
        let body = scalar_body(tcx, id, ctfe)?;
        // Inline an unconditional tail forwarder so its callee's proved
        // postconditions are available even when both belong to one cycle.
        if !ctfe
            && matches!(
                body.basic_blocks[START_BLOCK].rapx_terminator().kind,
                TerminatorKind::TailCall { .. }
            )
        {
            let (clauses, diagnostics) = crate::contract::attr::function_ensures(tcx, id);
            if clauses.is_empty() && diagnostics.is_empty() {
                return None;
            }
        }
        // Reuse validated MIR when replay follows an edge already visited
        // by the cycle search. Other branches are resolved lazily.
        let mut bodies = FxHashMap::default();
        bodies.insert(id, Some(body));
        let mut body_of = |callee| {
            if verify_budget_expired() {
                return None;
            }
            *bodies.entry(callee).or_insert_with(|| {
                scalar_body(tcx, callee, ctfe).filter(|b| b.return_ty() == body.return_ty())
            })
        };
        if !has_static_cycle(id, &mut body_of) {
            return None;
        }
        let (inputs, paths) = replay::collect(tcx, id, body, body_of)?;
        infer(tcx, id, ctfe, &inputs, paths)
    }

    /// Only inspect the guard when this path actually applied a summary.
    pub(crate) fn uses_recursive_result(&self, guard: impl FnOnce() -> Option<Bool>) -> bool {
        let results = &self.path_state.constraints.term_caches.recursive_results;
        !results.is_empty()
            && guard().is_some_and(|guard| {
                crate::solver::ground_terms(&[guard]).is_some_and(|terms| {
                    results
                        .iter()
                        .any(|result| terms.contains(&z3::ast::Dynamic::from_ast(result)))
                })
            })
    }

    pub(crate) fn recursive_summaries(&self) -> Vec<Rc<dyn Summary>> {
        let Some(cache) = &self.path_state.constraints.recursive else {
            return Vec::new();
        };
        cache.borrow().values().flatten().cloned().collect()
    }

    fn apply_summary(&mut self, summary: &dyn Summary, args: &[Int], result: &Int) {
        self.path_state
            .constraints
            .term_caches
            .recursive_results
            .insert(result.clone());
        for constraint in summary.constraints(args, result) {
            self.push_path_constraint(constraint);
        }
    }

    pub(super) fn summarize_recursive_call(
        &mut self,
        id: DefId,
        func: &Operand<'tcx>,
        values: &[VmValue<'tcx>],
        dest: Local,
    ) -> bool {
        let Some(cache) = &self.path_state.constraints.recursive else {
            return false;
        };
        let ty = self.frame_body().local_decls[dest].ty;
        if !id.is_local()
            || !matches!(ty.kind(), TyKind::Uint(_))
            || !values.iter().all(|v| v.ty == ty)
            || func.const_fn_def().map(|(target, _)| target) != Some(id)
        {
            return false;
        }
        let Some(summary) = self.recursive_summary(cache, id, false, values.len()) else {
            return false;
        };
        let args: Vec<_> = values.iter().map(|v| v.z3_term.clone()).collect();
        let result = self.fresh_integer_input("recursive_return", ty);
        self.apply_summary(summary.as_ref(), &args, &result);
        self.set_local(dest, VmValue::new(result, ty));
        true
    }
}
