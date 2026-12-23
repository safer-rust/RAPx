//! Select and replay recursive MIR, then apply verified summaries at call sites.

mod constants;
mod replay;

use rustc_hir::def_id::DefId;
use rustc_middle::mir::{Body, Local, Operand, Statement, StatementKind};
use rustc_middle::ty::{TyCtxt, TyKind};
use std::{cell::RefCell, rc::Rc};
use z3::ast::Int;

use super::{VmExecutor, value::VmValue};
use crate::{
    analysis::{
        callgraph::has_static_cycle,
        recursive::{self, ReturnPath, Summary},
    },
    compat::FxHashMap,
    limit::verify_budget_expired,
};

/// Cache both proved summaries and misses across paths in one Z3 session.
/// Inference starts with fresh inputs and never assumes caller constraints.
type Entries = FxHashMap<(DefId, bool), Option<Rc<Summary>>>;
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
    let ty = body.return_ty();
    if body.arg_count == 0 || !matches!(ty.kind(), TyKind::Uint(_)) {
        return None;
    }
    // Parameters must match the return type. Only temporaries may also
    // hold comparisons or the result pair of checked arithmetic.
    let mut locals = body.local_decls.iter().skip(1);
    if !locals.by_ref().take(body.arg_count).all(|d| d.ty == ty) {
        return None;
    }
    locals
        .all(|d| {
            d.ty == ty
                || d.ty == tcx.types.bool
                || matches!(d.ty.kind(), TyKind::Tuple(fields)
                if fields.len() == 2 && fields[0] == ty && fields[1] == tcx.types.bool)
        })
        .then_some(body)
}

impl<'tcx> VmExecutor<'tcx> {
    fn recursive_summary(
        &self,
        cache: &SummaryCache,
        id: DefId,
        ctfe: bool,
        arity: usize,
    ) -> Option<Rc<Summary>> {
        cache
            .borrow_mut()
            .entry((id, ctfe))
            .or_insert_with(|| Self::infer_recursive(self.tcx, id, ctfe).map(Rc::new))
            .as_ref()
            .filter(|s| s.arity() == arity)
            .cloned()
    }

    fn infer_recursive(tcx: TyCtxt<'tcx>, id: DefId, ctfe: bool) -> Option<Summary> {
        let body = scalar_body(tcx, id, ctfe)?;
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
        recursive::infer(tcx, id, ctfe, &inputs, paths)
    }

    fn apply_summary(&mut self, summary: &Summary, args: &[Int], result: &Int) {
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
        self.apply_summary(&summary, &args, &result);
        self.set_local(dest, VmValue::new(result, ty));
        true
    }
}
