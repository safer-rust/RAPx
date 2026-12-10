//! Select functions worth replaying for each VM-backed check.

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use rustc_hir::{
    def::DefKind,
    def_id::DefId,
    intravisit::{self, Visitor},
    Block, BlockCheckMode, Safety,
};
use rustc_middle::{
    mir::{Body, Local, Operand, TerminatorKind},
    ty::{Ty, TyCtxt, TyKind},
};
use rustc_span::Span;
use std::collections::HashSet;

use crate::compat::MirTerminatorExt as _;
use crate::target_filter::TargetFilter;

pub(crate) struct CheckTargetCollector<'tcx, 'filter> {
    tcx: TyCtxt<'tcx>,
    filter: TargetFilter<'filter>,
}

impl<'tcx, 'filter> CheckTargetCollector<'tcx, 'filter> {
    pub(crate) fn new(tcx: TyCtxt<'tcx>, filter: TargetFilter<'filter>) -> Self {
        Self { tcx, filter }
    }

    /// Select source functions with unsafe operations or a raw-pointer return.
    pub(crate) fn safedrop_targets(&self) -> Vec<DefId> {
        let mut candidates = Vec::new();
        for local in self.tcx.mir_keys(()) {
            let def_id = local.to_def_id();
            // External macro implementations are checked in their own crates.
            if !self.filter.matches(self.tcx, def_id)
                || !matches!(self.tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn)
                || from_external_macro(self.tcx.def_span(def_id))
            {
                continue;
            }
            let has_unsafe_operation = has_explicit_unsafe(self.tcx, def_id);
            let body = self.tcx.optimized_mir(def_id);
            let has_raw_ptr = body
                .local_decls
                .iter()
                .any(|decl| matches!(decl.ty.kind(), TyKind::RawPtr(..)));
            let return_ty = body.local_decls[Local::from_usize(0)].ty;
            if !has_unsafe_operation
                && !(has_raw_ptr && returns_raw_pointer(self.tcx, return_ty, &mut HashSet::new()))
            {
                continue;
            }
            candidates.push(def_id);
        }
        rap_info!("[rapx::check] SafeDrop targets: {}", candidates.len());
        candidates
    }

    /// Keep functions with a moved ADT owner and raw/reference return at one call.
    pub(crate) fn rcanary_targets(&self) -> Vec<DefId> {
        self.tcx
            .mir_keys(())
            .iter()
            .map(|local| local.to_def_id())
            .filter(|&def_id| {
                if !self.filter.matches(self.tcx, def_id)
                    || !matches!(
                        self.tcx.def_kind(def_id),
                        DefKind::Fn | DefKind::AssocFn | DefKind::Closure
                    )
                    || !self.tcx.is_mir_available(def_id)
                {
                    return false;
                }
                let body = self.tcx.optimized_mir(def_id);
                body.basic_blocks.iter().any(|block| {
                    is_ownership_release_call(self.tcx, body, &block.rapx_terminator().kind)
                })
            })
            .collect()
    }
}

/// Detect `unsafe` in this function's source, including local macros.
fn has_explicit_unsafe(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    if tcx.fn_sig(def_id).skip_binder().safety() == Safety::Unsafe {
        return true;
    }
    let Some(body) = tcx.hir_maybe_body_owned_by(def_id.expect_local()) else {
        return false;
    };
    struct UnsafeBlockVisitor(bool);
    impl<'tcx> Visitor<'tcx> for UnsafeBlockVisitor {
        fn visit_block(&mut self, block: &'tcx Block<'tcx>) {
            self.0 |= matches!(block.rules, BlockCheckMode::UnsafeBlock(..))
                && (!block.span.from_expansion()
                    || block
                        .span
                        .ctxt()
                        .outer_expn_data()
                        .macro_def_id
                        .is_some_and(|id| id.is_local()));
            if !self.0 {
                intravisit::walk_block(self, block);
            }
        }
    }
    let mut visitor = UnsafeBlockVisitor(false);
    visitor.visit_body(body);
    visitor.0
}

fn from_external_macro(span: Span) -> bool {
    span.from_expansion()
        && span
            .ctxt()
            .outer_expn_data()
            .macro_def_id
            .is_some_and(|id| !id.is_local())
}

/// A safe function can return a dangling raw pointer, including inside an ADT.
fn returns_raw_pointer<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
    seen: &mut HashSet<Ty<'tcx>>,
) -> bool {
    match ty.kind_ref() {
        TyKind::RawPtr(..) => true,
        TyKind::Ref(_, inner, _) | TyKind::Array(inner, _) | TyKind::Slice(inner) => {
            returns_raw_pointer(tcx, *inner, seen)
        }
        TyKind::Pat(inner, _) => returns_raw_pointer(tcx, *inner, seen),
        TyKind::Tuple(fields) => fields
            .iter()
            .any(|field| returns_raw_pointer(tcx, field, seen)),
        TyKind::Adt(adt, args) => {
            if !seen.insert(ty) {
                return false;
            }
            adt.variants().iter().any(|variant| {
                variant.fields.iter().any(|field| {
                    returns_raw_pointer(
                        tcx,
                        crate::util::mir_utils::field_ty(tcx, field, *args),
                        seen,
                    )
                })
            })
        }
        TyKind::Param(_) | TyKind::Alias(..) => true,
        _ => false,
    }
}

/// Recognize an owner-to-raw/reference call site for rCanary's leak check.
pub(crate) fn is_ownership_release_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    term: &TerminatorKind<'tcx>,
) -> bool {
    let TerminatorKind::Call {
        args, destination, ..
    } = term
    else {
        return false;
    };
    let output = destination.ty(body, tcx).ty;
    if !matches!(output.kind(), TyKind::RawPtr(..) | TyKind::Ref(..))
        && !matches!(output.kind(), TyKind::Tuple(fields) if fields.iter().any(|field| matches!(field.kind(), TyKind::RawPtr(..) | TyKind::Ref(..))))
    {
        return false;
    }
    args.len() == 1
        && matches!(&args[0].node, Operand::Move(place) if matches!(place.ty(body, tcx).ty.kind(), TyKind::Adt(..)))
}
