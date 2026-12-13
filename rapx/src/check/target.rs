//! Select functions worth replaying for each VM-backed check.

use rustc_hir::{
    Block, BlockCheckMode, Safety,
    def::DefKind,
    def_id::DefId,
    intravisit::{self, Visitor},
};
use rustc_middle::{
    mir::{
        Body, Local, Location, Operand, Place, TerminatorKind,
        visit::{NonUseContext, PlaceContext, Visitor as MirVisitor},
    },
    ty::{IntTy, Ty, TyCtxt, TyKind, UintTy},
};
use rustc_span::Span;

use crate::compat::{FxHashSet, MirTerminatorExt as _};
use crate::target_filter::TargetFilter;
use crate::util::mir_scan::collect_global_local_pairs;

pub(crate) struct CheckTargetCollector<'tcx, 'filter> {
    tcx: TyCtxt<'tcx>,
    filter: TargetFilter<'filter>,
}

impl<'tcx, 'filter> CheckTargetCollector<'tcx, 'filter> {
    pub(crate) fn new(tcx: TyCtxt<'tcx>, filter: TargetFilter<'filter>) -> Self {
        Self { tcx, filter }
    }

    /// Select source functions with explicit unsafe operations.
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
            if !has_explicit_unsafe(self.tcx, def_id) {
                continue;
            }
            candidates.push(def_id);
        }
        rap_info!("[rapx::check] SafeDrop targets: {}", candidates.len());
        candidates
    }

    /// Keep functions with a moved ADT owner and raw/reference return at one call.
    pub(crate) fn rcanary_targets(&self) -> Vec<DefId> {
        let candidates: Vec<_> = self
            .tcx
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
                if !return_cannot_carry_pointer(body.return_ty()) {
                    return false;
                }
                body.basic_blocks.iter().any(|block| {
                    is_ownership_release_call(self.tcx, body, &block.rapx_terminator().kind)
                }) && external_places_are_unrelated(self.tcx, def_id, body)
            })
            .collect();
        rap_info!("[rapx::check] rCanary targets: {}", candidates.len());
        candidates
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
            self.0 |= matches!(
                block.rules,
                BlockCheckMode::UnsafeBlock(rustc_hir::UnsafeSource::UserProvided)
            ) && (!block.span.from_expansion()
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
    let [arg] = &args[..] else {
        return false;
    };
    let Operand::Move(place) = &arg.node else {
        return false;
    };
    let ty = place.ty(body, tcx).ty;
    let typing_env = crate::compat::typing_env_post_analysis(tcx, body.source.def_id());
    matches!(ty.kind(), TyKind::Adt(..)) && !tcx.type_is_copy_modulo_regions(typing_env, ty)
}

fn return_cannot_carry_pointer(ty: Ty<'_>) -> bool {
    match ty.kind() {
        TyKind::Tuple(fields) => fields.iter().all(return_cannot_carry_pointer),
        TyKind::Bool | TyKind::Char | TyKind::Int(..) | TyKind::Uint(..) | TyKind::Float(..) => {
            true
        }
        _ => false,
    }
}

/// Reject external places that could retain a released allocation.
fn external_places_are_unrelated<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    body: &Body<'tcx>,
) -> bool {
    if collect_global_local_pairs(tcx, def_id)
        .keys()
        .any(|&static_id| {
            !matches!(
                tcx.type_of(static_id)
                    .instantiate_identity()
                    .skip_norm_wip()
                    .kind(),
                TyKind::Bool
                    | TyKind::Char
                    | TyKind::Int(IntTy::I8 | IntTy::I16 | IntTy::I32)
                    | TyKind::Uint(UintTy::U8 | UintTy::U16 | UintTy::U32)
                    | TyKind::Float(..)
            )
        })
    {
        return false;
    }
    struct ExternalPlaces {
        pointer_args: FxHashSet<Local>,
        unrelated: bool,
    }
    impl<'tcx> MirVisitor<'tcx> for ExternalPlaces {
        fn visit_place(&mut self, place: &Place<'tcx>, context: PlaceContext, location: Location) {
            if self.pointer_args.contains(&place.local)
                && !matches!(context, PlaceContext::NonUse(NonUseContext::VarDebugInfo))
            {
                self.unrelated = false;
            }
            self.super_place(place, context, location);
        }
    }
    let mut visitor = ExternalPlaces {
        pointer_args: body
            .args_iter()
            .filter(|&local| {
                matches!(
                    body.local_decls[local].ty.kind(),
                    TyKind::RawPtr(..) | TyKind::Ref(..)
                )
            })
            .collect(),
        unrelated: true,
    };
    visitor.visit_body(body);
    visitor.unrelated
}
