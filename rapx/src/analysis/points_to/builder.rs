#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::util::mir_utils;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::{self, Ty, TyCtxt};

use super::PtsGraph;
use super::slot::{Slot, ValueKind};

use crate::limit::{MAX_DEREF_DEPTH, MAX_FIELD_DEPTH};

/// Build a PtsGraph from a MIR body, pre-registering all locals and their
/// type-determined field slots up to depth limits.
pub fn from_body<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> PtsGraph {
    let body = tcx.optimized_mir(def_id);
    let mut graph = PtsGraph::new();

    for (local, local_decl) in body.local_decls.iter_enumerated() {
        let ty = local_decl.ty;
        let tracked = mir_utils::needs_alias_tracking(tcx, ty);

        let slot = Slot::new(local.as_usize());
        let Some(slot_idx) = graph.ensure_slot(slot.clone(), tracked) else {
            break;
        };
        graph.set_slot_kind(slot_idx, ValueKind::of(ty));

        register_field_slots(tcx, ty, &slot, &mut graph, 0, 0);
    }

    graph
}

// ── Field slot registration ────────────────────────────────────────

fn register_field_slots<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
    base_slot: &Slot,
    graph: &mut PtsGraph,
    field_depth: usize,
    deref_depth: usize,
) {
    if field_depth >= MAX_FIELD_DEPTH || deref_depth >= MAX_DEREF_DEPTH {
        return;
    }

    match ty.kind_ref() {
        ty::Ref(_, inner_ty, _) | ty::RawPtr(inner_ty, _) => {
            register_field_slots(
                tcx,
                *inner_ty,
                base_slot,
                graph,
                field_depth,
                deref_depth + 1,
            );
        }
        ty::Adt(adt_def, substs) => {
            for (field_idx, field) in adt_def.all_fields().enumerate() {
                let field_slot = base_slot.project(field_idx);
                let field_ty = mir_utils::field_ty(tcx, field, substs);
                let tracked = deref_depth > 0 || mir_utils::needs_alias_tracking(tcx, field_ty);
                let Some(field_idx_global) = graph.ensure_slot(field_slot.clone(), tracked) else {
                    break;
                };
                graph.set_slot_kind(field_idx_global, ValueKind::of(field_ty));
                register_field_slots(
                    tcx,
                    field_ty,
                    &field_slot,
                    graph,
                    field_depth + 1,
                    deref_depth,
                );
            }
        }
        ty::Tuple(fields) => {
            for (field_idx, field_ty) in fields.iter().enumerate() {
                let field_slot = base_slot.project(field_idx);
                let tracked = deref_depth > 0 || mir_utils::needs_alias_tracking(tcx, field_ty);
                let Some(field_idx_global) = graph.ensure_slot(field_slot.clone(), tracked) else {
                    break;
                };
                graph.set_slot_kind(field_idx_global, ValueKind::of(field_ty));
                register_field_slots(
                    tcx,
                    field_ty,
                    &field_slot,
                    graph,
                    field_depth + 1,
                    deref_depth,
                );
            }
        }
        _ => {}
    }
}
