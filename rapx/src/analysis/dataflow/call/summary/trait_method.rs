//! Classification of unresolved trait calls for dataflow and VM replay.
use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;

use crate::contract::{
    PropertyKind,
    registry::{EnsuresClause, trusted_trait_ensures},
};

/// An open safe trait imposes no safety obligations on its implementors.
/// Method unsafety only governs the caller's preconditions.
pub(crate) fn is_safe(tcx: TyCtxt<'_>, method: DefId) -> bool {
    tcx.trait_of_assoc(method)
        .is_some_and(|id| !tcx.trait_def(id).safety.is_unsafe())
}

/// A postcondition on a return value cannot describe arbitrary writes through
/// an argument. Keep those calls on the effect or implementation path.
pub(crate) fn can_summarize(tcx: TyCtxt<'_>, id: DefId) -> bool {
    let clauses = trusted_trait_ensures(tcx, id);
    if clauses.is_empty() {
        return false;
    }
    if slice_offset(&clauses) {
        return true;
    }
    tcx.fn_sig(id)
        .skip_binder()
        .inputs()
        .skip_binder()
        .iter()
        .all(|ty| {
            matches!(
                ty.kind(),
                rustc_middle::ty::TyKind::Ref(_, _, rustc_hir::Mutability::Not)
                    | rustc_middle::ty::TyKind::Bool
                    | rustc_middle::ty::TyKind::Char
                    | rustc_middle::ty::TyKind::Int(_)
                    | rustc_middle::ty::TyKind::Uint(_)
            )
        })
}

pub(crate) fn has_slice_offset_ensures(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    slice_offset(&trusted_trait_ensures(tcx, def_id))
}

fn slice_offset(clauses: &[EnsuresClause<'_>]) -> bool {
    clauses
        .iter()
        .filter(|clause| !clause.has_entry_premise())
        .flat_map(|clause| &clause.properties)
        .any(|property| property.kind() == Some(PropertyKind::SliceOffset))
}
