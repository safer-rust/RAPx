//! Resolve MIR places to parameters and struct fields.

use crate::analysis::dataflow::alias_tree::AliasTree;
use crate::compat::GenericArgsRef;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::util::def_use::{PlaceBaseKey, PlaceKey};
use crate::util::mir_utils;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{Local, Place};
use rustc_middle::ty::{Ty, TyCtxt, TyKind};

/// Identity of a struct field that a place resolves to.
#[derive(Clone, Debug)]
pub struct FieldOrigin {
    pub struct_def_id: DefId,
    pub field_index: usize,
    pub field_name: String,
}

/// Unwrap Ref / RawPtr / Adt layers to get the innermost ADT definition.
pub fn adt_from_ty<'tcx>(ty: Ty<'tcx>) -> Option<(DefId, GenericArgsRef<'tcx>)> {
    match ty.kind_ref() {
        TyKind::Ref(_, inner, _) | TyKind::RawPtr(inner, _) => adt_from_ty(*inner),
        TyKind::Adt(adt, args) => Some((adt.did(), *args)),
        _ => None,
    }
}

/// If `local` (typically `1` = self) with `fields` in `def_id`'s body
/// corresponds to a struct field, return its identity.
/// Trace a multi-level field path (`self.node.ptr`, `self.mid.leaf.ptr`) down
/// to the innermost raw-pointer field, so the encapsulation check targets
/// `Inner::ptr` / `Leaf::ptr` rather than the intermediate `Outer::node` /
/// `Outer::mid` field. Intermediate reference and ADT layers are dereferenced
/// through; if the path ends without reaching a raw pointer, `None` is returned.
fn resolve_field_origin_inner<'tcx>(
    tcx: TyCtxt<'tcx>,
    root_ty: Ty<'tcx>,
    fields: &[usize],
) -> Option<FieldOrigin> {
    let (mut struct_def_id, mut args) = adt_from_ty(root_ty)?;
    for &idx in fields {
        let adt = tcx.adt_def(struct_def_id);
        let field = adt.all_fields().nth(idx)?;
        let field_ty = mir_utils::field_ty(tcx, field, args);
        if matches!(field_ty.kind(), TyKind::RawPtr(..)) {
            return Some(FieldOrigin {
                struct_def_id,
                field_index: idx,
                field_name: field.name.to_string(),
            });
        }
        let (did, a) = adt_from_ty(field_ty)?;
        struct_def_id = did;
        args = a;
    }
    None
}

pub fn resolve_self_field_origin<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    local: usize,
    fields: &[usize],
) -> Option<FieldOrigin> {
    if local != 1 || fields.is_empty() {
        return None;
    }
    let body = tcx.optimized_mir(def_id);
    let self_ty = body.local_decls[Local::from_usize(1)].ty;
    resolve_field_origin_inner(tcx, self_ty, fields)
}

/// Like `resolve_self_field_origin` but uses the type of `local` instead
/// of always `_1`.  For origins from call-site verification.
pub fn resolve_any_field_origin<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    local: usize,
    fields: &[usize],
) -> Option<FieldOrigin> {
    if fields.is_empty() {
        return None;
    }
    let body = tcx.optimized_mir(def_id);
    let self_ty = body.local_decls[Local::from_usize(local)].ty;
    resolve_field_origin_inner(tcx, self_ty, fields)
}

pub(crate) fn self_field_origin(
    tcx: TyCtxt<'_>,
    caller: DefId,
    place: &PlaceKey,
) -> Option<FieldOrigin> {
    let PlaceBaseKey::Local(local) = place.base else {
        return None;
    };
    resolve_self_field_origin(tcx, caller, local, &place.fields)
}

pub(crate) fn any_struct_field_origin(
    tcx: TyCtxt<'_>,
    caller: DefId,
    place: &PlaceKey,
) -> Option<FieldOrigin> {
    let PlaceBaseKey::Local(local) = place.base else {
        return None;
    };
    if place.fields.is_empty() {
        return None;
    }
    resolve_any_field_origin(tcx, caller, local, &place.fields)
}

/// Resolve a MIR place through the alias tree, including tracked aggregate fields.
pub(crate) fn resolve_mir_place_tree(tree: &AliasTree, place: &Place<'_>) -> PlaceKey {
    if let Some((root, fields)) = tree.resolve_aggregate_field(place.as_ref()) {
        return PlaceKey::from_origin(root, fields);
    }
    let fields = PlaceKey::from_mir_place(place).fields;
    let (root, root_fields) = resolve_via_tree(tree, place.local, &fields);
    PlaceKey::from_origin(root, root_fields)
}

/// Resolve `(local, fields)` through the alias tree: a place that already names
/// a field path resolves to itself; a whole-local place resolves to its ultimate
/// `(root, fields)` origin.
pub(crate) fn resolve_via_tree(
    tree: &AliasTree,
    local: Local,
    fields: &[usize],
) -> (usize, Vec<usize>) {
    if !fields.is_empty() {
        return (local.as_usize(), fields.to_vec());
    }
    tree.resolve_local_to_root(local)
}

/// Close a set of origins under overlapping pointer projections.
pub(crate) fn expand_origin_aliases(tree: &AliasTree, origins: &mut Vec<PlaceKey>) {
    let mut changed = true;
    while changed {
        changed = false;
        for node in &tree.nodes {
            let local_key = PlaceKey {
                base: PlaceBaseKey::Local(node.local.as_usize()),
                fields: Vec::new(),
            };
            let (root, fields) = tree.resolve_local_to_root(node.local);
            let alias = PlaceKey::from_origin(root, fields);
            let related = origins.iter().any(|origin| {
                local_key.overlaps(origin)
                    || origin.overlaps(&local_key)
                    || alias.overlaps(origin)
                    || origin.overlaps(&alias)
            });
            if !related {
                continue;
            }
            if !origins.contains(&local_key) {
                origins.push(local_key);
                changed = true;
            }
            if !origins.contains(&alias) {
                origins.push(alias);
                changed = true;
            }
        }
    }
}
