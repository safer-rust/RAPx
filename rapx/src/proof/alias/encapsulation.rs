//! Check whether other methods can invalidate a view into a struct field.

use super::access::{place_is_raw_access_to_origin, terminator_writes_origin};
use crate::analysis::dataflow::alias_tree::AliasTree;
use crate::analysis::dataflow::origin::FieldOrigin;
use crate::compat::MirTerminatorExt as _;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::util::def_use::{PlaceBaseKey, PlaceKey};
use crate::util::mir_scan::get_fn_safety;
use crate::util::mir_utils;
use crate::util::mir_utils::rvalue_any_place_matching;
use rustc_hir::Safety;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{Local, Place, ProjectionElem, Rvalue, StatementKind};
use rustc_middle::ty;
use rustc_middle::ty::{AssocKind, TyCtxt, TyKind};
use std::collections::HashSet;

/// The mutability (`Not` / `Mut`) of the borrow carried by `self_local`'s type
/// (a `&T` / `&mut T`), or `None` if it is not a reference. `self_local` is
/// `_1` for a method receiver, and any parameter for a free function.
fn self_borrow_mutability(
    tcx: TyCtxt<'_>,
    def_id: DefId,
    self_local: Local,
) -> Option<ty::Mutability> {
    let body = tcx.optimized_mir(def_id);
    match body.local_decls[self_local].ty.kind_ref() {
        TyKind::Ref(_, _, m) => Some(*m),
        _ => None,
    }
}

pub(super) fn escaped_self_field_violation(
    tcx: TyCtxt<'_>,
    current: DefId,
    origin: &FieldOrigin,
) -> Option<String> {
    if public_raw_field(tcx, origin) {
        return Some(format!(
            "returned view escapes while raw field `{}` is public",
            origin.field_name
        ));
    }
    let current_self = self_borrow_mutability(tcx, current, Local::from_usize(1));
    for impl_def_id in impls_for_struct(tcx, origin.struct_def_id) {
        for item in tcx.associated_item_def_ids(impl_def_id) {
            if *item == current {
                continue;
            }
            if !matches!(tcx.def_kind(*item), DefKind::Fn | DefKind::AssocFn) {
                continue;
            }
            if get_fn_safety(tcx, *item) == Safety::Unsafe {
                continue;
            }
            let Some(assoc) = tcx.opt_associated_item(*item) else {
                continue;
            };
            if !matches!(assoc.kind, AssocKind::Fn { has_self: true, .. }) {
                continue;
            }
            if !tcx.is_mir_available(*item) {
                continue;
            }
            if let Some(reason) =
                check_fn_against_field(tcx, *item, origin, current_self, Local::from_usize(1))
            {
                return Some(reason);
            }
        }
    }
    // A raw field is also reachable from free functions in the same module
    // (Rust privacy is module-scoped), so a free fn that writes or exposes the
    // field breaks encapsulation exactly like a method would.
    for (fn_def_id, param_locals) in free_fns_for_struct(tcx, origin.struct_def_id) {
        if fn_def_id == current {
            continue;
        }
        if get_fn_safety(tcx, fn_def_id) == Safety::Unsafe {
            continue;
        }
        if !tcx.is_mir_available(fn_def_id) {
            continue;
        }
        for param_local in param_locals {
            if let Some(reason) =
                check_fn_against_field(tcx, fn_def_id, origin, current_self, param_local)
            {
                return Some(reason);
            }
        }
    }
    None
}

/// Check whether `item` (a struct method or a same-module free function) writes
/// or exposes the raw field `origin` through the borrow carried by `self_local`.
/// A shared current borrow (`&self`) is not invalidated by a mutable item borrow
/// (`&mut self`), and a mutable/mutable pair is likewise fine; any other
/// combination is a violation. Returns the violation description, or `None`.
fn check_fn_against_field(
    tcx: TyCtxt<'_>,
    item: DefId,
    origin: &FieldOrigin,
    current_self: Option<ty::Mutability>,
    self_local: Local,
) -> Option<String> {
    let item_self = self_borrow_mutability(tcx, item, self_local);
    if method_writes_self_field(tcx, item, self_local, origin.field_index) {
        if current_self.is_none() || item_self.is_none() {
            return None;
        }
        if let (Some(ty::Mutability::Not), Some(ty::Mutability::Mut)) = (current_self, item_self) {
            return None;
        }
        return Some(format!(
            "safe fn `{}` writes through raw field `{}`",
            tcx.def_path_str(item),
            origin.field_name
        ));
    }
    if method_exposes_self_field(tcx, item, self_local, origin.field_index) {
        if current_self.is_none() || item_self.is_none() {
            return None;
        }
        if let (Some(ty::Mutability::Not), Some(ty::Mutability::Mut)) = (current_self, item_self) {
            return None;
        }
        if let (Some(ty::Mutability::Mut), Some(ty::Mutability::Mut)) = (current_self, item_self) {
            return None;
        }
        return Some(format!(
            "safe fn `{}` exposes raw field `{}`",
            tcx.def_path_str(item),
            origin.field_name
        ));
    }
    None
}

fn public_raw_field(tcx: TyCtxt<'_>, origin: &FieldOrigin) -> bool {
    let adt = tcx.adt_def(origin.struct_def_id);
    let Some(field) = adt.all_fields().nth(origin.field_index) else {
        return false;
    };
    field.vis.is_public()
}

fn impls_for_struct(tcx: TyCtxt<'_>, struct_def_id: DefId) -> Vec<DefId> {
    let mut impls = tcx.inherent_impls(struct_def_id).to_vec();

    for item_id in tcx.hir_crate_items(()).free_items() {
        let item = tcx.hir_item(item_id);
        let rustc_hir::ItemKind::Impl(impl_details) = &item.kind else {
            continue;
        };
        let rustc_hir::TyKind::Path(rustc_hir::QPath::Resolved(_, path)) =
            &impl_details.self_ty.kind
        else {
            continue;
        };
        let rustc_hir::def::Res::Def(_, def_id) = path.res else {
            continue;
        };
        if def_id != struct_def_id {
            continue;
        }
        let impl_def_id = item_id.owner_id.to_def_id();
        if !impls.contains(&impl_def_id) {
            impls.push(impl_def_id);
        }
    }

    impls
}

/// Collect the free functions in the struct's own module that take a
/// `&Struct` / `&mut Struct` parameter. Rust privacy is module-scoped, so only
/// those can reach a private raw field. Each entry pairs the function with the
/// parameter locals that carry the struct reference.
fn free_fns_for_struct(tcx: TyCtxt<'_>, struct_def_id: DefId) -> Vec<(DefId, Vec<Local>)> {
    let Some(struct_local) = struct_def_id.as_local() else {
        return Vec::new();
    };
    let struct_module = tcx.parent_module_from_def_id(struct_local);
    let mut fns = Vec::new();
    for item_id in tcx.hir_crate_items(()).free_items() {
        let item = tcx.hir_item(item_id);
        let rustc_hir::ItemKind::Fn { .. } = &item.kind else {
            continue;
        };
        let fn_def_id = item_id.owner_id.to_def_id();
        let Some(fn_local) = fn_def_id.as_local() else {
            continue;
        };
        if tcx.parent_module_from_def_id(fn_local) != struct_module {
            continue;
        }
        let param_locals = struct_ref_param_locals(tcx, fn_def_id, struct_def_id);
        if !param_locals.is_empty() {
            fns.push((fn_def_id, param_locals));
        }
    }
    fns
}

/// Return the parameter locals of `def_id` whose type is a `&Struct` /
/// `&mut Struct` reference to `struct_def_id`.
fn struct_ref_param_locals(tcx: TyCtxt<'_>, def_id: DefId, struct_def_id: DefId) -> Vec<Local> {
    let body = tcx.optimized_mir(def_id);
    (1..=body.arg_count)
        .filter_map(|i| {
            let local = Local::from_usize(i);
            match body.local_decls[local].ty.kind() {
                TyKind::Ref(_, pointee, _) => match pointee.kind() {
                    TyKind::Adt(adt_def, _) => (adt_def.did() == struct_def_id).then_some(local),
                    _ => None,
                },
                _ => None,
            }
        })
        .collect()
}

/// Whether `method` writes through the raw field `field_index` of the struct
/// borrowed via `self_local` (`_1` for a method, any parameter for a free fn).
fn method_writes_self_field(
    tcx: TyCtxt<'_>,
    method: DefId,
    self_local: Local,
    field_index: usize,
) -> bool {
    let body = tcx.optimized_mir(method);
    let tree = AliasTree::build(tcx, method);
    let origin = self_field_key(self_local, field_index);

    for block in body.basic_blocks.iter() {
        for statement in &block.statements {
            let StatementKind::Assign(assign) = &statement.kind else {
                continue;
            };
            let (target, _) = assign.as_ref();
            if place_is_raw_access_to_origin(target, &origin, &tree, &body.local_decls)
                || place_raw_accesses_self_field(tcx, method, target, self_local, field_index)
            {
                return true;
            }
        }

        let terminator = &block.rapx_terminator();
        if terminator_writes_origin(
            tcx,
            method,
            &terminator.kind,
            std::slice::from_ref(&origin),
            &tree,
            &HashSet::new(),
        ) {
            return true;
        }
    }

    false
}

/// Whether `place` is a raw-pointer deref whose operand traces back to the
/// field `field_index` of the struct borrowed via `self_local`.
fn place_raw_accesses_self_field(
    tcx: TyCtxt<'_>,
    method: DefId,
    place: &Place<'_>,
    self_local: Local,
    field_index: usize,
) -> bool {
    let body = tcx.optimized_mir(method);
    let has_raw_deref = place.projection.iter().any(|projection| {
        if let ProjectionElem::Deref = projection {
            matches!(
                body.local_decls[place.local].ty.kind(),
                TyKind::RawPtr(_, _)
            )
        } else {
            false
        }
    });
    if !has_raw_deref {
        return false;
    }
    local_traces_to_self_field(
        tcx,
        method,
        place.local,
        self_local,
        field_index,
        &mut HashSet::new(),
    )
}

/// Backward-traces `local` through MIR assignments to check whether its value
/// is derived from `(*self_local).field_index`.
fn local_traces_to_self_field(
    tcx: TyCtxt<'_>,
    method: DefId,
    local: Local,
    self_local: Local,
    field_index: usize,
    seen: &mut HashSet<Local>,
) -> bool {
    if !seen.insert(local) {
        return false;
    }
    let body = tcx.optimized_mir(method);
    for block in body.basic_blocks.iter() {
        for statement in &block.statements {
            let StatementKind::Assign(assign) = &statement.kind else {
                continue;
            };
            let (target, rvalue) = assign.as_ref();
            if target.local != local {
                continue;
            }
            let Some(source) = mir_utils::rvalue_source_place(rvalue) else {
                continue;
            };
            let source_key = PlaceKey::from_mir_place(source);
            if source_key.base == PlaceBaseKey::Local(self_local.as_usize())
                && source_key.fields.first() == Some(&field_index)
            {
                return true;
            }
            if source_key.fields.is_empty()
                && local_traces_to_self_field(
                    tcx,
                    method,
                    source.local,
                    self_local,
                    field_index,
                    seen,
                )
            {
                return true;
            }
        }
    }
    seen.remove(&local);
    false
}

/// Whether `method` returns a raw-pointer-bearing value derived from the field
/// `field_index` of the struct borrowed via `self_local`, i.e. it leaks the raw
/// field to the caller.
fn method_exposes_self_field(
    tcx: TyCtxt<'_>,
    method: DefId,
    self_local: Local,
    field_index: usize,
) -> bool {
    let body = tcx.optimized_mir(method);

    let self_ty = body.local_decls[self_local].ty;
    if !matches!(self_ty.kind(), TyKind::Ref(_, _, _)) {
        return false;
    }

    let ret_ty = body.local_decls[Local::from_usize(0)].ty;
    if !mir_utils::type_contains_raw_ptr(tcx, ret_ty) {
        return false;
    }

    let tree = AliasTree::build(tcx, method);
    let origin = self_field_key(self_local, field_index);

    for block in body.basic_blocks.iter() {
        for statement in &block.statements {
            let StatementKind::Assign(assign) = &statement.kind else {
                continue;
            };
            let (target, rvalue) = assign.as_ref();
            if target.local.as_usize() == 0 && rvalue_mentions_origin(rvalue, &origin, &tree) {
                return true;
            }
        }
    }

    false
}

fn rvalue_mentions_origin(rvalue: &Rvalue<'_>, origin: &PlaceKey, tree: &AliasTree) -> bool {
    rvalue_any_place_matching(rvalue, &mut |place| {
        let key = PlaceKey::from_mir_place(place);
        let resolved = if key.fields.is_empty() {
            let (root, fields) = tree.resolve_local_to_root(place.local);
            PlaceKey::from_origin(root, fields)
        } else {
            key
        };
        resolved.overlaps(origin)
    })
}

/// The `PlaceKey` for `(*self_local).field_index`.
fn self_field_key(self_local: Local, field_index: usize) -> PlaceKey {
    PlaceKey {
        base: PlaceBaseKey::Local(self_local.as_usize()),
        fields: vec![field_index],
    }
}
