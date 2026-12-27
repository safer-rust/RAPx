#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::{compat::GenericArgsRef, util::mir_utils};
use rustc_hir::def_id::DefId;
use rustc_middle::ty::{self, AssocKind, Mutability, Ty, TyCtxt, TyKind};
use rustc_span::Symbol;

#[derive(Debug, Copy, Clone, Eq, PartialEq, Hash)]
pub enum FnKind {
    Fn,
    Method,
    Constructor,
}

/// Returns true when `ty` denotes `Self`: either the generic `Self` param
/// (`ty.is_param(0)`) or a type equal to the impl's self type.
fn is_self_ty<'tcx>(tcx: TyCtxt<'tcx>, assoc_item: &ty::AssocItem, ty: ty::Ty<'tcx>) -> bool {
    if ty.is_param(0) {
        return true;
    }
    assoc_item
        .impl_container(tcx)
        .is_some_and(|impl_id| ty == tcx.type_of(impl_id).skip_binder())
}

pub fn get_type(tcx: TyCtxt<'_>, def_id: DefId) -> FnKind {
    let Some(assoc_item) = tcx.opt_associated_item(def_id) else {
        return FnKind::Fn;
    };
    let AssocKind::Fn { has_self, .. } = assoc_item.kind else {
        return FnKind::Fn;
    };
    if has_self {
        return FnKind::Method;
    }
    let output = tcx.fn_sig(def_id).skip_binder().output().skip_binder();
    if is_self_ty(tcx, &assoc_item, output) {
        return FnKind::Constructor;
    }
    if matches!(output.kind_ref(), TyKind::Ref(_, inner, _) if is_self_ty(tcx, &assoc_item, *inner))
        || wrapped_self_variant(tcx, def_id).is_some()
    {
        FnKind::Constructor
    } else {
        FnKind::Fn
    }
}

/// Find the unique single-field return variant that contains `Self`.
pub fn wrapped_self_variant(tcx: TyCtxt<'_>, def_id: DefId) -> Option<(usize, Symbol)> {
    let Some(assoc_item) = tcx.opt_associated_item(def_id) else {
        return None;
    };
    if !matches!(
        assoc_item.kind,
        AssocKind::Fn {
            has_self: false,
            ..
        }
    ) {
        return None;
    }
    let fn_sig = tcx.fn_sig(def_id).skip_binder();
    let output = fn_sig.output().skip_binder();
    let TyKind::Adt(adt, args) = output.kind() else {
        return None;
    };
    if !adt.is_enum() {
        return None;
    }
    let mut matches = adt
        .variants()
        .iter_enumerated()
        .filter_map(|(index, variant)| {
            if variant.fields.len() != 1 {
                return None;
            }
            let field_ty = mir_utils::field_ty(tcx, variant.fields.iter().next()?, args);
            is_self_ty(tcx, &assoc_item, field_ty).then_some((index.as_usize(), variant.name))
        });
    let matched = matches.next();
    matched.filter(|_| matches.next().is_none())
}

/// The type that `def_id`'s impl block is for, if any.
pub(crate) fn impl_self_ty(tcx: TyCtxt<'_>, def_id: DefId) -> Option<Ty<'_>> {
    let assoc_item = tcx.opt_associated_item(def_id)?;
    let impl_id = assoc_item.impl_container(tcx)?;
    Some(tcx.type_of(impl_id).skip_binder())
}

/// The `AdtDef` that `def_id`'s impl block is implemented for, if any.
fn self_adt_def(tcx: TyCtxt<'_>, def_id: DefId) -> Option<ty::AdtDef<'_>> {
    impl_self_ty(tcx, def_id)?.ty_adt_def()
}

/// The arguments that `def_id`'s impl block gives to its ADT, such as `['x]`
/// for `impl<'x> Iter<'x>`.
pub(crate) fn self_adt_args(tcx: TyCtxt<'_>, def_id: DefId) -> Option<GenericArgsRef<'_>> {
    match impl_self_ty(tcx, def_id)?.kind_ref() {
        TyKind::Adt(_, args) => Some(*args),
        _ => None,
    }
}

pub fn get_adt_def_id_by_adt_method(tcx: TyCtxt<'_>, def_id: DefId) -> Option<DefId> {
    self_adt_def(tcx, def_id).map(|adt_def| adt_def.did())
}

/// Returns true when `def_id` is a method taking `&mut self` (a mutator).
///
/// Detection is based on the method signature rather than MIR, so it also
/// works for foreign (e.g. std) functions whose MIR is unavailable.
pub(crate) fn is_mut_self_method(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    let Some(assoc) = tcx.opt_associated_item(def_id) else {
        return false;
    };
    if !matches!(assoc.kind, AssocKind::Fn { has_self: true, .. }) {
        return false;
    }
    let fn_sig = tcx.fn_sig(def_id).instantiate_identity().skip_binder();
    let Some(first) = fn_sig.inputs_and_output.first().copied() else {
        return false;
    };
    matches!(first.kind(), TyKind::Ref(_, _, Mutability::Mut))
}

pub fn is_externally_reachable(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    let Some(local) = def_id.as_local() else {
        return true;
    };
    tcx.effective_visibilities(()).is_reachable(local)
}
