//! Known API and type identities.
//!
//! # Agent Rules
//!
//! Keep this module limited to identity submodules and shared identity helpers.
//! Do not depend on other RAPx modules.

use rustc_hir::def_id::DefId;
use rustc_middle::ty::{
    Ty, TyCtxt, TyKind,
    print::{with_no_trimmed_paths, with_no_visible_paths},
};

pub(crate) mod diagnostic_api;
pub(crate) mod intrinsic_api;
pub(crate) mod lang_api;
pub(crate) mod nomir_api;
pub(crate) mod other_api;
pub(crate) mod type_ids;

pub(crate) fn is_std_api(tcx: TyCtxt<'_>, did: DefId) -> bool {
    matches!(tcx.crate_name(did.krate).as_str(), "core" | "alloc" | "std")
}

/// Get a standard-library item's definition path without public re-exports.
fn std_definition_path(tcx: TyCtxt<'_>, did: DefId) -> Option<String> {
    is_std_api(tcx, did)
        .then(|| with_no_visible_paths!(with_no_trimmed_paths!(tcx.def_path_str(did))))
}

/// Replace a displayed std-crate import alias with the crate's metadata name.
/// Paths without a crate prefix (such as trait impl paths) are left to callers.
pub(crate) fn canonical_std_def_path(tcx: TyCtxt<'_>, did: DefId) -> Option<String> {
    if !is_std_api(tcx, did) {
        return None;
    }
    let displayed_crate = tcx.def_path_str(did.krate.as_mod_id());
    let path = tcx.def_path_str(did);
    let suffix = path.strip_prefix(&displayed_crate)?.strip_prefix("::")?;
    Some(format!("{}::{suffix}", tcx.crate_name(did.krate)))
}

/// Whether `callee` explicitly drops the value stored in `ManuallyDrop<T>`.
pub(crate) fn is_manually_drop_drop(tcx: TyCtxt<'_>, callee: Option<DefId>) -> bool {
    callee.is_some_and(|did| other_api::is_manually_drop(tcx, did))
}

/// Whether `callee` is the `ptr_offset_from` or `ptr_offset_from_unsigned` intrinsic.
pub(crate) fn is_intrinsic_ptr_offset_from(tcx: TyCtxt<'_>, callee: Option<DefId>) -> bool {
    intrinsic_api::intrinsic_name(tcx, callee).is_some_and(|name| {
        matches!(
            name.as_str(),
            "ptr_offset_from" | "ptr_offset_from_unsigned"
        )
    })
}

/// Whether `callee` is a diagnostic-item pointer write API.
pub(crate) fn is_ptr_write(tcx: TyCtxt<'_>, callee: Option<DefId>) -> bool {
    callee.is_some_and(|did| diagnostic_api::is_ptr_write(tcx, did))
}

pub(crate) fn is_ptr_write_bytes(tcx: TyCtxt<'_>, callee: DefId) -> bool {
    tcx.get_diagnostic_name(callee)
        .is_some_and(|name| name.as_str() == "ptr_write_bytes")
        || intrinsic_api::intrinsic_name(tcx, Some(callee))
            .is_some_and(|name| name.as_str() == "write_bytes")
}

/// Whether stripping references, raw pointers, slices, and arrays from `ty`
/// reaches the standard `MaybeUninit<T>` type.
pub(crate) fn strips_to_maybe_uninit(ty: Ty<'_>) -> bool {
    let mut ty = ty;
    loop {
        #[cfg(rapx_ty_kind_ref)]
        let kind = ty.kind_ref();
        #[cfg(not(rapx_ty_kind_ref))]
        let kind = ty.kind();
        match kind {
            TyKind::Slice(element) | TyKind::Array(element, _) => ty = *element,
            TyKind::RawPtr(element, _) | TyKind::Ref(_, element, _) => ty = *element,
            TyKind::Adt(adt, _) => return type_ids::is_maybe_uninit_type(adt.did()),
            _ => return false,
        }
    }
}
