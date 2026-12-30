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

/// Recognize pointer writes through both public APIs and compiler intrinsics.
pub(crate) fn ptr_write(tcx: TyCtxt<'_>, did: DefId) -> Option<diagnostic_api::MemoryApi> {
    use diagnostic_api::MemoryApi::*;
    match diagnostic_api::memory_api(tcx, did) {
        Some(api @ (Write | WriteUnaligned | WriteVolatile | WriteBytes)) => Some(api),
        Some(_) => None,
        None => (intrinsic_api::identify(tcx, Some(did))
            == Some(intrinsic_api::Intrinsic::WriteBytes))
        .then_some(WriteBytes),
    }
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
