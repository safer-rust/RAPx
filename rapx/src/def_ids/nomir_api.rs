//! Known standard-library APIs without MIR.
//!
//! # Agent Rules
//!
//! Keep this module limited to identifying standard-library APIs when their
//! MIR is unavailable. Do not depend on other RAPx modules.

use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;

use super::std_definition_path;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum NoMirApi {
    Alloc,
    Dealloc,
    Realloc,
    AllocZeroed,
    AllocShimMarker,
    ConvertVec,
}

pub(crate) fn identify(tcx: TyCtxt<'_>, did: DefId) -> Option<NoMirApi> {
    if tcx.is_mir_available(did) {
        return None;
    }
    let path = std_definition_path(tcx, did)?;
    // Local definitions omit the crate prefix when verifying the standard library.
    let relative = if did.is_local() {
        path.as_str()
    } else {
        path.strip_prefix("alloc::")
            .or_else(|| path.strip_prefix("std::"))?
    };
    use NoMirApi::*;
    Some(match relative {
        "alloc::__rust_alloc" => Alloc,
        "alloc::__rust_dealloc" => Dealloc,
        "alloc::__rust_realloc" => Realloc,
        "alloc::__rust_alloc_zeroed" => AllocZeroed,
        "alloc::__rust_no_alloc_shim_is_unstable_v2" => AllocShimMarker,
        "slice::<impl [T]>::to_vec_in::ConvertVec::to_vec" => ConvertVec,
        _ => return None,
    })
}
