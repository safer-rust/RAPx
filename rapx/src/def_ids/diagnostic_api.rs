//! Standard-library API identities registered as rustc diagnostic items.
//!
//! A diagnostic item is a definition marked with `#[rustc_diagnostic_item = "..."]`
//! in the standard library. rustc records its marker name and `DefId`, allowing
//! callers to recognize the definition without matching its module path.
//!
//! # Agent Rules
//!
//! Keep this module limited to identifying diagnostic items by `DefId`.
//! Do not depend on other RAPx modules.

use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;
use rustc_span::Symbol;

/// Whether `did` identifies the standard `Enumerate` iterator adapter.
pub(crate) fn is_enumerate(tcx: TyCtxt<'_>, did: DefId) -> bool {
    tcx.is_diagnostic_item(Symbol::intern("Enumerate"), did)
}

/// Whether `did` is `mem::size_of` or `mem::align_of`.
pub fn is_mem_size_or_align_of(tcx: TyCtxt<'_>, did: DefId) -> bool {
    is_mem_size_of(tcx, did) || tcx.is_diagnostic_item(Symbol::intern("mem_align_of"), did)
}

/// Whether `did` is `mem::size_of`.
pub fn is_mem_size_of(tcx: TyCtxt<'_>, did: DefId) -> bool {
    tcx.is_diagnostic_item(Symbol::intern("mem_size_of"), did)
}

pub fn is_ptr_read(tcx: TyCtxt<'_>, did: DefId) -> bool {
    tcx.get_diagnostic_name(did).is_some_and(|name| {
        matches!(
            name.as_str(),
            "ptr_read" | "ptr_read_unaligned" | "ptr_read_volatile"
        )
    })
}

pub fn is_ptr_write(tcx: TyCtxt<'_>, did: DefId) -> bool {
    tcx.get_diagnostic_name(did).is_some_and(|name| {
        matches!(
            name.as_str(),
            "ptr_write" | "ptr_write_unaligned" | "ptr_write_volatile" | "ptr_write_bytes"
        )
    })
}

pub fn is_ptr_write_to_uninit(tcx: TyCtxt<'_>, did: DefId) -> bool {
    tcx.get_diagnostic_name(did)
        .is_some_and(|name| matches!(name.as_str(), "ptr_write" | "ptr_write_bytes"))
}

pub fn is_ptr_copy(tcx: TyCtxt<'_>, did: DefId) -> bool {
    tcx.get_diagnostic_name(did)
        .is_some_and(|name| matches!(name.as_str(), "ptr_copy" | "ptr_copy_nonoverlapping"))
}

pub fn is_drop(tcx: TyCtxt<'_>, did: DefId) -> bool {
    tcx.is_diagnostic_item(Symbol::intern("mem_drop"), did)
}

pub fn is_drop_in_place(tcx: TyCtxt<'_>, did: DefId) -> bool {
    tcx.is_diagnostic_item(Symbol::intern("ptr_drop_in_place"), did)
}

/// Whether this is the slice constructor whose second argument is its length.
pub(crate) fn is_slice_from_raw_parts_mut(tcx: TyCtxt<'_>, did: DefId) -> bool {
    tcx.is_diagnostic_item(Symbol::intern("slice_from_raw_parts_mut"), did)
}

/// Whether the definition is the standard typed swap.
pub(crate) fn is_mem_swap(tcx: TyCtxt<'_>, did: DefId) -> bool {
    tcx.is_diagnostic_item(Symbol::intern("mem_swap"), did)
}

/// Whether this is the typed exchange of two disjoint pointer ranges.
pub(crate) fn is_ptr_swap_nonoverlapping(tcx: TyCtxt<'_>, did: DefId) -> bool {
    tcx.is_diagnostic_item(Symbol::intern("ptr_swap_nonoverlapping"), did)
}
