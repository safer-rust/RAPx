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
use rustc_span::{Symbol, sym};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum MarkerTraitKind {
    Send,
    Sync,
}

impl MarkerTraitKind {
    pub(crate) fn def_id(self, tcx: TyCtxt<'_>) -> Option<DefId> {
        tcx.get_diagnostic_item(match self {
            Self::Send => sym::Send,
            Self::Sync => sym::Sync,
        })
    }

    pub(crate) fn from_def_id(tcx: TyCtxt<'_>, id: DefId) -> Option<Self> {
        [Self::Send, Self::Sync]
            .into_iter()
            .find(|kind| kind.def_id(tcx) == Some(id))
    }
}

/// Whether `did` identifies the standard `Enumerate` iterator adapter.
pub(crate) fn is_enumerate(tcx: TyCtxt<'_>, did: DefId) -> bool {
    tcx.is_diagnostic_item(Symbol::intern("Enumerate"), did)
}

/// Whether `did` is `mem::size_of` or `mem::align_of`.
pub fn is_mem_size_or_align_of(tcx: TyCtxt<'_>, did: DefId) -> bool {
    is_mem_size_of(tcx, did) || is_mem_align_of(tcx, did)
}

/// Whether `did` is `mem::size_of`.
pub fn is_mem_size_of(tcx: TyCtxt<'_>, did: DefId) -> bool {
    tcx.is_diagnostic_item(Symbol::intern("mem_size_of"), did)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum MemoryApi {
    Zeroed,
    Replace,
    Swap,
    Read,
    ReadUnaligned,
    ReadVolatile,
    Write,
    WriteUnaligned,
    WriteVolatile,
    WriteBytes,
    SliceFromRawParts,
    SliceFromRawPartsMut,
}

pub(crate) fn memory_api(tcx: TyCtxt<'_>, did: DefId) -> Option<MemoryApi> {
    use MemoryApi::*;
    Some(match tcx.get_diagnostic_name(did)?.as_str() {
        "mem_zeroed" => Zeroed,
        "ptr_replace" => Replace,
        "ptr_swap" => Swap,
        "ptr_read" => Read,
        "ptr_read_unaligned" => ReadUnaligned,
        "ptr_read_volatile" => ReadVolatile,
        "ptr_write" => Write,
        "ptr_write_unaligned" => WriteUnaligned,
        "ptr_write_volatile" => WriteVolatile,
        "ptr_write_bytes" => WriteBytes,
        "slice_from_raw_parts" => SliceFromRawParts,
        "slice_from_raw_parts_mut" => SliceFromRawPartsMut,
        _ => return None,
    })
}

pub(crate) fn is_ptr_null_mut(tcx: TyCtxt<'_>, did: DefId) -> bool {
    tcx.is_diagnostic_item(Symbol::intern("ptr_null_mut"), did)
}

pub(crate) fn is_ptr_is_null(tcx: TyCtxt<'_>, did: DefId) -> bool {
    tcx.is_diagnostic_item(Symbol::intern("ptr_is_null"), did)
}

pub fn is_ptr_read(tcx: TyCtxt<'_>, did: DefId) -> bool {
    use MemoryApi::*;
    matches!(
        memory_api(tcx, did),
        Some(Read | ReadUnaligned | ReadVolatile)
    )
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
    memory_api(tcx, did) == Some(MemoryApi::SliceFromRawPartsMut)
}

/// Whether the definition is the standard typed swap.
pub(crate) fn is_mem_swap(tcx: TyCtxt<'_>, did: DefId) -> bool {
    tcx.is_diagnostic_item(Symbol::intern("mem_swap"), did)
}

/// Whether this is the typed exchange of two disjoint pointer ranges.
pub(crate) fn is_ptr_swap_nonoverlapping(tcx: TyCtxt<'_>, did: DefId) -> bool {
    tcx.is_diagnostic_item(Symbol::intern("ptr_swap_nonoverlapping"), did)
}

pub(crate) fn is_mem_align_of(tcx: TyCtxt<'_>, did: DefId) -> bool {
    tcx.is_diagnostic_item(Symbol::intern("mem_align_of"), did)
}

pub(crate) fn is_plain_ptr_write(tcx: TyCtxt<'_>, did: DefId) -> bool {
    memory_api(tcx, did) == Some(MemoryApi::Write)
}

pub(crate) fn is_slice_from_raw_parts(tcx: TyCtxt<'_>, did: DefId) -> bool {
    memory_api(tcx, did) == Some(MemoryApi::SliceFromRawParts)
}

pub(crate) fn is_box_assume_init_into_vec(tcx: TyCtxt<'_>, did: DefId) -> bool {
    tcx.is_diagnostic_item(Symbol::intern("box_assume_init_into_vec_unsafe"), did)
}

pub(crate) fn is_mem_forget(tcx: TyCtxt<'_>, did: DefId) -> bool {
    tcx.is_diagnostic_item(Symbol::intern("mem_forget"), did)
}

pub(crate) fn is_maybe_uninit_uninit(tcx: TyCtxt<'_>, did: DefId) -> bool {
    tcx.is_diagnostic_item(Symbol::intern("maybe_uninit_uninit"), did)
}

pub(crate) fn is_option(tcx: TyCtxt<'_>, did: DefId) -> bool {
    tcx.is_diagnostic_item(Symbol::intern("Option"), did)
}

pub(crate) fn is_result(tcx: TyCtxt<'_>, did: DefId) -> bool {
    tcx.is_diagnostic_item(Symbol::intern("Result"), did)
}

pub(crate) fn is_nonzero(tcx: TyCtxt<'_>, did: DefId) -> bool {
    tcx.is_diagnostic_item(Symbol::intern("NonZero"), did)
}

pub(crate) fn is_from(tcx: TyCtxt<'_>, did: DefId) -> bool {
    let method = tcx
        .opt_associated_item(did)
        .and_then(|item| item.trait_item_def_id())
        .unwrap_or(did);
    tcx.is_diagnostic_item(Symbol::intern("from_fn"), method)
}
