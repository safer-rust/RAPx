//! Compiler lang-item identities used across RAPx.
//!
//! # Agent Rules
//!
//! Keep this module limited to identifying rustc lang items and their trait
//! methods by `DefId`. Do not depend on other RAPx modules.

pub(crate) use rustc_attr_ir::LangItem;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;

/// Look up a lang item when callers need its identity to query rustc.
pub(crate) fn get(tcx: TyCtxt<'_>, item: LangItem) -> Option<DefId> {
    tcx.lang_items().get(item)
}

/// Match a compiler-provided lang item by its `DefId`.
pub(crate) fn matches(tcx: TyCtxt<'_>, def_id: DefId, item: LangItem) -> bool {
    tcx.is_lang_item(def_id, item)
}

/// Resolve the Option variants by identity, independently of declaration order.
pub(crate) fn option_variants(
    tcx: TyCtxt<'_>,
) -> Option<(
    rustc_middle::ty::AdtDef<'_>,
    rustc_abi::VariantIdx,
    rustc_abi::VariantIdx,
)> {
    let items = tcx.lang_items();
    let adt = tcx.adt_def(items.option_type()?);
    Some((
        adt,
        adt.variant_index_with_id(items.option_some_variant()?),
        adt.variant_index_with_id(items.option_none_variant()?),
    ))
}

/// Whether this wrapper can hold a reference whose pointee is no longer live.
pub(crate) fn is_maybe_dangling_wrapper(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    matches(tcx, def_id, LangItem::ManuallyDrop) || matches(tcx, def_id, LangItem::MaybeDangling)
}

/// Whether this is one of the three callable traits.
pub(crate) fn is_fn_trait(tcx: TyCtxt<'_>, trait_id: DefId) -> bool {
    matches(tcx, trait_id, LangItem::Fn)
        || matches(tcx, trait_id, LangItem::FnMut)
        || matches(tcx, trait_id, LangItem::FnOnce)
}

/// Whether `did` is the `FnMut::call_mut` trait method.
pub(crate) fn is_call_mut(tcx: TyCtxt<'_>, did: DefId) -> bool {
    tcx.opt_associated_item(did)
        .and_then(|item| item.trait_container(tcx))
        .is_some_and(|trait_id| matches(tcx, trait_id, LangItem::FnMut))
        && tcx.item_name(did).as_str() == "call_mut"
}

/// Whether `did` is a method of the `Clone` trait.
pub(crate) fn is_clone(tcx: TyCtxt<'_>, did: DefId) -> bool {
    tcx.opt_associated_item(did)
        .and_then(|item| item.trait_container(tcx))
        .is_some_and(|trait_id| matches(tcx, trait_id, LangItem::Clone))
}

fn trait_method(tcx: TyCtxt<'_>, did: DefId, item: LangItem) -> bool {
    matches(tcx, did, item)
        || tcx
            .opt_associated_item(did)
            .and_then(|assoc| assoc.trait_item_def_id())
            .is_some_and(|method| matches(tcx, method, item))
}

pub(crate) fn is_from_residual(tcx: TyCtxt<'_>, did: DefId) -> bool {
    trait_method(tcx, did, LangItem::TryTraitFromResidual)
}

pub(crate) fn is_try_branch(tcx: TyCtxt<'_>, did: DefId) -> bool {
    trait_method(tcx, did, LangItem::TryTraitBranch)
}

pub(crate) fn is_iterator_next(tcx: TyCtxt<'_>, did: DefId) -> bool {
    trait_method(tcx, did, LangItem::IteratorNext)
}

/// The plain `panic!` entry point, which only consumes a static message.
pub(crate) fn is_panic_exit(tcx: TyCtxt<'_>, callee: DefId) -> bool {
    matches(tcx, callee, LangItem::Panic)
}

/// Panic lang items used as diverging exits in MIR.
pub(crate) fn is_panic_family(tcx: TyCtxt<'_>, callee: DefId) -> bool {
    is_panic_exit(tcx, callee)
        || matches(tcx, callee, LangItem::PanicNounwind)
        || matches(tcx, callee, LangItem::PanicFmt)
        || matches(tcx, callee, LangItem::PanicDisplay)
        || matches(tcx, callee, LangItem::ConstPanicFmt)
        || matches(tcx, callee, LangItem::PanicBoundsCheck)
        || matches(tcx, callee, LangItem::PanicMisalignedPointerDereference)
}

/// The range struct a `DefId` denotes.
pub(crate) enum RangeKind {
    RangeTo,
    RangeFrom,
    Range,
    RangeInclusive,
    Other,
}

/// Classify a `DefId` as one of the `core::ops::Range*` structs, or as its
/// `Copy` counterpart in `core::range`, which has the same field layout.
pub(crate) fn range_kind(tcx: TyCtxt<'_>, def_id: DefId) -> RangeKind {
    if matches(tcx, def_id, LangItem::RangeTo) {
        RangeKind::RangeTo
    } else if matches(tcx, def_id, LangItem::RangeFrom)
        || matches(tcx, def_id, LangItem::RangeFromCopy)
    {
        RangeKind::RangeFrom
    } else if matches(tcx, def_id, LangItem::RangeInclusiveStruct)
        || matches(tcx, def_id, LangItem::RangeInclusiveCopy)
    {
        RangeKind::RangeInclusive
    } else if matches(tcx, def_id, LangItem::Range) || matches(tcx, def_id, LangItem::RangeCopy) {
        RangeKind::Range
    } else {
        RangeKind::Other
    }
}
