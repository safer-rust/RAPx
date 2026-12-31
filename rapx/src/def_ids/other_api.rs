//! Identify `core`, `alloc`, and `std` APIs without depending on MIR availability.
//! Callers use these identities to avoid costly MIR expansion where a summary
//! exists, and to preserve facts needed by verification and slicing.
//!
//! # Agent Rules
//!
//! Keep this module limited to API identity checks based on compiler metadata,
//! types, signatures, or standard-library paths. Do not depend on RAPx modules
//! outside `def_ids` or implement call semantics here.

use rustc_hir::def_id::{DefId, LOCAL_CRATE};
use rustc_middle::ty::{Ty, TyCtxt, TyKind, UintTy};

use crate::def_ids::lang_api;

use super::{diagnostic_api, is_std_api, type_ids};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum SizedTypeProperty {
    Size,
    Align,
    IsZst,
    Layout,
}

/// SIZE and ALIGN are lang items. Identify the other layout constants
/// by their declaring trait, even when a local trait has the same name.
pub(crate) fn sized_type_property(tcx: TyCtxt<'_>, id: DefId) -> Option<SizedTypeProperty> {
    use lang_api::LangItem;
    if !matches!(tcx.def_kind(id), rustc_hir::def::DefKind::AssocConst) {
        return None;
    }
    let size = lang_api::get(tcx, LangItem::SizeOf)?;
    if id == size {
        return Some(SizedTypeProperty::Size);
    }
    if lang_api::matches(tcx, id, LangItem::AlignOf) {
        return Some(SizedTypeProperty::Align);
    }
    if tcx.parent(id) != tcx.parent(size) {
        return None;
    }
    match tcx.item_name(id).as_str() {
        "IS_ZST" => Some(SizedTypeProperty::IsZst),
        "LAYOUT" => Some(SizedTypeProperty::Layout),
        _ => None,
    }
}

// Each method family checks its receiver separately after the name lookup.
macro_rules! method_names {
    ($kind:ident { $($variant:ident => $name:literal,)+ }) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub(crate) enum $kind { $($variant,)+ }

        impl $kind {
            fn from_name(name: &str) -> Option<Self> {
                match name {
                    $($name => Some(Self::$variant),)+
                    _ => None,
                }
            }
        }
    };
}

method_names! { RawPointerMethod {
    Add => "add",
    Sub => "sub",
    Offset => "offset",
    OffsetFromUnsigned => "offset_from_unsigned",
    ByteAdd => "byte_add",
    ByteSub => "byte_sub",
    ByteOffset => "byte_offset",
    Read => "read",
    Write => "write",
    Replace => "replace",
}}

pub(crate) fn raw_pointer_method(tcx: TyCtxt<'_>, id: DefId) -> Option<RawPointerMethod> {
    let method = RawPointerMethod::from_name(tcx.opt_item_name(id)?.as_str())?;
    let owner = tcx.inherent_impl_of_assoc(id)?;
    let ty = tcx.type_of(owner).instantiate_identity().skip_norm_wip();
    (tcx.crate_name(id.krate).as_str() == "core" && ty.is_raw_ptr()).then_some(method)
}

/// Single-receiver pointer conversions, including nullable references.
pub(crate) fn pointer_reference_method(
    tcx: TyCtxt<'_>,
    id: DefId,
) -> Option<(rustc_middle::ty::Mutability, bool)> {
    if !is_std_api(tcx, id) || !matches!(tcx.def_kind(id), rustc_hir::def::DefKind::AssocFn) {
        return None;
    }
    let owner = tcx.inherent_impl_of_assoc(id)?;
    let ty = tcx.type_of(owner).instantiate_identity().skip_norm_wip();
    if !ty.is_raw_ptr()
        && !ty
            .ty_adt_def()
            .is_some_and(|adt| type_ids::is_std_nonnull(adt.did()))
    {
        return None;
    }
    let sig = tcx.fn_sig(id).skip_binder();
    if sig.inputs().skip_binder().len() != 1 {
        return None;
    }
    let output = sig.output().skip_binder();
    let (reference, nullable) = match output.kind() {
        TyKind::Adt(adt, args) if diagnostic_api::is_option(tcx, adt.did()) => {
            (args.type_at(0), true)
        }
        _ => (output, false),
    };
    let TyKind::Ref(_, _, mutability) = reference.kind() else {
        return None;
    };
    Some((mutability.to_owned(), nullable))
}

/// The inherent array method `[T; N]::map`.
pub(crate) fn is_array_map(tcx: TyCtxt<'_>, id: DefId) -> bool {
    tcx.crate_name(id.krate).as_str() == "core"
        && tcx
            .opt_item_name(id)
            .is_some_and(|name| name.as_str() == "map")
        && tcx.inherent_impl_of_assoc(id).is_some_and(|impl_id| {
            matches!(
                tcx.type_of(impl_id)
                    .instantiate_identity()
                    .skip_norm_wip()
                    .kind(),
                TyKind::Array(..)
            )
        })
}

method_names! { MaybeUninitMethod {
    New => "new",
    Uninit => "uninit",
    AssumeInit => "assume_init",
    AssumeInitRef => "assume_init_ref",
    Write => "write",
}}

pub(crate) fn maybe_uninit_method(tcx: TyCtxt<'_>, id: DefId) -> Option<MaybeUninitMethod> {
    let method = MaybeUninitMethod::from_name(tcx.opt_item_name(id)?.as_str())?;
    let owner = tcx.inherent_impl_of_assoc(id)?;
    let ty = tcx.type_of(owner).instantiate_identity().skip_norm_wip();
    (is_std_api(tcx, id)
        && ty
            .ty_adt_def()
            .is_some_and(|adt| type_ids::is_maybe_uninit_type(adt.did())))
    .then_some(method)
}

pub(crate) fn is_maybe_uninit_constructor(tcx: TyCtxt<'_>, id: DefId) -> bool {
    matches!(
        maybe_uninit_method(tcx, id),
        Some(MaybeUninitMethod::New | MaybeUninitMethod::Uninit)
    )
}

pub(crate) fn is_maybe_uninit_assume_init_ref(tcx: TyCtxt<'_>, id: DefId) -> bool {
    maybe_uninit_method(tcx, id) == Some(MaybeUninitMethod::AssumeInitRef)
}

pub(crate) fn is_maybe_uninit_write(tcx: TyCtxt<'_>, id: DefId) -> bool {
    maybe_uninit_method(tcx, id) == Some(MaybeUninitMethod::Write)
}

/// Standard `Vec::insert` and `Vec::remove`, whose index is the second argument.
pub(crate) fn is_vec_indexed_shift(tcx: TyCtxt<'_>, did: DefId) -> bool {
    tcx.opt_item_name(did).is_some_and(|name| {
        matches!(name.as_str(), "insert" | "remove") && is_vec_method(tcx, did, name.as_str())
    })
}

/// The standard borrowed UTF-8 validation function, excluding owned conversions.
pub(crate) fn is_str_from_utf8(tcx: TyCtxt<'_>, did: DefId) -> bool {
    is_std_api(tcx, did)
        && matches!(
            tcx.def_path_str(did).as_str(),
            "core::str::converts::from_utf8"
                | "core::str::from_utf8"
                | "std::str::from_utf8"
                | "std::str::converts::from_utf8"
        )
}

/// Standard lossy UTF-8 conversion on String.
pub(crate) fn is_string_from_utf8_lossy(tcx: TyCtxt<'_>, did: DefId) -> bool {
    is_std_api(tcx, did)
        && tcx
            .opt_item_name(did)
            .is_some_and(|name| name.as_str() == "from_utf8_lossy")
        && tcx.inherent_impl_of_assoc(did).is_some_and(|impl_id| {
            tcx.type_of(impl_id)
                .instantiate_identity()
                .skip_norm_wip()
                .ty_adt_def()
                .is_some_and(|adt| type_ids::is_std_string(adt.did()))
        })
}

/// An inherent method on the standard Vec type.
pub(crate) fn is_vec_capacity(tcx: TyCtxt<'_>, did: DefId) -> bool {
    is_vec_method(tcx, did, "capacity")
}

fn is_vec_method(tcx: TyCtxt<'_>, did: DefId, name: &str) -> bool {
    is_std_api(tcx, did)
        && tcx
            .opt_item_name(did)
            .is_some_and(|item| item.as_str() == name)
        && tcx.inherent_impl_of_assoc(did).is_some_and(|impl_id| {
            tcx.type_of(impl_id)
                .instantiate_identity()
                .skip_norm_wip()
                .ty_adt_def()
                .is_some_and(|adt| type_ids::is_std_vec(adt.did()))
        })
}

/// Identify the standard functions returning a pointer to an owned shared payload.
pub(crate) fn is_shared_owner_into_raw(tcx: TyCtxt<'_>, did: DefId) -> bool {
    tcx.item_name(did).as_str() == "into_raw"
        && tcx.inherent_impl_of_assoc(did).is_some_and(|impl_id| {
            tcx.type_of(impl_id)
                .skip_binder()
                .ty_adt_def()
                .is_some_and(|adt| {
                    type_ids::is_std_arc(adt.did()) || type_ids::is_std_rc(adt.did())
                })
        })
}

/// Raw-pointer argument of the standard `Rc`/`Arc` reconstruction and strong-count APIs.
pub(crate) fn shared_owner_raw_arg(tcx: TyCtxt<'_>, did: DefId) -> Option<usize> {
    if !is_std_api(tcx, did)
        || !tcx.opt_item_name(did).is_some_and(|name| {
            matches!(
                name.as_str(),
                "from_raw"
                    | "from_raw_in"
                    | "increment_strong_count"
                    | "increment_strong_count_in"
                    | "decrement_strong_count"
                    | "decrement_strong_count_in"
            )
        })
    {
        return None;
    }
    let impl_id = tcx.inherent_impl_of_assoc(did)?;
    let owner = tcx
        .type_of(impl_id)
        .instantiate_identity()
        .skip_norm_wip()
        .ty_adt_def()?;
    if !matches!(
        tcx.def_path_str(owner.did()).rsplit("::").next(),
        Some("Rc" | "Arc")
    ) || !is_std_api(tcx, owner.did())
    {
        return None;
    }
    tcx.fn_sig(did)
        .skip_binder()
        .inputs()
        .skip_binder()
        .iter()
        .position(|ty| matches!(ty.kind(), TyKind::RawPtr(..)))
}

pub(crate) fn is_panic_nounwind_fmt(tcx: TyCtxt<'_>, id: DefId) -> bool {
    super::std_definition_path(tcx, id).as_deref() == Some("core::panicking::panic_nounwind_fmt")
}

/// Identify standard-library UB and precondition checks. The path builder
/// skips their costly MIR, while the VM handles them as check calls.
pub fn is_ub_check(tcx: TyCtxt<'_>, callee: DefId) -> bool {
    use rustc_hir::def::DefKind;
    if !is_std_api(tcx, callee) || tcx.def_kind(callee) != DefKind::Fn {
        return false;
    }
    let owner = tcx.parent(callee);
    match tcx.item_name(callee).as_str() {
        // The standard library macro defines this helper inside the checked function.
        "precondition_check" => matches!(
            tcx.def_kind(owner),
            DefKind::Fn | DefKind::AssocFn | DefKind::Closure
        ),
        "runtime_add_nowrap" => raw_pointer_method(tcx, owner) == Some(RawPointerMethod::Add),
        "check_language_ub"
        | "maybe_is_aligned"
        | "maybe_is_aligned_and_not_null"
        | "is_valid_allocation_size"
        | "maybe_is_nonoverlapping" => {
            tcx.crate_name(callee.krate).as_str() == "core"
                && tcx
                    .opt_item_name(owner)
                    .is_some_and(|name| name.as_str() == "ub_checks")
                && tcx.parent(owner).is_crate_root()
        }
        _ => false,
    }
}

method_names! { BoxMethod {
    New => "new",
    NewIn => "new_in",
    Leak => "leak",
    IntoRaw => "into_raw",
    FromRaw => "from_raw",
    FromRawIn => "from_raw_in",
    FromNonNull => "from_non_null",
    FromNonNullIn => "from_non_null_in",
}}

pub(crate) fn box_method(tcx: TyCtxt<'_>, id: DefId) -> Option<BoxMethod> {
    let method = BoxMethod::from_name(tcx.opt_item_name(id)?.as_str())?;
    let owner = tcx.inherent_impl_of_assoc(id)?;
    let ty = tcx.type_of(owner).instantiate_identity().skip_norm_wip();
    (ty.ty_adt_def()
        .is_some_and(|adt| type_ids::is_std_box(adt.did())))
    .then_some(method)
}

/// Identify standard `Box::new` and `Box::new_in`. Dependency slicing keeps
/// all inputs, and constructor modeling avoids treating the input as a
/// pre-existing raw owner pointer.
pub fn is_box_new(tcx: TyCtxt<'_>, did: DefId) -> bool {
    matches!(
        box_method(tcx, did),
        Some(BoxMethod::New | BoxMethod::NewIn)
    )
}

/// Identify the standard Global Box destructor method, distinct from drop glue.
pub(crate) fn is_global_box_destructor<'tcx>(
    tcx: TyCtxt<'tcx>,
    callee: DefId,
    receiver: Ty<'tcx>,
) -> bool {
    let TyKind::Adt(adt, args) = receiver.peel_refs().kind() else {
        return false;
    };
    type_ids::is_std_box(adt.did())
        && type_ids::is_global_allocator(tcx, args.type_at(1))
        && adt
            .destructor(tcx)
            .is_some_and(|destructor| destructor.did == callee)
}

/// Check whether the linked crates leave the global allocator to the runtime.
pub(crate) fn uses_default_global_allocator(tcx: TyCtxt<'_>) -> bool {
    !tcx.has_global_allocator(LOCAL_CRATE)
        && !tcx
            .crates(())
            .iter()
            .any(|&krate| tcx.has_global_allocator(krate))
}

/// The Box class reclaimed from the first argument of a raw reconstruction.
pub(crate) fn box_raw_reconstruction(tcx: TyCtxt<'_>, did: DefId) -> Option<DefId> {
    if matches!(
        box_method(tcx, did),
        Some(
            BoxMethod::FromRaw
                | BoxMethod::FromRawIn
                | BoxMethod::FromNonNull
                | BoxMethod::FromNonNullIn
        )
    ) {
        tcx.lang_items().owned_box()
    } else {
        None
    }
}

method_names! { NonNullMethod {
    AsPtr => "as_ptr",
    AsRef => "as_ref",
    AsMut => "as_mut",
    NewUnchecked => "new_unchecked",
    Dangling => "dangling",
}}

pub(crate) fn non_null_method(tcx: TyCtxt<'_>, id: DefId) -> Option<NonNullMethod> {
    let method = NonNullMethod::from_name(tcx.opt_item_name(id)?.as_str())?;
    let owner = tcx.inherent_impl_of_assoc(id)?;
    let ty = tcx.type_of(owner).instantiate_identity().skip_norm_wip();
    (ty.ty_adt_def()
        .is_some_and(|adt| type_ids::is_std_nonnull(adt.did())))
    .then_some(method)
}

pub fn is_nonnull_dangling(tcx: TyCtxt<'_>, did: DefId) -> bool {
    non_null_method(tcx, did) == Some(NonNullMethod::Dangling)
        && tcx
            .fn_sig(did)
            .skip_binder()
            .inputs()
            .skip_binder()
            .is_empty()
}

/// Identify `ManuallyDrop::drop` so verification and slicing preserve its
/// explicit lifetime-ending effect.
pub fn is_manually_drop(tcx: TyCtxt<'_>, did: DefId) -> bool {
    is_manually_drop_method(tcx, did, "drop")
}

/// Identify the standard operation that takes the wrapped value by value.
pub(crate) fn is_manually_drop_into_inner(tcx: TyCtxt<'_>, did: DefId) -> bool {
    is_manually_drop_method(tcx, did, "into_inner")
}

fn is_manually_drop_method(tcx: TyCtxt<'_>, did: DefId, name: &str) -> bool {
    let Some(impl_id) = tcx.inherent_impl_of_assoc(did) else {
        return false;
    };
    let self_ty = tcx.type_of(impl_id).instantiate_identity();
    let self_ty = self_ty.skip_norm_wip();
    matches!(self_ty.kind(), TyKind::Adt(adt, _)
        if tcx.is_lang_item(adt.did(), lang_api::LangItem::ManuallyDrop))
        && tcx.item_name(did).as_str() == name
}

/// Identify `drop`, `drop_in_place`, and `ManuallyDrop::drop`. Slicing keeps
/// these calls because they can end a value's lifetime.
pub fn is_drop_fn(tcx: TyCtxt<'_>, target: DefId) -> bool {
    diagnostic_api::is_drop(tcx, target)
        || diagnostic_api::is_drop_in_place(tcx, target)
        || is_manually_drop(tcx, target)
}

pub(crate) fn is_atomic_fetch_update(tcx: TyCtxt<'_>, did: DefId) -> bool {
    tcx.opt_item_name(did)
        .is_some_and(|name| name.as_str() == "fetch_update")
        && is_atomic_update_method(tcx, did)
}

/// Identify standard `Atomic*` methods that update their stored value.
pub(crate) fn is_atomic_update_method(tcx: TyCtxt<'_>, did: DefId) -> bool {
    let Some(impl_id) = tcx.inherent_impl_of_assoc(did) else {
        return false;
    };
    let Some(adt) = tcx.type_of(impl_id).skip_binder().ty_adt_def() else {
        return false;
    };
    super::canonical_std_def_path(tcx, adt.did()).is_some_and(|owner| {
        owner.starts_with("core::sync::atomic::Atomic")
            || owner.starts_with("std::sync::atomic::Atomic")
    }) && matches!(
        tcx.item_name(did).as_str(),
        "store"
            | "swap"
            | "compare_exchange"
            | "compare_exchange_weak"
            | "fetch_add"
            | "fetch_sub"
            | "fetch_and"
            | "fetch_nand"
            | "fetch_or"
            | "fetch_xor"
            | "fetch_not"
            | "fetch_update"
            | "fetch_max"
            | "fetch_min"
            | "fetch_ptr_add"
            | "fetch_ptr_sub"
            | "fetch_byte_add"
            | "fetch_byte_sub"
    )
}

/// Identify `*const T::align_offset` and `*mut T::align_offset` for their call
/// effect, which takes priority over expanding their available MIR. Their
/// internal helper has costly branches and symbolic bitwise arithmetic:
/// expanding it is much slower, and the VM loses the guarantee that a result
/// other than `usize::MAX` aligns `ptr + offset * size_of::<T>()`. Modeling the
/// bitwise operations exactly also makes branch solving time out.
pub fn is_align_offset(tcx: TyCtxt<'_>, did: DefId) -> bool {
    if !is_std_api(tcx, did)
        || !tcx
            .opt_item_name(did)
            .is_some_and(|name| name.as_str() == "align_offset")
    {
        return false;
    }
    let sig = tcx.fn_sig(did).skip_binder();
    let inputs = sig.inputs().skip_binder();
    inputs.len() == 2
        && matches!(inputs[0].kind(), TyKind::RawPtr(..))
        && matches!(inputs[1].kind(), TyKind::Uint(UintTy::Usize))
        && matches!(
            sig.output().skip_binder().kind(),
            TyKind::Uint(UintTy::Usize)
        )
}

/// Standard operations used by the borrowed-string collection proof.
#[derive(Clone, Copy)]
pub(crate) enum BorrowedStringSetApi {
    New,
    Insert,
    IntoIter,
    Next,
    Clone,
}

pub(crate) fn is_string_vec_ref(ty: rustc_middle::ty::Ty<'_>) -> bool {
    matches!(ty.kind(), TyKind::Ref(_, inner, rustc_middle::ty::Mutability::Not)
        if matches!(inner.kind(), TyKind::Adt(adt, args)
            if type_ids::is_std_vec(adt.did())
                && args.type_at(0).ty_adt_def().is_some_and(|adt| type_ids::is_std_string(adt.did()))))
}

pub(crate) fn is_default_string_set<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    default_set_key(tcx, ty).is_some_and(|key| {
        key.ty_adt_def()
            .is_some_and(|adt| type_ids::is_std_string(adt.did()))
    })
}

pub(crate) fn pointer_set_pointee<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<Ty<'tcx>> {
    match &default_set_key(tcx, ty)?.kind() {
        TyKind::RawPtr(inner, _) if inner.ty_adt_def().is_some_and(|adt| adt.is_struct()) => {
            Some(*inner)
        }
        _ => None,
    }
}

fn default_set_key<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<Ty<'tcx>> {
    match ty.kind() {
        TyKind::Adt(adt, args)
            if is_std_api(tcx, adt.did())
                && tcx.item_name(adt.did()).as_str() == "HashSet"
                && args.type_at(1).ty_adt_def().is_some_and(|hasher| {
                    is_std_api(tcx, hasher.did())
                        && tcx.item_name(hasher.did()).as_str() == "RandomState"
                }) =>
        {
            Some(args.type_at(0))
        }
        _ => None,
    }
}

pub(crate) fn borrowed_string_set_api(tcx: TyCtxt<'_>, did: DefId) -> Option<BorrowedStringSetApi> {
    if !is_std_api(tcx, did) {
        return None;
    }
    let owner = tcx
        .inherent_impl_of_assoc(did)
        .or_else(|| tcx.trait_impl_of_assoc(did))?;
    let ty = tcx.type_of(owner).instantiate_identity().skip_norm_wip();
    let name = tcx.opt_item_name(did)?;
    // The impl is generic in Vec's element type. The caller verifies the
    // instantiated receiver is the shared Vec<String> input.
    if name.as_str() == "into_iter"
        && matches!(ty.kind(), TyKind::Ref(_, inner, rustc_middle::ty::Mutability::Not)
            if inner.ty_adt_def().is_some_and(|adt| type_ids::is_std_vec(adt.did())))
    {
        return Some(BorrowedStringSetApi::IntoIter);
    }
    let adt = ty.ty_adt_def()?;
    match name.as_str() {
        "clone" if type_ids::is_std_string(adt.did()) => Some(BorrowedStringSetApi::Clone),
        "next" if type_ids::is_std_iter_or_itermut(adt.did()) => Some(BorrowedStringSetApi::Next),
        "new" if tcx.item_name(adt.did()).as_str() == "HashSet" => Some(BorrowedStringSetApi::New),
        "insert" if tcx.item_name(adt.did()).as_str() == "HashSet" => {
            Some(BorrowedStringSetApi::Insert)
        }
        _ => None,
    }
}

/// The inherent slice method returning two disjoint mutable subslices.
pub(crate) fn is_slice_split_at_mut(tcx: TyCtxt<'_>, id: DefId) -> bool {
    is_slice_method(tcx, id, "split_at_mut")
}

pub(crate) fn is_non_null_from<'tcx>(tcx: TyCtxt<'tcx>, id: DefId, result: Ty<'tcx>) -> bool {
    result
        .ty_adt_def()
        .is_some_and(|adt| type_ids::is_std_nonnull(adt.did()))
        && tcx.crate_name(id.krate).as_str() == "core"
        && diagnostic_api::is_from(tcx, id)
}

pub(crate) fn is_slice_align_to(tcx: TyCtxt<'_>, id: DefId) -> bool {
    is_slice_method(tcx, id, "align_to") || is_slice_method(tcx, id, "align_to_mut")
}

pub(crate) fn is_slice_len(tcx: TyCtxt<'_>, did: DefId) -> bool {
    is_slice_method(tcx, did, "len")
}

pub(crate) fn is_slice_as_mut_ptr(tcx: TyCtxt<'_>, did: DefId) -> bool {
    is_slice_method(tcx, did, "as_mut_ptr")
}

fn is_slice_method(tcx: TyCtxt<'_>, id: DefId, method: &str) -> bool {
    tcx.crate_name(id.krate).as_str() == "core"
        && tcx
            .opt_item_name(id)
            .is_some_and(|name| name.as_str() == method)
        && tcx.inherent_impl_of_assoc(id).is_some_and(|imp| {
            matches!(
                tcx.type_of(imp)
                    .instantiate_identity()
                    .skip_norm_wip()
                    .kind(),
                TyKind::Slice(_)
            )
        })
}

pub(crate) fn is_constant_format_constructor(tcx: TyCtxt<'_>, did: DefId) -> bool {
    matches!(tcx.crate_name(did.krate).as_str(), "core" | "std")
        && matches!(tcx.item_name(did).as_str(), "new_const" | "from_str")
        && tcx.def_path_str(did).contains("fmt::Arguments::")
}

/// A trait call carries Self in its first type argument. For a resolved impl
/// method the first argument can be the element type instead.
pub(crate) fn is_slice_iterator_next<'tcx>(
    tcx: TyCtxt<'tcx>,
    did: DefId,
    first_type: Option<Ty<'tcx>>,
) -> bool {
    if !lang_api::is_iterator_next(tcx, did) {
        return false;
    }
    let receiver = if lang_api::matches(tcx, did, lang_api::LangItem::IteratorNext) {
        first_type
    } else {
        tcx.impl_of_assoc(did)
            .map(|owner| tcx.type_of(owner).instantiate_identity().skip_norm_wip())
    };
    receiver
        .and_then(|ty| ty.ty_adt_def())
        .is_some_and(|adt| type_ids::is_std_iter_or_itermut(adt.did()))
}
