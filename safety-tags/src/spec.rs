//! Built-in safety predicates, their call forms and verification rules.
//! `check` and `check_*` methods interpret supplied evidence. Formula builders
//! use the host's logic. The host resolves types and proves symbolic conditions.
//! `Pinned` and `Opened` require evidence beyond the numeric pointer or descriptor.

mod address;
mod alias;
mod alive;
mod allocated;
pub(crate) mod compound;
mod contain_no_type;
mod declare;
mod helpers;
mod in_bound;
mod index_in_bound;
mod indices_disjoint;
mod indices_in_bound;
mod init;
mod no_padding;
mod non_overlap;
mod owning;
mod ptr_from;
mod ref_send;
mod signature;
mod size;
mod slice_offset;
mod subslice_transmute;
mod todo;
mod r#trait;
mod typed;
mod uni_internal_mut;
mod unreachable;
mod unwrap;
mod valid_c_string;
mod valid_num;
mod valid_string;
mod valid_transmute;
mod write_access;

pub use crate::logic::Contains;
pub use crate::logic::Contains as ContainNoTypeEvidence;
pub use crate::logic::Contains as NoRawPtrEvidence;
pub use crate::logic::Contains as RefSendEvidence;
pub use address::{AlignEvidence, NonNullEvidence, NullEvidence};
pub use alias::AliasEvidence;
pub use alias::{Access, AliasResult, BorrowFacts, ReadEffect, ReferenceView, TransferEffect};
pub use alive::{AliveLifetimeEvidence, AliveStorageEvidence, StorageEvidence};
pub use allocated::AllocatedEvidence as AllocatedAllocatorEvidence;
pub use allocated::AllocatedEvidence as AllocatedElementsEvidence;
pub use allocated::AllocatedEvidence as AllocatedPointerEvidence;
pub use allocated::AllocatedEvidence;
use declare::define_properties;
pub use in_bound::{
    InBoundPointerEvidence, InBoundSliceEvidence, InBoundTypedPointerEvidence, SliceSelection,
};
pub use index_in_bound::IndexInBoundEvidence;
pub use indices_disjoint::{IndexRange, IndicesDisjointEvidence};
pub use indices_in_bound::IndicesInBoundEvidence;
pub use init::InitEvidence as InitElementsEvidence;
pub use init::InitEvidence as InitPointerEvidence;
pub use init::InitEvidence;
pub use no_padding::NoPaddingEvidence;
pub use non_overlap::{
    NonOverlapElementsEvidence, NonOverlapIndicesEvidence, NonOverlapPointersEvidence,
    NonOverlapTypedPointersEvidence, PointerOperands,
};
pub use owning::OwningEvidence as OwningElementsEvidence;
pub use owning::OwningEvidence as OwningPointerEvidence;
pub use owning::OwningEvidence as OwningTypedPointerEvidence;
pub use owning::OwningEvidence;
pub use ptr_from::PtrFromEvidence;
pub use signature::{
    ArgKind, ContractKind, FormError, FormLowering, LifetimeArg, NamedPropertyArgs, PropertySpec,
    bool_arg, find_spec, tag_name_for_kind,
};
pub use size::{SizeBytesEvidence, SizeSizednessEvidence};
pub use slice_offset::{SliceOffsetEvidence, SliceResult, SliceShape};
pub use subslice_transmute::SubsliceTransmuteEvidence;
pub use todo::{
    AtomicUpdateEvidence, NoInternalMutEvidence, NonVolatileEvidence, OpenedEvidence,
    PinnedEvidence,
};
pub use r#trait::TraitEvidence;
pub use typed::TypedEvidence as TypedElementsEvidence;
pub use typed::TypedEvidence as TypedPointerEvidence;
/// Compatibility name for [`TypedEvidence`].
pub use typed::TypedEvidence as TypedFacts;
pub use typed::{
    ElementCount, FieldWrapper, PayloadAccess, StoredType, StructField, StructFields, TypedEvidence,
};
pub use uni_internal_mut::UniInternalMutEvidence;
pub use unwrap::UnwrapEvidence;
pub use valid_c_string::ValidCStringEvidence as ValidCStringBytesEvidence;
pub use valid_c_string::ValidCStringEvidence as ValidCStringScanEvidence;
pub use valid_c_string::ValidCStringEvidence;
pub use valid_num::{ComparisonOperands, ValidNumEvidence};
pub use valid_string::ValidStringEvidence as ValidStringBytesEvidence;
pub use valid_string::ValidStringEvidence as ValidStringIteratorEvidence;
pub use valid_string::ValidStringEvidence;
pub use valid_transmute::ValidTransmuteEvidence;
pub use write_access::WriteAccess;

// Keep declarations in alphabetical order by Rust identifier.
define_properties! {
    /// Aliasing hazard originating at `p`. See [live reference conflicts](Alias::check_borrow).
    Alias(p: Target): Hazard => check(AliasEvidence<'_>);

    /// The address of `p` is a multiple of the alignment of `T`.
    Align(p: Target, T: Ty): Precond => check(AlignEvidence<I>);

    /// The pointee's storage [is live](Alive::check) at the point of use.
    /// With a lifetime argument, the source must also [outlive it](Alive::check_lifetime).
    Alive(p: Target): Precond as Storage => check(AliveStorageEvidence<I>);
    Alive(p: Target, lifetime: Lifetime): Precond as Lifetime => check(AliveLifetimeEvidence<I>);

    /// A [live allocation](Allocated::check_subrange) covers the requested elements at `p`. A named allocator can be specified with `allocator = name`.
    Allocated(p: Target): Precond as Pointer => check(AllocatedPointerEvidence<I>);
    Allocated(p: Target, T: Ty, n: Expr = 1): Precond as Elements => check(AllocatedElementsEvidence<I>);
    Allocated(p: Target, T: Ty, n: Expr = 1, allocator: Ident): Precond as Allocator => check(AllocatedAllocatorEvidence<I>);

    /// Raw pointer updates are synchronized or atomic.
    AtomicUpdate(T: Ty): Precond => check(AtomicUpdateEvidence);

    /// The type structurally excludes the named types. More than one exclusion is allowed.
    ContainNoType(T: Ty, excluded: Ident, ...): Precond => check(ContainNoTypeEvidence);

    /// A [pointer movement](InBound::check_within) stays within its allocation,
    /// or a slice [index](InBound::check_index) or [range](InBound::check_range) fits.
    InBound(p: Target): Precond as Pointer => check(InBoundPointerEvidence<I>);
    InBound(slice: Target, index: Expr): Precond as Slice(index_access) => check(InBoundSliceEvidence<I>);
    InBound(p: Target, T: Ty, count: Expr = 1): Precond as TypedPointer => check(InBoundTypedPointerEvidence<I>);

    /// The index selects a valid element or range for a slice of this length.
    IndexInBound(index: Target, len: Expr): Postcond => check(IndexInBoundEvidence<I>);

    /// The two indices select disjoint elements.
    IndicesDisjoint(left: Target, right: Target): Postcond => check(IndicesDisjointEvidence<I>);

    /// Every index selects a valid element or range for this length.
    IndicesInBound(indices: Target, len: Expr): Precond => check(IndicesInBoundEvidence<I>);

    /// The selected elements are initialized and satisfy the type invariant of `T`. See [prefix coverage](Init::check_prefix).
    Init(p: Target): Precond | Hazard | Option as Pointer => check(InitPointerEvidence<I>);
    Init(p: Target, T: Ty, n: Expr = 1): Precond | Hazard | Option as Elements => check(InitElementsEvidence<I>);

    /// The type contains no interior mutability.
    NoInternalMut(T: Ty): Precond => check(NoInternalMutEvidence);

    /// The type has [no internal or trailing padding](NoPadding::check_fields).
    NoPadding(T: Ty): Precond => check(NoPaddingEvidence);

    /// The type contains no raw pointers.
    NoRawPtr(T: Ty): Precond => check(NoRawPtrEvidence);

    /// The address of `p` is nonzero.
    NonNull(p: Target): Precond => check(NonNullEvidence<I>);

    /// The selected [memory ranges](NonOverlap::check_elements) or
    /// [index ranges](NonOverlap::check_index_overlap) are pairwise disjoint.
    NonOverlap(indices: Target): Precond as Indices => check(NonOverlapIndicesEvidence<I>);
    NonOverlap(left: Target, right: Target): Precond as Pointers => check(NonOverlapPointersEvidence<I>);
    NonOverlap(left: Target, right: Target, T: Ty): Precond as TypedPointers => check(NonOverlapTypedPointersEvidence<I>);
    NonOverlap(left: Target, right: Target, T: Ty, n: Expr): Precond as Elements => check(NonOverlapElementsEvidence<I>);

    /// The memory is nonvolatile. [The placeholder](NonVolatile::check_nothing) assumes this.
    NonVolatile(p: Target): Precond => check(NonVolatileEvidence);
    NonVolatile(p: Target, T: Ty): Precond => check(NonVolatileEvidence);
    NonVolatile(p: Target, T: Ty, n: Expr): Precond => check(NonVolatileEvidence);

    /// The address of `p` is zero.
    Null(p: Target): Precond => check(NullEvidence<I>);

    /// The descriptor is open. Nonnegative numbers alone do not establish this.
    Opened(fd: Target): Precond => check(OpenedEvidence);

    /// The pointee has [no other live owner](Owning::check).
    Owning(p: Target): Precond as Pointer => check(OwningPointerEvidence);
    Owning(p: Target, T: Ty): Precond as TypedPointer => check(OwningTypedPointerEvidence);
    Owning(p: Target, T: Ty, n: Expr): Precond as Elements => check(OwningElementsEvidence);

    /// The pointee stays at its address for the required lifetime.
    Pinned(p: Target, lifetime: Lifetime): Precond | Hazard => check(PinnedEvidence);

    /// The pointer came from [a matching transfer](PtrFrom::check) via `T::into_raw` on this path.
    PtrFrom(p: Target, T: Ty): Precond => check(PtrFromEvidence);

    /// Shared mutations through `&T` are synchronized.
    RefSend(T: Ty): Precond => check(RefSendEvidence);

    /// The type has the specified [size in bytes](Size::bytes) or the indicated sizedness.
    Size(T: Ty, sizedness: Ident): Precond | Option as Sizedness => check(SizeSizednessEvidence);
    Size(T: Ty, bytes: Expr): Precond | Option as Bytes => check(SizeBytesEvidence<I>);

    /// The result retains the slice's allocation and starts at its address plus
    /// the selected element offset times the element size (zero for ZSTs).
    /// A single index selects one element. A slice selected by a normalized
    /// range retains its length in elements, including for empty ranges.
    /// [InBound] separately specifies whether the selection is valid.
    SliceOffset(result: Target, slice: Target, index: Target): Postcond => check(SliceOffsetEvidence<I>);

    /// Each destination-sized chunk of the source is a valid destination value.
    SubsliceTransmute(From: Ty, To: Ty): Precond => check(SubsliceTransmuteEvidence<T>);

    /// The type implements the named trait.
    Trait(T: Ty, bound: Ident): Precond | Option => check(TraitEvidence);

    /// Each selected value satisfies the type invariant of `T`. See [type checks](Typed::check).
    Typed(p: Target): Precond as Pointer => check(TypedPointerEvidence<'_, T>);
    Typed(p: Target, T: Ty, n: Expr = 1): Precond as Elements => check(TypedElementsEvidence<'_, T>);

    /// Interior mutation is exclusive to a unique owner.
    UniInternalMut(T: Ty): Precond => check(UniInternalMutEvidence);

    /// Placeholder for an unresolved contract.
    Unknown as "TobeSpecified": Precond;

    /// Execution cannot reach this point.
    Unreachable(): Precond => check;

    /// The discriminant equals that of the requested variant.
    Unwrap(value: Target, variant: Ident): Precond => check(UnwrapEvidence<I>);

    /// Scan to the first NUL, or check a [bounded string](crate::strings::CStrMode).
    /// With a length, `with_nul` defaults to true.
    ValidCString(p: Target): Precond as Scan => check(ValidCStringScanEvidence<I>);
    ValidCString(p: Target, n: Expr): Precond as Bytes => check(ValidCStringBytesEvidence<I>);
    ValidCString(p: Target, n: Expr, with_nul: Bool): Precond as Bytes => check(ValidCStringBytesEvidence<I>);

    /// All supplied [numeric comparisons](crate::numeric::RelOp) hold, for example `ValidNum(i <= n)`.
    ValidNum(condition: Expr, ...): Precond => check(ValidNumEvidence<I>);

    /// The selected bytes form [valid UTF-8](crate::strings::valid_utf8).
    ValidString(p: Target, T: Ty, n: Expr): Precond | Hazard as Bytes => check(ValidStringBytesEvidence<I>);
    ValidString(p: Target): Precond | Hazard as Iterator => check(ValidStringIteratorEvidence<I>);

    /// Every valid source representation is [valid for the destination](ValidTransmute::check).
    ValidTransmute(From: Ty, To: Ty): Precond => check(ValidTransmuteEvidence);
}
