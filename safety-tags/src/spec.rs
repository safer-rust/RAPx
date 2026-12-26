//! Built-in safety predicates, their call forms and verification rules.
//! `check` and `check_*` methods interpret supplied facts. Formula builders
//! use the host's logic. The host resolves types and proves symbolic conditions.
//! `Pinned` and `Opened` require evidence beyond the numeric pointer or descriptor.

mod alias;
mod alive;
mod allocated;
mod atomic_update;
pub(crate) mod compound;
mod contain_no_type;
mod declare;
mod helpers;
mod in_bound;
mod index_in_bound;
mod indices_disjoint;
mod indices_in_bound;
mod init;
mod no_internal_mut;
mod no_padding;
mod no_raw_ptr;
mod non_overlap;
mod non_volatile;
mod opened;
mod owning;
mod pinned;
mod ptr_from;
mod ref_send;
mod signature;
mod size;
mod slice_offset;
mod subslice_transmute;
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
pub use alias::{Access, AliasResult, BorrowFacts, ReadEffect, ReferenceView, TransferEffect};
use declare::define_properties;
pub use in_bound::SliceSelection;
pub use signature::{
    ArgKind, ContractKind, FormError, PropertySpec, bool_arg, find_spec, tag_name_for_kind,
};
pub use slice_offset::SliceResult;
pub use typed::{
    ElementCount, FieldWrapper, PayloadAccess, StoredType, StructField, StructFields, TypedFacts,
};
pub use write_access::WriteAccess;

// Keep declarations in alphabetical order by public tag, including renamed kinds.
define_properties! {
    /// Aliasing hazard originating at `p`. See [live reference conflicts](Alias::check_borrow).
    Alias(p: Target): Hazard;

    /// The address of `p` is a multiple of the alignment of `T`.
    Align(p: Target, T: Ty): Precond;

    /// The pointee's storage [is live](Alive::check) at the point of use.
    /// With a lifetime argument, the source must also [outlive it](Alive::check_lifetime).
    Alive(p: Target): Precond;
    Alive(p: Target, lifetime: Lifetime): Precond;

    /// A [live allocation](Allocated::check) covers the requested elements at `p`. A named allocator can be specified with `allocator = name`.
    Allocated(p: Target): Precond;
    Allocated(p: Target, T: Ty, n: Expr = 1): Precond;
    Allocated(p: Target, T: Ty, n: Expr = 1, allocator: Ident): Precond;

    /// Raw pointer updates are synchronized or atomic.
    AtomicUpdate(T: Ty): Precond;

    /// The type structurally excludes the named types. More than one exclusion is allowed.
    ContainNoType(T: Ty, excluded: Ident, ...): Precond;

    /// A [pointer movement](InBound::check_within) stays within its allocation,
    /// or a slice [index](InBound::check_index) or [range](InBound::check_range) fits.
    InBound(p: Target): Precond;
    InBound(slice: Target, index: Expr): Precond;
    InBound(p: Target, T: Ty, count: Expr = 1): Precond;

    /// The index selects a valid element or range for a slice of this length.
    IndexInBound(index: Target, len: Expr): Postcond;

    /// The two indices select disjoint elements.
    IndicesDisjoint(left: Target, right: Target): Postcond;

    /// Every index selects a valid element or range for this length.
    IndicesInBound(indices: Target, len: Expr): Precond;

    /// The selected elements are initialized and satisfy the type invariant of `T`. See [prefix coverage](Init::check_prefix).
    Init(p: Target): Precond | Hazard | Option;
    Init(p: Target, T: Ty, n: Expr = 1): Precond | Hazard | Option;

    /// The type contains no interior mutability.
    NoInternalMut(T: Ty): Precond;

    /// The address of `p` is nonzero.
    NonNull(p: Target): Precond;

    /// The selected [memory ranges](NonOverlap::elements) or
    /// [index ranges](NonOverlap::index_overlap) are pairwise disjoint.
    NonOverlap(indices: Target): Precond;
    NonOverlap(left: Target, right: Target): Precond;
    NonOverlap(left: Target, right: Target, T: Ty): Precond;
    NonOverlap(left: Target, right: Target, T: Ty, n: Expr): Precond;

    /// The memory is nonvolatile. [The placeholder](NonVolatile::check_nothing) assumes this.
    NonVolatile(p: Target): Precond;
    NonVolatile(p: Target, T: Ty): Precond;
    NonVolatile(p: Target, T: Ty, n: Expr): Precond;

    /// The type has [no internal or trailing padding](NoPadding::check_fields).
    NoPadding(T: Ty): Precond;

    /// The type contains no raw pointers.
    NoRawPtr(T: Ty): Precond;

    /// The address of `p` is zero.
    Null(p: Target): Precond;

    /// The descriptor is open. Nonnegative numbers alone do not establish this.
    Opened(fd: Target): Precond;

    /// The pointee has [no other live owner](Owning::check).
    Owning(p: Target): Precond;
    Owning(p: Target, T: Ty): Precond;
    Owning(p: Target, T: Ty, n: Expr): Precond;

    /// The pointee stays at its address for the required lifetime.
    Pinned(p: Target, lifetime: Lifetime): Precond | Hazard;

    /// The pointer came from [a matching transfer](PtrFrom::check) via `T::into_raw` on this path.
    PtrFrom(p: Target, T: Ty): Precond;

    /// Shared mutations through `&T` are synchronized.
    RefSend(T: Ty): Precond;

    /// The type has the specified [size in bytes](Size::bytes) or the indicated sizedness.
    Size(T: Ty, sizedness: Ident): Precond | Option;
    Size(T: Ty, bytes: Expr): Precond | Option;

    /// The result retains the slice's allocation and starts at its address plus
    /// the selected element offset times the element size (zero for ZSTs).
    /// A single index selects one element. A slice selected by a normalized
    /// range retains its length in elements, including for empty ranges.
    /// [InBound] separately specifies whether the selection is valid.
    SliceOffset(result: Target, slice: Target, index: Target): Postcond;

    /// Each destination-sized chunk of the source is a valid destination value.
    SubsliceTransmute(From: Ty, To: Ty): Precond;

    /// Placeholder for an unresolved contract.
    Unknown as "TobeSpecified": Precond;

    /// The type implements the named trait.
    Trait(T: Ty, bound: Ident): Precond | Option;

    /// Each selected value satisfies the type invariant of `T`. See [type checks](Typed::check).
    Typed(p: Target): Precond;
    Typed(p: Target, T: Ty, n: Expr = 1): Precond;

    /// Interior mutation is exclusive to a unique owner.
    UniInternalMut(T: Ty): Precond;

    /// Execution cannot reach this point.
    Unreachable(): Precond;

    /// The discriminant equals that of the requested variant.
    Unwrap(value: Target, variant: Ident): Precond;

    /// Scan to the first NUL, or check a [bounded string](crate::strings::CStrMode).
    /// With a length, `with_nul` defaults to true.
    ValidCString(p: Target): Precond;
    ValidCString(p: Target, n: Expr): Precond;
    ValidCString(p: Target, n: Expr, with_nul: Bool): Precond;

    /// All supplied [numeric comparisons](crate::numeric::RelOp) hold, for example `ValidNum(i <= n)`.
    ValidNum(condition: Expr, ...): Precond;

    /// The selected bytes form [valid UTF-8](crate::strings::valid_utf8).
    ValidString(p: Target, T: Ty, n: Expr): Precond | Hazard;
    ValidString(p: Target): Precond | Hazard;

    /// Every valid source representation is [valid for the destination](ValidTransmute::check).
    ValidTransmute(From: Ty, To: Ty): Precond;
}
