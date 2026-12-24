//! Built-in safety predicates, their positional arguments and meaning templates.
//! Each declaration groups call forms, verification rules and report notation.
//! `Pinned` and `Opened` require evidence beyond the numeric pointer or descriptor.
//! The VM assumes `NonVolatile` because it does not model volatile access.

use crate::layout::Bits;
use crate::ownership::Ownership;
use crate::predicate::{AddressPredicate, definition};

mod bounds;
pub(crate) mod compound;
mod declare;
mod layout;
mod memory;
mod ownership;
mod render;
mod signature;
mod strings;
mod values;
pub use crate::logic::Contains;
pub use bounds::SliceSelection;
use declare::define_properties;
pub use memory::WriteAccess;
pub use render::render_template;
pub use signature::{
    ArgKind, Binding, ContractKind, FormError, PropertySpec, bool_arg, find_spec, tag_name_for_kind,
};

pub(crate) const DEFAULT_COUNT: u64 = 1;

define_properties! {
    /// The address of `p` is nonzero.
    NonNull(p: Target) -> bool { addr(p) != 0 } => Precond;

    /// The result starts at the selected offset in the slice and preserves the selected length for slice results.
    SliceOffset(result: Target, slice: Target, index: Target)
        // Element counts, including for zero-sized elements. None selects one element.
        fn within(start, len: Option<Int>, limit) -> bool {
            match len {
                Some(n) => 0 <= start && (0 <= n && start + n <= limit),
                None => 0 <= start && start < limit,
            }
        }
        // Slice results require both lengths. Only thin pointers omit metadata.
        fn matches(actual, expected, lengths: Option<(Int, Int)>) -> bool {
            actual == expected && match lengths {
                Some((actual_len, expected_len)) => actual_len == expected_len,
                None => true,
            }
        }
        => Postcond,
        "matches_slice_offset({0}, {1}, {2})";

    /// The address of `p` is zero.
    Null(p: Target) -> bool { addr(p) == 0 } => Precond;

    /// The pointee has [no other live owner](Owning::check).
    Owning(p: Target)
        | (p: Target, T: Ty)
        | (p: Target, T: Ty, n: Expr)
        evidence {
            /// A competing live owner disproves uniqueness. Lack of a recognizable
            /// transfer alone leaves ownership undecided.
            pub fn check(facts: Ownership, competing_owner: bool) -> Option<bool> {
                if competing_owner {
                    return Some(false);
                }
                (facts.declared_owner || facts.trusted_origin()).then_some(true)
            }
        }
        => Precond,
        "!has_other_live_owner({0})";

    /// The pointer came from [a matching transfer](PtrFrom::check) via `T::into_raw` on this path.
    PtrFrom(p: Target, T: Ty)
        evidence {
            /// A matching into_raw transfer establishes origin. Reconstructing an owner
            /// also consumes a share, so a previously exhausted transfer is insufficient.
            pub fn check(shares: Option<usize>, reconstructs_owner: impl FnOnce() -> bool) -> bool {
                shares.is_some_and(|n| n > 0 || !reconstructs_owner())
            }
        }
        => Precond,
        "origin({0}) == {1}::into_raw";

    /// The descriptor is open. Nonnegative numbers alone do not establish this.
    Opened(fd: Target) => Precond,
        "is_open({0})";

    /// Execution cannot reach this point.
    Unreachable() => Precond,
        "false";

    /// The address of `p` is a multiple of the alignment of `T`.
    Align(p: Target, T: Ty) -> bool { addr(p) % align_of(T) == 0 } => Precond;

    /// Each selected value satisfies the type invariant of `T`. See [direct type evidence](Typed::direct).
    Typed(p: Target)
        | (p: Target, T: Ty)
        | (p: Target, T: Ty, n: Expr)
        evidence {
            /// Direct evidence for `Typed(p, T)`. A sequence view checks its element
            /// type. A recorded write applies only at the initialized object's base.
            /// A mismatch here leaves field projections and conversions to the host.
            pub fn direct<T: Eq>(
                stored: T,
                expected: T,
                sequence_element: Option<T>,
                initialized_write: Option<T>,
            ) -> bool {
                stored == expected
                    || sequence_element.as_ref() == Some(&stored)
                    || initialized_write.as_ref() == Some(&expected)
            }

            /// A write to the object base is evidence only for the initialized object
            /// itself. An unknown offset cannot establish a match.
            pub fn written_at_base<T>(
                initialized: bool,
                offset: Option<u64>,
                written: Option<T>,
            ) -> Option<T> {
                if initialized && offset == Some(0) {
                    written
                } else {
                    None
                }
            }
        }
        => Precond,
        "forall i in 0..{2}: type_invariant(mem({0}, i), {1})";

    /// The selected elements are initialized and satisfy the type invariant of `T`. See [prefix coverage](Init::prefix).
    Init(p: Target)
        | (p: Target, T: Ty)
        | (p: Target, T: Ty, n: Expr)
        fn prefix_len(len, count) -> bool { InBound::range(0, count, len) }
        fn established(len, count, prefix: Option<Int>) -> bool {
            Self::prefix_len(len, count) && match prefix {
                Some(initialized) => count <= initialized,
                None => count == 0,
            }
        }
        // A copied byte prefix proves initialization independently of type validity.
        fn copied_bytes(count, bytes, available) -> bool { 0 <= count && bytes <= available }
        // All operands use the same unit. An initialized prefix begins at zero.
        fn prefix(len, index, count) -> bool { Allocated::covers(0, len, index, count) }
        // The host resolves a positive stride and the byte offset modulo that stride.
        fn at_byte(len, offset, count, stride, remainder) -> bool {
            remainder == 0 && Self::prefix(len * stride, offset, count * stride)
        }
        evidence {
            /// A single write into MaybeUninit initializes only the object at offset zero.
            pub fn written_object<T: Eq>(
                offset: Option<u64>, written: Option<T>, expected: Option<T>,
            ) -> bool {
                offset == Some(0) && written.is_some() && written == expected
            }

            /// A whole-allocation flag cannot replace field or MaybeUninit evidence.
            pub fn whole(initialized: bool, maybe_uninit: bool, needs_fields: bool) -> bool {
                initialized && !maybe_uninit && !needs_fields
            }
        }
        => Precond,
        "initialized({0}, {1}, {2}) && Typed({0}, {1}, {2})";

    /// The selected bytes form [valid UTF-8](crate::strings::valid_utf8).
    ValidString(p: Target, T: Ty, n: Expr)
        | (p: Target)
        // A subrange can cut through a multibyte character.
        fn same_range(start, len, base, size) -> bool { start == base && len == size }
        => Precond,
        "valid_utf8({0}, {1}, {2})";

    /// The memory is nonvolatile. RAPx currently assumes this condition.
    NonVolatile(p: Target)
        | (p: Target, T: Ty)
        | (p: Target, T: Ty, n: Expr) => Precond,
        "!volatile({0})";

    /// Every valid source representation is [valid for the destination](ValidTransmute::check).
    ValidTransmute(From: Ty, To: Ty)
        evidence {
            /// Check universal representation compatibility. Equal sizes alone do not
            /// establish validity for a restricted destination.
            pub fn check(
                identical: bool,
                source: (Option<u64>, Bits),
                destination: (Option<u64>, Bits),
            ) -> Option<bool> {
                if identical {
                    return Some(true);
                }
                if source.0? != destination.0? {
                    return Some(false);
                }
                match (source.1, destination.1) {
                    (Bits::Any | Bits::Restricted, Bits::Any) => Some(true),
                    (Bits::Any, Bits::Restricted) => Some(false),
                    _ => None,
                }
            }
        }
        => Precond,
        "size_of({0}) == size_of({1}) && valid_bits({0}) ⊆ valid_bits({1})";

    /// The type implements the named trait.
    Trait(T: Ty, bound: Ident)
        evidence {
            /// Copy must hold for every instantiation. Missing evidence for an
            /// arbitrary named bound is inconclusive.
            pub fn check(
                name: &str,
                copy: impl FnOnce() -> bool,
                sized: impl FnOnce() -> bool,
                declared: impl FnOnce() -> bool,
            ) -> Option<bool> {
                match name {
                    "Sized" => Some(sized()),
                    "Copy" => Some(copy() || declared()),
                    _ => declared().then_some(true),
                }
            }
        }
        => Precond,
        "{0}: {1}";

    /// The type structurally excludes the named types. More than one exclusion is allowed.
    ContainNoType(T: Ty, excluded: Ident) [Binding::RepeatLast]
        evidence {
            pub fn check(found: Contains) -> Option<bool> {
                match found {
                    Contains::Yes => Some(false),
                    Contains::No => Some(true),
                    Contains::Maybe => None,
                }
            }
        }
        => Precond,
        "!contains_type({0}, {1})";

    /// Shared mutations through `&T` are synchronized.
    RefSend(T: Ty)
        evidence {
            pub fn check(unsynchronized: Contains) -> Option<bool> {
                ContainNoType::check(unsynchronized)
            }
        }
        => Precond,
        "synchronized_shared_mutation({0})";

    /// The type contains no raw pointers.
    NoRawPtr(T: Ty)
        evidence {
            pub fn check(raw_pointer: Contains) -> Option<bool> {
                ContainNoType::check(raw_pointer)
            }
        }
        => Precond,
        "!contains_raw_ptr({0})";

    /// The type contains no interior mutability.
    NoInternalMut(T: Ty)
        evidence {
            pub fn check(plain_write: bool, atomic_update: impl FnOnce() -> bool) -> bool {
                !plain_write && !atomic_update()
            }
        }
        => Precond,
        "!interior_mutation({0})";

    /// Interior mutation is exclusive to a unique owner.
    UniInternalMut(T: Ty)
        evidence {
            pub fn check(
                plain_write: bool,
                atomic_update: impl FnOnce() -> bool,
                clonable: impl FnOnce() -> bool,
            ) -> bool {
                !NoInternalMut::check(plain_write, atomic_update) && !clonable()
            }
        }
        => Precond,
        "unique_interior_mutation({0})";

    /// Raw pointer updates are synchronized or atomic.
    AtomicUpdate(T: Ty)
        evidence {
            /// An unrelated atomic operation cannot protect a plain write.
            pub fn check(
                unsynchronized: Contains,
                atomic_update: impl FnOnce() -> bool,
                plain_write: impl FnOnce() -> bool,
            ) -> Option<bool> {
                match unsynchronized {
                    Contains::Yes => Some(atomic_update() && !plain_write()),
                    other => RefSend::check(other),
                }
            }
        }
        => Precond,
        "atomic_or_synchronized_updates({0})";

    /// The type has [no internal or trailing padding](NoPadding::fields).
    NoPadding(T: Ty) => Precond,
        "padding_bytes({0}) == 0";

    /// Scan to the first NUL, or check a [bounded string](crate::strings::CStrMode).
    /// With a length, `with_nul` defaults to true.
    ValidCString(p: Target)
        | (p: Target, n: Expr)
        | (p: Target, n: Expr, with_nul: Bool)
        // A suffix of an exact C string must include its final NUL.
        fn suffix(base, start, end) -> bool { base <= start && start < end }
        fn exact_end(start, n, end) -> bool { start + n == end }
        fn payload_before_nul(start, n, end) -> bool { 0 <= n && start + n < end }
        => Precond,
        "nul_terminated({0})";

    /// The discriminant equals that of the requested variant.
    Unwrap(value: Target, variant: Ident)
        fn matches(actual, expected) -> bool { actual == expected }
        => Precond,
        "variant({0}) == {1}";

    /// The type has the specified [size in bytes](Size::bytes) or the indicated sizedness.
    Size(T: Ty, sizedness: Ident)
        | (T: Ty, bytes: Expr)
        fn bytes(actual, expected) -> bool { actual == expected }
        => Precond,
        "size_of({0}) == {1}";

    /// A [live allocation](Allocated::check) covers the requested elements at `p`. A named allocator can be specified with `allocator = name`.
    Allocated(p: Target)
        | (p: Target, T: Ty)
        | (p: Target, T: Ty, n: Expr)
        | (p: Target, T: Ty, allocator: Ident) [Binding::DefaultCount(DEFAULT_COUNT)]
        | (p: Target, T: Ty, n: Expr, allocator: Ident)
        fn check(p: Ptr, bytes: Expr) -> bool {
            let a = allocation(p);
            alive(a) && (0 <= bytes && InBound::forward(base(a), end(a), addr(p), bytes))
        }
        // A recorded subrange supplies bounds independently of storage lifetime.
        fn covers(base, size, p, bytes) -> bool {
            0 <= bytes && InBound::forward(base, base + size, p, bytes)
        }
        => Precond,
        "allocated({0}, size_of({1}) * {2})";

    /// The index selects a valid element or range for a slice of this length.
    IndexInBound(index: Target, len: Expr) => Precond,
        "index_in_bounds({0}, {1})";

    /// The two indices select disjoint elements.
    IndicesDisjoint(left: Target, right: Target) => Precond,
        "!index_overlap({0}, {1})";

    /// Every index selects a valid element or range for this length.
    IndicesInBound(indices: Target, len: Expr)
        fn prefix(n, capacity) -> bool { InBound::range(0, n, capacity) }
        fn member(index, n) -> bool { 0 <= index && InBound::index(index, n) }
        => Precond,
        "forall i in {0}: index_in_bounds(i, {1})";

    /// A [pointer movement](InBound::within) stays within its allocation,
    /// or a slice [index](InBound::index) or [range](InBound::range) fits.
    InBound(p: Target)
        | (p: Target, T: Ty)
        | (slice: Target, index: Expr) [Binding::SliceIndex]
        | (p: Target, T: Ty, count: Expr)
        // Slice selections have unsigned endpoints. A half-open range may be empty.
        fn index(i, len) -> bool { i < len }
        fn prefix(end, len) -> bool { end <= len }
        fn range(start, end, len) -> bool { start <= end && end <= len }
        fn nonempty_range(start, end, len) -> bool { start < end && end <= len }
        // Direction is resolved by the caller. The limit is the exclusive endpoint.
        fn forward(base, limit, p, extent) -> bool { base <= p && p + extent <= limit }
        fn backward(base, limit, p, extent) -> bool { base <= p - extent && p <= limit }
        => Precond,
        "within_allocation({0}, size_of({1}) * {2})";

    /// The selected [memory ranges](NonOverlap::elements) or
    /// [index ranges](NonOverlap::index_overlap) are pairwise disjoint.
    NonOverlap(indices: Target)
        | (left: Target, right: Target)
        | (left: Target, right: Target, T: Ty)
        | (left: Target, right: Target, T: Ty, n: Expr)
        fn regions(left, left_bytes, right, right_bytes) -> bool {
            left_bytes <= 0 || right_bytes <= 0
                || left + left_bytes <= right || right + right_bytes <= left
        }
        => Precond,
        "disjoint({0})";

    /// All supplied [numeric comparisons](crate::numeric::RelOp) hold, for example `ValidNum(i <= n)`.
    ValidNum(condition: Expr) [Binding::RepeatLast] => Precond,
        "{0}";

    /// Aliasing with another live place or a named second target. See [live reference conflicts](Alias::conflict).
    Alias(p: Target)
        | (left: Target, right: Target)
        evidence {
            /// Alias hazard for two live references. Shared views
            /// coexist. Mixed mutability conflicts under the allocation-level model.
            /// Two unique views require a reborrow or disjoint byte ranges.
            pub fn conflict<A: Eq>(
                root: A,
                live_root: A,
                unique: bool,
                live_unique: bool,
                reborrow: impl FnOnce() -> bool,
                overlaps: impl FnOnce() -> Option<bool>,
            ) -> Option<bool> {
                if root != live_root {
                    return Some(false);
                }
                match (unique, live_unique) {
                    (false, false) => Some(false),
                    (true, true) if reborrow() => Some(false),
                    (true, true) => overlaps(),
                    _ => Some(true),
                }
            }
        }
        => Hazard,
        "aliases({0}, {1})";

    /// The pointee [outlives the specified lifetime](Alive::covers).
    Alive(p: Target)
        | (p: Target, lifetime: Lifetime)
        evidence {
            /// A source outlives itself and a static source outlives every region.
            /// The host resolves other relations from the signature's lifetime bounds.
            pub fn outlives<R: Eq>(
                source: R,
                required: R,
                static_region: R,
                declared: impl FnOnce() -> bool,
            ) -> bool {
                source == required || source == static_region || (required != static_region && declared())
            }

            /// Check a live pointer against an optional lifetime requirement. A live
            /// allocation alone supplies no proof of an explicit lifetime.
            pub fn covers<R>(
                source: Option<R>,
                required: Option<R>,
                covers: impl FnOnce(R, R) -> bool,
            ) -> Option<bool> {
                match required {
                    None => Some(true),
                    Some(required) => source.map(|source| covers(source, required)),
                }
            }

            /// A local owner disproves a static lifetime. Its absence alone
            /// does not establish that a heap allocation is static.
            pub fn static_heap(owned_here: bool) -> Option<bool> {
                owned_here.then_some(false)
            }

            /// An external allocation can be backed by a live reference or owner.
            /// Without an identifiable origin there is no liveness verdict.
            pub fn external(
                live_reference: bool,
                live_owner: bool,
                known_origin: impl FnOnce() -> bool,
            ) -> Option<bool> {
                if live_reference || live_owner {
                    Some(true)
                } else {
                    known_origin().then_some(false)
                }
            }
        }
        => Precond,
        "outlives({0}, {1})";

    /// The pointee stays at its address for the required lifetime.
    Pinned(p: Target, lifetime: Lifetime)
        evidence {
            /// A null pointer has no pointee. A non-null address alone gives no
            /// evidence that the pointee stays in place for the required lifetime.
            pub fn check(null: bool, stable_for_lifetime: Option<bool>) -> Option<bool> {
                if null {
                    Some(false)
                } else {
                    stable_for_lifetime
                }
            }
        }
        => Precond,
        "pinned({0}, {1})";

    /// Each destination-sized chunk of the source is a valid destination value.
    SubsliceTransmute(From: Ty, To: Ty) [Binding::SliceElement]
        evidence {
            /// A matching allocation contract authorizes this destination. Otherwise
            /// preserve element identity or require nonzero layouts and unrestricted bits.
            pub fn check<T: Eq>(
                source: Option<T>,
                destination: Option<T>,
                licensed: Option<T>,
                simd_lane: impl FnOnce(&T, &T) -> bool,
                unrestricted: impl FnOnce(&T) -> bool,
                size: impl Fn(&T) -> Option<u64>,
            ) -> Option<bool> {
                let Some(dst) = destination else {
                    return Some(false);
                };
                if licensed.as_ref() == Some(&dst) {
                    return Some(true);
                }
                let Some(src) = source else {
                    return Some(false);
                };
                if src == dst || simd_lane(&src, &dst) {
                    return Some(true);
                }
                if !unrestricted(&dst) {
                    return Some(false);
                }
                let widths = (size(&src)?, size(&dst)?);
                Some(widths.0 != 0 && widths.1 != 0)
            }
        }
        => Precond,
        "forall w in windows(bytes([{0}]), size_of({1})): valid_bits(w, {1})";

    /// Placeholder for an unresolved contract.
    Unknown as "TobeSpecified" => Precond,
        "unresolved";
}
