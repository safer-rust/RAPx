use super::{CheckHost, InBound, InBoundArgs};
use crate::formula::Logic;

/// A resolved slice index. Bounds are unsigned and ends are exclusive.
/// An omitted end denotes the slice length, including for a full slice.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SliceSelection<I> {
    Element(I),
    Range { start: I, end: Option<I> },
}

/// Resolved region required by a pointer `InBound` contract.
pub struct InBoundPointerEvidence<I> {
    pub base: I,
    pub size: I,
    pub pointer: I,
    pub extent: I,
    pub backward: bool,
}

/// Resolved selection required by a slice `InBound` contract.
pub struct InBoundSliceEvidence<I> {
    pub selection: SliceSelection<I>,
    pub len: I,
}

/// Typed pointer access uses the same resolved region as a pointer access.
pub type InBoundTypedPointerEvidence<I> = InBoundPointerEvidence<I>;

impl InBound {
    /// Checked when a host resolves the declared pointer or slice operands.
    pub fn check_with<L: Logic, T, D, R, H: CheckHost<T, D, R, L::Int>>(
        logic: &L,
        host: &H,
        args: &InBoundArgs<'_, T, D, R>,
    ) -> Option<L::Bool> {
        Some(match args {
            InBoundArgs::Pointer { .. } => {
                let InBoundPointerEvidence {
                    base,
                    size,
                    pointer,
                    extent,
                    backward,
                } = host.resolve_in_bound_pointer(args)?;
                Self::check_within(logic, &base, &size, &pointer, &extent, backward)
            }
            InBoundArgs::Slice { .. } => {
                let InBoundSliceEvidence { selection, len } = host.resolve_in_bound_slice(args)?;
                Self::check_slice(logic, &selection, &len)
            }
            InBoundArgs::TypedPointer { .. } => {
                let InBoundTypedPointerEvidence {
                    base,
                    size,
                    pointer,
                    extent,
                    backward,
                } = host.resolve_in_bound_typed_pointer(args)?;
                Self::check_within(logic, &base, &size, &pointer, &extent, backward)
            }
        })
    }

    /// Checked when selecting one element from a slice or index array.
    /// Slice indices are unsigned.
    pub fn check_index<D: Logic>(d: &D, i: &D::Int, len: &D::Int) -> D::Bool {
        d.less(i, len)
    }

    /// Checked when a slice access specifies a symbolic start and optional count.
    /// The span is measured in elements, even for ZSTs.
    /// Unlike unsigned indices, these terms need explicit lower bounds.
    /// A missing count selects one element. A zero count permits the end.
    pub fn check_slice_span<D: Logic>(
        d: &D,
        start: &D::Int,
        count: Option<&D::Int>,
        len: &D::Int,
    ) -> D::Bool {
        d.at_most(&d.zero(), start)
            & match count {
                Some(n) => Self::check_range(d, start, &d.add(start, n), len),
                None => Self::check_index(d, start, len),
            }
    }

    /// Checked when an exclusive slice end or byte extent may equal its limit.
    pub fn check_prefix<D: Logic>(d: &D, end: &D::Int, len: &D::Int) -> D::Bool {
        d.at_most(end, len)
    }

    /// Checked when selecting a half-open range that may be empty.
    pub fn check_range<D: Logic>(d: &D, start: &D::Int, end: &D::Int, len: &D::Int) -> D::Bool {
        d.at_most(start, end) & Self::check_prefix(d, end, len)
    }

    /// Checked when a scalar or inclusive selection must advance past its start.
    pub fn check_nonempty_range<D: Logic>(
        d: &D,
        start: &D::Int,
        end: &D::Int,
        len: &D::Int,
    ) -> D::Bool {
        d.less(start, end) & Self::check_prefix(d, end, len)
    }

    /// Checked when a forward pointer access must fit inside an allocation.
    /// The limit is the exclusive allocation endpoint.
    pub fn check_forward<D: Logic>(
        d: &D,
        base: &D::Int,
        limit: &D::Int,
        p: &D::Int,
        extent: &D::Int,
    ) -> D::Bool {
        d.at_most(base, p) & d.at_most(&d.add(p, extent), limit)
    }

    /// Checked when a backward pointer access must stay above the allocation base.
    pub fn check_backward<D: Logic>(
        d: &D,
        base: &D::Int,
        limit: &D::Int,
        p: &D::Int,
        extent: &D::Int,
    ) -> D::Bool {
        d.at_most(base, &d.sub(p, extent)) & d.at_most(p, limit)
    }

    /// Checked when proving a slice access or assuming its contract in a callee.
    pub fn check_slice<D: Logic>(
        d: &D,
        selection: &SliceSelection<D::Int>,
        len: &D::Int,
    ) -> D::Bool {
        match selection {
            SliceSelection::Element(i) => Self::check_index(d, i, len),
            SliceSelection::Range {
                start,
                end: Some(end),
            } => Self::check_range(d, start, end, len),
            SliceSelection::Range { start, end: None } => Self::check_prefix(d, start, len),
        }
    }

    /// Checked when a pointer offset into a known-size region covers an extent.
    /// The full interval must fit inside [base, base + size].
    /// The caller resolves the direction and the extent in bytes or elements.
    pub fn check_within<D: Logic>(
        d: &D,
        base: &D::Int,
        size: &D::Int,
        pointer: &D::Int,
        extent: &D::Int,
        backward: bool,
    ) -> D::Bool {
        Self::check_between(d, base, &d.add(base, size), pointer, extent, backward)
    }

    /// Checked when a pointer movement has a resolved allocation base and end.
    /// This constructs the spatial condition without checking allocation lifetime.
    pub fn check_between<D: Logic>(
        d: &D,
        base: &D::Int,
        end: &D::Int,
        pointer: &D::Int,
        extent: &D::Int,
        backward: bool,
    ) -> D::Bool {
        if backward {
            Self::check_backward(d, base, end, pointer, extent)
        } else {
            Self::check_forward(d, base, end, pointer, extent)
        }
    }
}
