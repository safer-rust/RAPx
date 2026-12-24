use super::{InBound, IndexInBound, IndicesDisjoint, IndicesInBound, NonOverlap, SliceOffset};
use crate::formula::{Logic, byte_len};

/// A resolved slice index. Bounds are unsigned and ends are exclusive.
/// An omitted end denotes the slice length, including for a full slice.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SliceSelection<I> {
    Element(I),
    Range { start: I, end: Option<I> },
}

impl InBound {
    /// Shared by callers proving an access and callees assuming its contract.
    pub fn slice<D: Logic>(d: &D, selection: &SliceSelection<D::Int>, len: &D::Int) -> D::Bool {
        match selection {
            SliceSelection::Element(i) => Self::index(d, i, len),
            SliceSelection::Range {
                start,
                end: Some(end),
            } => Self::range(d, start, end, len),
            SliceSelection::Range { start, end: None } => Self::prefix(d, start, len),
        }
    }

    /// `InBound(slice, index)` for one usize index.
    pub fn index<D: Logic>(d: &D, index: &D::Int, len: &D::Int) -> D::Bool {
        d.less(index, len)
    }

    /// `InBound(slice, start..end)` permits an empty range at the end.
    pub fn range<D: Logic>(d: &D, start: &D::Int, end: &D::Int, len: &D::Int) -> D::Bool {
        d.at_most(start, end) & Self::prefix(d, end, len)
    }

    /// A range with an implicit start, or an access beginning at a field base.
    pub fn prefix<D: Logic>(d: &D, end: &D::Int, len: &D::Int) -> D::Bool {
        d.at_most(end, len)
    }

    /// Inclusive ranges and single elements normalized to nonempty half-open spans.
    pub fn nonempty_range<D: Logic>(d: &D, start: &D::Int, end: &D::Int, len: &D::Int) -> D::Bool {
        d.less(start, end) & Self::prefix(d, end, len)
    }

    /// The full interval traversed by a pointer must fit inside [base, base + size].
    /// The caller resolves the direction and the extent in bytes or elements.
    pub fn within<D: Logic>(
        d: &D,
        base: &D::Int,
        size: &D::Int,
        pointer: &D::Int,
        extent: &D::Int,
        backward: bool,
    ) -> D::Bool {
        let limit = d.add(base, size);
        if backward {
            d.at_most(base, &d.sub(pointer, extent)) & d.at_most(pointer, &limit)
        } else {
            d.at_most(base, pointer) & d.at_most(&d.add(pointer, extent), &limit)
        }
    }
}

impl SliceOffset {
    /// Constrain abstract selections in elements, including zero-sized elements.
    pub fn within<D: Logic>(
        d: &D,
        start: &D::Int,
        len: Option<&D::Int>,
        limit: &D::Int,
    ) -> D::Bool {
        let zero = d.zero();
        d.at_most(&zero, start)
            & match len {
                Some(n) => d.at_most(&zero, n) & d.at_most(&d.add(start, n), limit),
                None => d.less(start, limit),
            }
    }
    /// Slice results must preserve metadata as well as the selected address.
    pub fn matches<D: Logic>(
        d: &D,
        actual: &D::Int,
        expected: &D::Int,
        lengths: Option<(&D::Int, &D::Int)>,
    ) -> D::Bool {
        d.equal(actual, expected) & lengths.map_or_else(|| d.truth(), |(a, b)| d.equal(a, b))
    }
}

impl IndexInBound {
    /// Exclusive ranges may be empty. A scalar or inclusive selection must advance.
    pub fn range<D: Logic>(
        d: &D,
        start: &D::Int,
        end: &D::Int,
        len: &D::Int,
        allow_empty: bool,
    ) -> D::Bool {
        if allow_empty {
            InBound::range(d, start, end, len)
        } else {
            InBound::nonempty_range(d, start, end, len)
        }
    }
}

impl IndicesDisjoint {
    pub fn ranges<D: Logic>(
        d: &D,
        left: (&D::Int, Option<&D::Int>),
        right: (&D::Int, Option<&D::Int>),
    ) -> D::Bool
    where
        D::Bool: std::ops::Not<Output = D::Bool>,
    {
        !NonOverlap::index_overlap(d, left, right)
    }
    /// Opaque indices must exclude overlap in both orientations.
    pub fn opaque<B: std::ops::BitOr<Output = B> + std::ops::Not<Output = B>>(
        forward: B,
        reverse: B,
    ) -> B {
        !(forward | reverse)
    }
}

impl IndicesInBound {
    /// The host expands or quantifies the element checks over this prefix.
    pub fn prefix<D: Logic>(d: &D, n: &D::Int, capacity: &D::Int) -> D::Bool {
        d.at_most(&d.zero(), n) & d.at_most(n, capacity)
    }
    pub fn member<D: Logic>(d: &D, index: &D::Int, n: &D::Int) -> D::Bool {
        d.at_most(&d.zero(), index) & d.less(index, n)
    }
}

impl NonOverlap {
    /// Different known root allocations are disjoint. An unknown root or two
    /// views of the same root require a range proof.
    pub fn distinct_roots<T: Eq>(left: Option<T>, right: Option<T>) -> bool {
        matches!((left, right), (Some(a), Some(b)) if a != b)
    }

    /// `NonOverlap` for two memory regions. Empty and adjacent regions are disjoint.
    pub fn regions<D: Logic>(
        d: &D,
        left: &D::Int,
        left_bytes: &D::Int,
        right: &D::Int,
        right_bytes: &D::Int,
    ) -> D::Bool {
        let zero = d.zero();
        d.at_most(left_bytes, &zero)
            | d.at_most(right_bytes, &zero)
            | d.at_most(&d.add(left, left_bytes), right)
            | d.at_most(&d.add(right, right_bytes), left)
    }

    /// `NonOverlap(a, b, T, count)` uses the same extent for both pointers.
    pub fn elements<D: Logic>(
        d: &D,
        left: &D::Int,
        right: &D::Int,
        elem_size: &D::Int,
        count: &D::Int,
    ) -> D::Bool {
        let bytes = byte_len(d, count, elem_size);
        Self::regions(d, left, &bytes, right, &bytes)
    }

    /// Index ranges follow the slice index contract. An empty index range strictly
    /// inside another range still intersects it for this check. An absent upper
    /// endpoint means that the range extends to the end of the slice.
    pub fn index_overlap<D: Logic>(
        d: &D,
        left: (&D::Int, Option<&D::Int>),
        right: (&D::Int, Option<&D::Int>),
    ) -> D::Bool {
        match (left.1, right.1) {
            (Some(b), Some(e)) => d.less(left.0, e) & d.less(right.0, b),
            (Some(b), None) => d.less(right.0, b),
            (None, Some(e)) => d.less(left.0, e),
            (None, None) => d.truth(),
        }
    }
}
