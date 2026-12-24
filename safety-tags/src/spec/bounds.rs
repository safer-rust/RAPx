use super::{InBound, IndexInBound, IndicesDisjoint, NonOverlap};
use crate::formula::{Logic, MemoryLogic, byte_len};
use safety_tags_macros::formula;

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
        Self::between(d, base, &d.add(base, size), pointer, extent, backward)
    }

    /// Spatial check only. A missing endpoint requires independent range evidence.
    pub fn movement<D: MemoryLogic>(
        d: &D,
        p: &D::Ptr,
        extent: &D::Int,
        backward: bool,
    ) -> Option<D::Bool> {
        let a = d.allocation(p)?;
        Some(Self::between(
            d,
            d.base(a),
            &d.end(a)?,
            d.addr(p),
            extent,
            backward,
        ))
    }

    fn between<D: Logic>(
        d: &D,
        base: &D::Int,
        end: &D::Int,
        pointer: &D::Int,
        extent: &D::Int,
        backward: bool,
    ) -> D::Bool {
        if backward {
            Self::backward(d, base, end, pointer, extent)
        } else {
            Self::forward(d, base, end, pointer, extent)
        }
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

impl NonOverlap {
    /// Different known root allocations are disjoint. An unknown root or two
    /// views of the same root require a range proof.
    pub fn distinct_roots<T: Eq>(left: Option<T>, right: Option<T>) -> bool {
        matches!((left, right), (Some(a), Some(b)) if a != b)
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
            (Some(b), Some(e)) => formula!(d, left.0 < e && right.0 < b),
            (Some(b), None) => formula!(d, right.0 < b),
            (None, Some(e)) => formula!(d, left.0 < e),
            (None, None) => d.truth(),
        }
    }
}
