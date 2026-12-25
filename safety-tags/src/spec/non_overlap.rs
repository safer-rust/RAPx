use super::NonOverlap;
use crate::formula::{Logic, byte_len};

impl NonOverlap {
    /// Checked when two byte ranges must be disjoint. Empty ranges never overlap.
    pub fn regions<D: Logic>(
        d: &D,
        left: &D::Int,
        left_bytes: &D::Int,
        right: &D::Int,
        right_bytes: &D::Int,
    ) -> D::Bool {
        d.at_most(left_bytes, &d.zero())
            | d.at_most(right_bytes, &d.zero())
            | d.at_most(&d.add(left, left_bytes), right)
            | d.at_most(&d.add(right, right_bytes), left)
    }

    /// Different known root allocations are disjoint. An unknown root or two
    /// views of the same root require a range proof.
    pub fn check_distinct_roots<T: Eq>(left: Option<T>, right: Option<T>) -> bool {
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
            (Some(b), Some(e)) => d.less(left.0, e) & d.less(right.0, b),
            (Some(b), None) => d.less(right.0, b),
            (None, Some(e)) => d.less(left.0, e),
            (None, None) => d.truth(),
        }
    }
}
