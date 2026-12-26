use super::NonOverlap;
use crate::formula::{Logic, byte_len};

impl NonOverlap {
    /// Checked when two byte ranges must be disjoint.
    /// Nonpositive extents are treated as empty and cannot overlap.
    pub fn check_regions<D: Logic>(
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

    /// Checked when distinct allocation roots can establish disjointness.
    /// An unknown root or two views of the same root require a range proof.
    pub fn check_distinct_roots<T: Eq>(left: Option<T>, right: Option<T>) -> bool {
        matches!((left, right), (Some(a), Some(b)) if a != b)
    }

    /// Checked when `NonOverlap(a, b, T, count)` covers the same element count
    /// from both pointers.
    pub fn check_elements<D: Logic>(
        d: &D,
        left: &D::Int,
        right: &D::Int,
        elem_size: &D::Int,
        count: &D::Int,
    ) -> D::Bool {
        let bytes = byte_len(d, count, elem_size);
        Self::check_regions(d, left, &bytes, right, &bytes)
    }

    /// Checked when deciding whether two slice index ranges overlap.
    /// Returns an overlap condition, which callers negate to prove disjointness.
    /// Index ranges follow the slice index contract. An empty index range strictly
    /// inside another range still intersects it for this check. An absent upper
    /// endpoint means that the range extends to the end of the slice.
    pub fn check_index_overlap<D: Logic>(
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
