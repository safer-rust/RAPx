use super::{IndicesDisjoint, NonOverlap};
use crate::formula::Logic;

impl IndicesDisjoint {
    /// Checked when both indices have known range representations.
    pub fn check_ranges<D: Logic>(
        d: &D,
        left: (&D::Int, Option<&D::Int>),
        right: (&D::Int, Option<&D::Int>),
    ) -> D::Bool
    where
        D::Bool: std::ops::Not<Output = D::Bool>,
    {
        !NonOverlap::check_index_overlap(d, left, right)
    }
    /// Checked when opaque indices may overlap in either orientation.
    /// Both orientations must exclude overlap.
    pub fn check_opaque<B: std::ops::BitOr<Output = B> + std::ops::Not<Output = B>>(
        overlap_forward: B,
        overlap_reverse: B,
    ) -> B {
        !(overlap_forward | overlap_reverse)
    }
}
