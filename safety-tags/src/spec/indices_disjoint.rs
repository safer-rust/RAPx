use super::{IndicesDisjoint, NonOverlap};
use crate::formula::Logic;

impl IndicesDisjoint {
    /// Checked when both indices have known range representations.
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
