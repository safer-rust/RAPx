use super::ValidNum;
use crate::formula::Logic;

impl ValidNum {
    /// Checked when reducing a SIMD mask. Each lane must be zero or all ones.
    /// The host supplies the all-ones value for the lane width and signedness.
    pub fn mask_lane<D: Logic>(d: &D, lane: &D::Int, all_ones: &D::Int) -> D::Bool {
        d.equal(lane, &d.zero()) | d.equal(lane, all_ones)
    }

    /// Every comparison must hold. Empty lists are invalid contracts.
    pub fn all<B: std::ops::BitAnd<Output = B>>(terms: impl IntoIterator<Item = B>) -> Option<B> {
        terms.into_iter().reduce(|a, b| a & b)
    }
}
