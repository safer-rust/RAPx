use super::{InBound, IndicesInBound};
use crate::formula::Logic;

impl IndicesInBound {
    /// Checked when selecting a prefix of the index array.
    pub fn prefix<D: Logic>(d: &D, n: &D::Int, capacity: &D::Int) -> D::Bool {
        InBound::range(d, &d.zero(), n, capacity)
    }

    /// Checked for each index in the selected prefix against the target length.
    pub fn member<D: Logic>(d: &D, index: &D::Int, n: &D::Int) -> D::Bool {
        d.at_most(&d.zero(), index) & InBound::index(d, index, n)
    }
}
