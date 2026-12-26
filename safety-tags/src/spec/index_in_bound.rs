use super::{InBound, IndexInBound};
use crate::formula::Logic;

impl IndexInBound {
    /// Checked when a normalized range index selects elements from a slice.
    /// Exclusive ranges may be empty. A scalar or inclusive selection must advance.
    pub fn check_range<D: Logic>(
        d: &D,
        start: &D::Int,
        end: &D::Int,
        len: &D::Int,
        allow_empty: bool,
    ) -> D::Bool {
        if allow_empty {
            InBound::check_range(d, start, end, len)
        } else {
            InBound::check_nonempty_range(d, start, end, len)
        }
    }
}
