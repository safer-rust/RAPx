use super::{InBound, IndexInBound};
use crate::formula::Logic;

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
