use super::SliceOffset;
use crate::formula::Logic;

impl SliceOffset {
    /// Offsets and counts use elements, even for ZSTs. None selects one element.
    pub fn within<D: Logic>(
        d: &D,
        offset: &D::Int,
        count: Option<&D::Int>,
        slice_len: &D::Int,
    ) -> D::Bool {
        match count {
            Some(n) => {
                d.at_most(&d.zero(), offset)
                    & (d.at_most(&d.zero(), n) & d.at_most(&d.add(offset, n), slice_len))
            }
            None => d.at_most(&d.zero(), offset) & d.less(offset, slice_len),
        }
    }

    /// Slice results require both lengths. Only thin pointers omit metadata.
    pub fn matches<D: Logic>(
        d: &D,
        actual: &D::Int,
        expected: &D::Int,
        lengths: Option<(&D::Int, &D::Int)>,
    ) -> D::Bool {
        d.equal(actual, expected)
            & match lengths {
                Some((actual_len, expected_len)) => d.equal(actual_len, expected_len),
                None => d.truth(),
            }
    }
}
