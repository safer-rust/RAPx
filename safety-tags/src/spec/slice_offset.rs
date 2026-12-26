use super::SliceOffset;
use crate::formula::{Logic, element_address};

/// Both lengths are required for a slice. Missing metadata leaves the check unresolved.
pub enum SliceResult<'a, I> {
    Thin,
    Slice { actual: &'a I, expected: &'a I },
}

impl SliceOffset {
    /// Checked when a normalized index and a common allocation are already known.
    /// Bounds are a separate obligation.
    pub fn check_condition<D: Logic>(
        d: &D,
        result_addr: &D::Int,
        slice_addr: &D::Int,
        start: &D::Int,
        stride: &D::Int,
        shape: SliceResult<'_, D::Int>,
    ) -> D::Bool {
        let (expected, _) = element_address(d, slice_addr, start, stride);
        let address_matches = d.equal(result_addr, &expected);
        match shape {
            SliceResult::Thin => address_matches,
            SliceResult::Slice { actual, expected } => address_matches & d.equal(actual, expected),
        }
    }
}
