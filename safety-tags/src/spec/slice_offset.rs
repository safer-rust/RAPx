use super::SliceOffset;
use crate::formula::{MemoryLogic, element_address};

/// Both lengths are required for a slice. Missing metadata leaves the check unresolved.
pub enum SliceResult<'a, I> {
    Thin,
    Slice { actual: &'a I, expected: &'a I },
}

impl SliceOffset {
    /// The index has already been normalized. Bounds are a separate obligation.
    /// Without evidence of a common allocation the address comparison is inconclusive.
    pub fn check_condition<D: MemoryLogic>(
        d: &D,
        result: &D::Ptr,
        slice: &D::Ptr,
        start: &D::Int,
        stride: &D::Int,
        shape: SliceResult<'_, D::Int>,
    ) -> Option<D::Bool>
    where
        D::Allocation: PartialEq,
    {
        if d.allocation(result)? != d.allocation(slice)? {
            return None;
        }
        let (expected, _) = element_address(d, d.addr(slice), start, stride);
        let address_matches = d.equal(d.addr(result), &expected);
        Some(match shape {
            SliceResult::Thin => address_matches,
            SliceResult::Slice { actual, expected } => address_matches & d.equal(actual, expected),
        })
    }
}
