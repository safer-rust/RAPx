use super::{CheckHost, SliceOffset, SliceOffsetArgs};
use crate::formula::{Logic, element_address};

/// Both lengths are required for a slice. Missing metadata leaves the check unresolved.
pub enum SliceShape<I> {
    Thin,
    Slice { actual: I, expected: I },
}

pub type SliceResult<'a, I> = SliceShape<&'a I>;

/// Resolve only when the result and slice share an allocation.
pub struct SliceOffsetEvidence<I> {
    pub result_addr: I,
    pub slice_addr: I,
    pub start: I,
    pub stride: I,
    pub shape: SliceShape<I>,
}

impl SliceOffset {
    /// Checked when the index is normalized and the result shape is known.
    pub fn check_with<L: Logic, T, D, R, H: CheckHost<T, D, R, L::Int>>(
        logic: &L,
        host: &H,
        args: &SliceOffsetArgs<'_, T, D, R>,
    ) -> Option<L::Bool> {
        let evidence = host.resolve_slice_offset(args)?;
        let shape = match &evidence.shape {
            SliceShape::Thin => SliceResult::Thin,
            SliceShape::Slice { actual, expected } => SliceResult::Slice { actual, expected },
        };
        Some(Self::check_condition(
            logic,
            &evidence.result_addr,
            &evidence.slice_addr,
            &evidence.start,
            &evidence.stride,
            shape,
        ))
    }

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
