use super::{CheckHost, InBound, IndicesInBound, IndicesInBoundArgs, SliceSelection};
use crate::formula::Logic;

/// All selections in the declared array and the length of the indexed slice.
pub struct IndicesInBoundEvidence<I> {
    pub selections: Vec<SliceSelection<I>>,
    pub len: I,
}

impl IndicesInBound {
    /// Checked when every selection can be enumerated. A partial list is insufficient.
    pub fn check_with<L: Logic, T, D, R, H: CheckHost<T, D, R, L::Int>>(
        logic: &L,
        host: &H,
        args: &IndicesInBoundArgs<'_, T, D, R>,
    ) -> Option<L::Bool> {
        let evidence = host.resolve_indices_in_bound(args)?;
        Some(
            evidence
                .selections
                .iter()
                .fold(logic.truth(), |all, selection| {
                    all & InBound::check_slice(logic, selection, &evidence.len)
                }),
        )
    }

    /// Checked when selecting a prefix of the index array.
    pub fn check_prefix<D: Logic>(d: &D, n: &D::Int, capacity: &D::Int) -> D::Bool {
        InBound::check_range(d, &d.zero(), n, capacity)
    }

    /// Checked when validating each index in the selected prefix against the target length.
    pub fn check_member<D: Logic>(d: &D, index: &D::Int, n: &D::Int) -> D::Bool {
        d.at_most(&d.zero(), index) & InBound::check_index(d, index, n)
    }
}
