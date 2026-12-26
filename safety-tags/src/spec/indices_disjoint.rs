use super::{CheckHost, IndicesDisjoint, IndicesDisjointArgs, NonOverlap};
use crate::formula::Logic;

/// Normalized unsigned index range. An absent end extends to the slice end.
pub struct IndexRange<I> {
    pub start: I,
    pub end: Option<I>,
}

impl<I> IndexRange<I> {
    pub(crate) fn endpoints(&self) -> (&I, Option<&I>) {
        (&self.start, self.end.as_ref())
    }
}

pub struct IndicesDisjointEvidence<I> {
    pub left: IndexRange<I>,
    pub right: IndexRange<I>,
}

impl IndicesDisjoint {
    /// Checked when both operands resolve to ranges in the same index domain.
    pub fn check_with<L: Logic, T, D, R, H: CheckHost<T, D, R, L::Int>>(
        logic: &L,
        host: &H,
        args: &IndicesDisjointArgs<'_, T, D, R>,
    ) -> Option<L::Bool>
    where
        L::Bool: std::ops::Not<Output = L::Bool>,
    {
        let evidence = host.resolve_indices_disjoint(args)?;
        Some(Self::check_ranges(
            logic,
            evidence.left.endpoints(),
            evidence.right.endpoints(),
        ))
    }

    /// Checked when both indices have known range representations.
    pub fn check_ranges<D: Logic>(
        d: &D,
        left: (&D::Int, Option<&D::Int>),
        right: (&D::Int, Option<&D::Int>),
    ) -> D::Bool
    where
        D::Bool: std::ops::Not<Output = D::Bool>,
    {
        !NonOverlap::check_index_overlap(d, left, right)
    }
    /// Checked when opaque indices may overlap in either orientation.
    /// Both orientations must exclude overlap.
    pub fn check_opaque<B: std::ops::BitOr<Output = B> + std::ops::Not<Output = B>>(
        overlap_forward: B,
        overlap_reverse: B,
    ) -> B {
        !(overlap_forward | overlap_reverse)
    }
}
