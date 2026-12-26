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

/// Resolved operands in declaration order. The comparison operators come from the IR.
pub struct ValidNumEvidence<I> {
    pub operands: Vec<ComparisonOperands<I>>,
}

pub struct ComparisonOperands<I> {
    pub lhs: I,
    pub rhs: I,
    /// True when the host supplied a slice range's exclusive end as the left operand.
    pub exclusive_end: bool,
}

impl ValidNum {
    pub fn check_with<L: Logic, T, D, R, H: super::CheckHost<T, D, R, L::Int>>(
        logic: &L,
        host: &H,
        args: &super::ValidNumArgs<'_, T, D, R>,
    ) -> Option<L::Bool>
    where
        L::Bool: std::ops::Not<Output = L::Bool>,
    {
        let evidence = host.resolve_valid_num(args)?;
        if evidence.operands.len() != args.condition.len() {
            return None;
        }
        Self::all(
            args.condition
                .iter()
                .zip(evidence.operands)
                .map(|(predicate, operands)| {
                    predicate.op.for_lhs(operands.exclusive_end).compare(
                        &operands.lhs,
                        &operands.rhs,
                        |a, b| logic.equal(a, b),
                        |a, b| logic.less(a, b),
                        |a, b| logic.at_most(a, b),
                    )
                }),
        )
    }
}
