use super::{CheckHost, InBound, IndexInBound, IndexInBoundArgs};
use crate::formula::Logic;

/// Slice selection facts resolved by a host from `IndexInBound` operands.
pub enum IndexInBoundEvidence<I> {
    Element {
        index: I,
        len: I,
    },
    Range {
        start: I,
        end: I,
        len: I,
        allow_empty: bool,
    },
}

impl IndexInBound {
    /// Checked when a host resolves a declared index and length to a selection.
    pub fn check_with<L: Logic, T, D, R, H: CheckHost<T, D, R, L::Int>>(
        logic: &L,
        host: &H,
        args: &IndexInBoundArgs<'_, T, D, R>,
    ) -> Option<L::Bool> {
        Some(match host.resolve_index_in_bound(args)? {
            IndexInBoundEvidence::Element { index, len } => {
                InBound::check_index(logic, &index, &len)
            }
            IndexInBoundEvidence::Range {
                start,
                end,
                len,
                allow_empty,
            } => Self::check_range(logic, &start, &end, &len, allow_empty),
        })
    }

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
