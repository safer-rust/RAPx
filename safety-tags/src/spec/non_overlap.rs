use super::{CheckHost, IndexRange, IndicesDisjoint, NonOverlap, NonOverlapArgs};
use crate::formula::{Logic, byte_len};
use crate::ir::{ContractExpr, PropertyArg};

/// Complete collection of normalized indices or reference byte ranges.
pub enum NonOverlapIndicesEvidence<I> {
    Indices(Vec<IndexRange<I>>),
    References(Vec<(I, I)>),
}

pub struct NonOverlapPointersEvidence<I> {
    pub left: I,
    pub right: I,
    pub elem_size: I,
}

pub type NonOverlapTypedPointersEvidence<I> = NonOverlapPointersEvidence<I>;

pub struct NonOverlapElementsEvidence<I> {
    pub left: I,
    pub right: I,
    pub elem_size: I,
    pub count: I,
}

pub struct PointerOperands<'a, T, D, R> {
    pub left: &'a PropertyArg<T, D, R>,
    pub right: &'a PropertyArg<T, D, R>,
    pub ty: Option<T>,
    pub count: Option<&'a ContractExpr<T, D>>,
}

impl<'a, T, D, R> NonOverlapArgs<'a, T, D, R> {
    /// Common operands of the pointer forms. An omitted count means one element.
    pub fn pointers(self) -> Option<PointerOperands<'a, T, D, R>> {
        let (left, right, ty, count) = match self {
            Self::Indices { .. } => return None,
            Self::Pointers { left, right, .. } => (left, right, None, None),
            Self::TypedPointers { left, right, t, .. } => (left, right, Some(t), None),
            Self::Elements {
                left, right, t, n, ..
            } => (left, right, Some(t), Some(n)),
        };
        Some(PointerOperands {
            left,
            right,
            ty,
            count,
        })
    }
}

fn pairwise<L: Logic, A>(logic: &L, values: &[A], check: impl Fn(&A, &A) -> L::Bool) -> L::Bool {
    let mut all = logic.truth();
    for (i, left) in values.iter().enumerate() {
        for right in &values[i + 1..] {
            all = all & check(left, right);
        }
    }
    all
}

impl NonOverlap {
    /// Checked when the host resolves all members or both pointer extents.
    pub fn check_with<L: Logic, T, D, R, H: CheckHost<T, D, R, L::Int>>(
        logic: &L,
        host: &H,
        args: &NonOverlapArgs<'_, T, D, R>,
    ) -> Option<L::Bool>
    where
        L::Bool: std::ops::Not<Output = L::Bool>,
    {
        let pair = match args {
            NonOverlapArgs::Indices { .. } => {
                return Some(match host.resolve_non_overlap_indices(args)? {
                    NonOverlapIndicesEvidence::Indices(values) => {
                        pairwise(logic, &values, |a, b| {
                            IndicesDisjoint::check_ranges(logic, a.endpoints(), b.endpoints())
                        })
                    }
                    NonOverlapIndicesEvidence::References(values) => {
                        pairwise(logic, &values, |a, b| {
                            Self::check_regions(logic, &a.0, &a.1, &b.0, &b.1)
                        })
                    }
                });
            }
            NonOverlapArgs::Pointers { .. } => host.resolve_non_overlap_pointers(args)?,
            NonOverlapArgs::TypedPointers { .. } => {
                host.resolve_non_overlap_typed_pointers(args)?
            }
            NonOverlapArgs::Elements { .. } => {
                let evidence = host.resolve_non_overlap_elements(args)?;
                return Some(Self::check_elements(
                    logic,
                    &evidence.left,
                    &evidence.right,
                    &evidence.elem_size,
                    &evidence.count,
                ));
            }
        };
        Some(Self::check_regions(
            logic,
            &pair.left,
            &pair.elem_size,
            &pair.right,
            &pair.elem_size,
        ))
    }

    /// Checked when two byte ranges must be disjoint.
    /// Nonpositive extents are treated as empty and cannot overlap.
    pub fn check_regions<D: Logic>(
        d: &D,
        left: &D::Int,
        left_bytes: &D::Int,
        right: &D::Int,
        right_bytes: &D::Int,
    ) -> D::Bool {
        d.at_most(left_bytes, &d.zero())
            | d.at_most(right_bytes, &d.zero())
            | d.at_most(&d.add(left, left_bytes), right)
            | d.at_most(&d.add(right, right_bytes), left)
    }

    /// Checked when distinct allocation roots can establish disjointness.
    /// An unknown root or two views of the same root require a range proof.
    pub fn check_distinct_roots<T: Eq>(left: Option<T>, right: Option<T>) -> bool {
        matches!((left, right), (Some(a), Some(b)) if a != b)
    }

    /// Checked when `NonOverlap(a, b, T, count)` covers the same element count
    /// from both pointers.
    pub fn check_elements<D: Logic>(
        d: &D,
        left: &D::Int,
        right: &D::Int,
        elem_size: &D::Int,
        count: &D::Int,
    ) -> D::Bool {
        let bytes = byte_len(d, count, elem_size);
        Self::check_regions(d, left, &bytes, right, &bytes)
    }

    /// Checked when deciding whether two slice index ranges overlap.
    /// Returns an overlap condition, which callers negate to prove disjointness.
    /// Index ranges follow the slice index contract. An empty index range strictly
    /// inside another range still intersects it for this check. An absent upper
    /// endpoint means that the range extends to the end of the slice.
    pub fn check_index_overlap<D: Logic>(
        d: &D,
        left: (&D::Int, Option<&D::Int>),
        right: (&D::Int, Option<&D::Int>),
    ) -> D::Bool {
        match (left.1, right.1) {
            (Some(b), Some(e)) => d.less(left.0, e) & d.less(right.0, b),
            (Some(b), None) => d.less(right.0, b),
            (None, Some(e)) => d.less(left.0, e),
            (None, None) => d.truth(),
        }
    }
}
