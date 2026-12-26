//! Normalize unsigned slice indices using mathematical integers.
//! The host binds the index operands. Bounds are checked separately by InBound.

use super::formula::{Logic, range_len};
use crate::spec::SliceSelection;

/// Additional operations for inclusive endpoints and iterator state.
pub trait SliceLogic: Logic {
    fn one(&self) -> Self::Int;
    fn select(&self, condition: &Self::Bool, yes: &Self::Int, no: &Self::Int) -> Self::Int;
}

/// Operands are read in the order shown, starting at zero. A missing operand
/// leaves the selection unresolved. Only an explicitly open end uses the input length.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SliceIndexKind {
    /// index
    Element,
    /// start, exclusive end
    Range,
    /// start
    RangeFrom,
    /// exclusive end
    RangeTo,
    /// no operands
    RangeFull,
    /// start, inclusive end (no iterator state)
    RangeInclusive,
    /// start, inclusive end, exhausted flag (zero when active)
    RangeInclusiveIter,
    /// inclusive end
    RangeToInclusive,
}

use SliceIndexKind::*;

fn stored_start<D: Logic>(
    d: &D,
    kind: SliceIndexKind,
    read: impl Fn(usize) -> Option<D::Int>,
) -> Option<D::Int> {
    match kind {
        RangeFull | RangeTo | RangeToInclusive => Some(d.zero()),
        Element | Range | RangeFrom | RangeInclusive | RangeInclusiveIter => read(0),
    }
}

/// Half-open endpoints used for disjointness. These compare the stored
/// endpoints even when a range iterator is exhausted.
pub fn stored_bounds<D: SliceLogic>(
    d: &D,
    kind: SliceIndexKind,
    read: impl Fn(usize) -> Option<D::Int>,
) -> Option<(D::Int, Option<D::Int>)> {
    let start = stored_start(d, kind, &read)?;
    let end = match kind {
        Element => Some(d.add(&start, &d.one())),
        Range => Some(read(1)?),
        RangeTo => Some(read(0)?),
        RangeFull | RangeFrom => None,
        RangeInclusive | RangeInclusiveIter => Some(d.add(&read(1)?, &d.one())),
        RangeToInclusive => Some(d.add(&read(0)?, &d.one())),
    };
    Some((start, end))
}

/// The selected offset can be known even when the end is unavailable.
pub fn start<D: SliceLogic>(
    d: &D,
    kind: SliceIndexKind,
    read: impl Fn(usize) -> Option<D::Int>,
) -> Option<D::Int> {
    if kind == RangeInclusiveIter {
        let SliceSelection::Range { start, .. } = normalize(d, kind, read)? else {
            return None;
        };
        return Some(start);
    }
    stored_start(d, kind, read)
}

/// Normalize a slice access. An exhausted inclusive iterator selects the
/// empty range immediately after its stored end.
///
/// ```
/// use safety_tags::logic::slice::{self, SliceIndexKind, SliceLogic};
/// use safety_tags::spec::{InBound, SliceSelection};
///
/// fn inclusive<D: SliceLogic>(
///     d: &D, operands: &[D::Int], len: &D::Int,
/// ) -> Option<(D::Bool, D::Int, D::Int)>
/// where D::Int: Clone {
///     let selected = slice::normalize(d, SliceIndexKind::RangeInclusive,
///         |i| operands.get(i).cloned())?;
///     let valid = InBound::check_slice(d, &selected, len);
///     let count = slice::output_len(d, &selected, Some(len))?;
///     let SliceSelection::Range { start, .. } = selected else { return None };
///     Some((valid, start, count))
/// }
/// ```
pub fn normalize<D: SliceLogic>(
    d: &D,
    kind: SliceIndexKind,
    read: impl Fn(usize) -> Option<D::Int>,
) -> Option<SliceSelection<D::Int>> {
    if kind == Element {
        return Some(SliceSelection::Element(read(0)?));
    }
    let (mut start, end) = stored_bounds(d, kind, &read)?;
    if kind == RangeInclusiveIter {
        start = d.select(&d.equal(&read(2)?, &d.zero()), &start, end.as_ref()?);
    }
    Some(SliceSelection::Range { start, end })
}

/// Slice metadata in elements. An element has no length. An open range
/// requires the input length, while a bounded range is independent of it.
pub fn output_len<D: Logic>(
    d: &D,
    selection: &SliceSelection<D::Int>,
    input_len: Option<&D::Int>,
) -> Option<D::Int> {
    let SliceSelection::Range { start, end } = selection else {
        return None;
    };
    Some(range_len(d, start, end.as_ref().or(input_len)?))
}

/// One valid `Bound<usize>`. Both guards are false for an unbounded end,
/// in which case the payload is ignored.
pub struct SliceBound<I, B> {
    pub included: B,
    pub excluded: B,
    pub value: I,
}

/// Normalize a bound pair before testing it with `InBound::check_slice`.
/// Keep successors in mathematical integers so overflow cannot wrap to zero.
pub fn bound_pair<D: SliceLogic>(
    d: &D,
    lower: SliceBound<D::Int, D::Bool>,
    upper: SliceBound<D::Int, D::Bool>,
    len: &D::Int,
) -> SliceSelection<D::Int> {
    let start = d.select(
        &lower.included,
        &lower.value,
        &d.select(&lower.excluded, &d.add(&lower.value, &d.one()), &d.zero()),
    );
    let end = d.select(
        &upper.included,
        &d.add(&upper.value, &d.one()),
        &d.select(&upper.excluded, &upper.value, len),
    );
    SliceSelection::Range {
        start,
        end: Some(end),
    }
}
