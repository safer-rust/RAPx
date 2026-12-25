use super::{ArgKind, InBound};
use crate::formula::{Logic, MemoryLogic};

/// A resolved slice index. Bounds are unsigned and ends are exclusive.
/// An omitted end denotes the slice length, including for a full slice.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SliceSelection<I> {
    Element(I),
    Range { start: I, end: Option<I> },
}

impl InBound {
    /// The two-argument pointer overload also accepts two operands when
    /// its count is omitted. Only the selected index form denotes a slice.
    pub(crate) fn slice_operands<'a>(
        form: &[ArgKind],
        args: &'a [syn::Expr],
    ) -> Option<(&'a syn::Expr, &'a syn::Expr)> {
        match (form, args) {
            ([ArgKind::Target, ArgKind::Expr], [slice, index]) => Some((slice, index)),
            _ => None,
        }
    }

    /// Slice indices are unsigned.
    pub fn index<D: Logic>(d: &D, i: &D::Int, len: &D::Int) -> D::Bool {
        d.less(i, len)
    }

    /// A symbolic start and count are measured in elements, even for ZSTs.
    /// Unlike unsigned indices, these terms need explicit lower bounds.
    /// A missing count selects one element. A zero count permits the end.
    pub fn check_slice_span<D: Logic>(
        d: &D,
        start: &D::Int,
        count: Option<&D::Int>,
        len: &D::Int,
    ) -> D::Bool {
        d.at_most(&d.zero(), start)
            & match count {
                Some(n) => Self::range(d, start, &d.add(start, n), len),
                None => Self::index(d, start, len),
            }
    }

    /// Checked when a slice boundary may equal the length.
    pub fn prefix<D: Logic>(d: &D, end: &D::Int, len: &D::Int) -> D::Bool {
        d.at_most(end, len)
    }

    /// A half-open range may be empty.
    pub fn range<D: Logic>(d: &D, start: &D::Int, end: &D::Int, len: &D::Int) -> D::Bool {
        d.at_most(start, end) & Self::prefix(d, end, len)
    }

    /// Checked when an exclusive end must advance past the start.
    pub fn nonempty_range<D: Logic>(d: &D, start: &D::Int, end: &D::Int, len: &D::Int) -> D::Bool {
        d.less(start, end) & Self::prefix(d, end, len)
    }

    /// The limit is the exclusive allocation endpoint.
    pub fn forward<D: Logic>(
        d: &D,
        base: &D::Int,
        limit: &D::Int,
        p: &D::Int,
        extent: &D::Int,
    ) -> D::Bool {
        d.at_most(base, p) & d.at_most(&d.add(p, extent), limit)
    }

    /// Checked when moving a pointer toward the allocation base.
    pub fn backward<D: Logic>(
        d: &D,
        base: &D::Int,
        limit: &D::Int,
        p: &D::Int,
        extent: &D::Int,
    ) -> D::Bool {
        d.at_most(base, &d.sub(p, extent)) & d.at_most(p, limit)
    }

    /// Shared by callers proving an access and callees assuming its contract.
    pub fn slice<D: Logic>(d: &D, selection: &SliceSelection<D::Int>, len: &D::Int) -> D::Bool {
        match selection {
            SliceSelection::Element(i) => Self::index(d, i, len),
            SliceSelection::Range {
                start,
                end: Some(end),
            } => Self::range(d, start, end, len),
            SliceSelection::Range { start, end: None } => Self::prefix(d, start, len),
        }
    }

    /// The full interval traversed by a pointer must fit inside [base, base + size].
    /// The caller resolves the direction and the extent in bytes or elements.
    pub fn within<D: Logic>(
        d: &D,
        base: &D::Int,
        size: &D::Int,
        pointer: &D::Int,
        extent: &D::Int,
        backward: bool,
    ) -> D::Bool {
        Self::between(d, base, &d.add(base, size), pointer, extent, backward)
    }

    /// Spatial check only. A missing endpoint requires independent range evidence.
    pub fn movement<D: MemoryLogic>(
        d: &D,
        p: &D::Ptr,
        extent: &D::Int,
        backward: bool,
    ) -> Option<D::Bool> {
        let a = d.allocation(p)?;
        Some(Self::between(
            d,
            d.base(a),
            &d.end(a)?,
            d.addr(p),
            extent,
            backward,
        ))
    }

    fn between<D: Logic>(
        d: &D,
        base: &D::Int,
        end: &D::Int,
        pointer: &D::Int,
        extent: &D::Int,
        backward: bool,
    ) -> D::Bool {
        if backward {
            Self::backward(d, base, end, pointer, extent)
        } else {
            Self::forward(d, base, end, pointer, extent)
        }
    }
}
