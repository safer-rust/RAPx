use super::{Allocated, InBound, Init, NonVolatile, Typed};
use crate::formula::{Logic, byte_len};

impl Allocated {
    /// Spatial part of `Allocated` for a live allocation or a recorded subrange.
    /// A zero-length access may start one past the end.
    pub fn covers<D: Logic>(
        d: &D,
        base: &D::Int,
        size: &D::Int,
        p: &D::Int,
        bytes: &D::Int,
    ) -> D::Bool {
        d.at_most(&d.zero(), bytes) & InBound::within(d, base, size, p, bytes, false)
    }

    /// Concrete offset form of [Self::covers]. An overflowing endpoint cannot fit.
    pub fn covers_at(size: u64, offset: u64, bytes: u64) -> bool {
        offset.checked_add(bytes).is_some_and(|end| end <= size)
    }
}

impl Init {
    /// A prefix must fit in the logical sequence, even for zero-sized elements.
    pub fn prefix_len<D: Logic>(d: &D, len: &D::Int, count: &D::Int) -> D::Bool {
        d.at_most(&d.zero(), count) & d.at_most(count, len)
    }

    /// An empty request needs no recorded initialization. Otherwise a matching
    /// typed prefix must cover the requested length.
    pub fn established<D: Logic>(
        d: &D,
        len: &D::Int,
        count: &D::Int,
        prefix: Option<&D::Int>,
    ) -> D::Bool {
        Self::prefix_len(d, len, count)
            & match prefix {
                Some(n) => d.at_most(count, n),
                None => d.equal(count, &d.zero()),
            }
    }

    /// `Init` for an initialized prefix. All operands use the same unit.
    pub fn prefix<D: Logic>(d: &D, len: &D::Int, index: &D::Int, count: &D::Int) -> D::Bool {
        Allocated::covers(d, &d.zero(), len, index, count)
    }

    /// Byte offset into a prefix of typed elements. The caller establishes a
    /// positive element width and supplies the offset's remainder modulo that width.
    pub fn at_byte<D: Logic>(
        d: &D,
        len: &D::Int,
        offset: &D::Int,
        count: &D::Int,
        stride: &D::Int,
        remainder: &D::Int,
    ) -> D::Bool {
        d.equal(remainder, &d.zero())
            & Self::prefix(
                d,
                &byte_len(d, len, stride),
                offset,
                &byte_len(d, count, stride),
            )
    }
}

impl Typed {
    /// Direct evidence for `Typed(p, T)`. A sequence view checks its element
    /// type. A recorded write applies only at the initialized object's base.
    /// A mismatch here leaves field projections and conversions to the host.
    pub fn direct<T: Eq>(
        stored: T,
        expected: T,
        sequence_element: Option<T>,
        initialized_write: Option<T>,
    ) -> bool {
        stored == expected
            || sequence_element.as_ref() == Some(&stored)
            || initialized_write.as_ref() == Some(&expected)
    }

    /// A write to the object base is evidence only for the initialized object
    /// itself. An unknown offset cannot establish a match.
    pub fn written_at_base<T>(
        initialized: bool,
        offset: Option<u64>,
        written: Option<T>,
    ) -> Option<T> {
        if initialized && offset == Some(0) {
            written
        } else {
            None
        }
    }
}

impl NonVolatile {
    /// Explicit model assumption until volatile accesses are tracked.
    pub const ASSUMED: bool = true;
}

/// Internal write obligation synthesized from MIR, including shared borrows.
pub struct WriteAccess;
impl WriteAccess {
    /// Zero-byte writes are vacuous. A read-only pointer forbids other writes.
    /// Each enclosing shared borrow must allow the write.
    pub fn check(
        empty: bool,
        read_only: bool,
        scopes: impl IntoIterator<Item = Option<bool>>,
    ) -> Option<bool> {
        if empty {
            return Some(true);
        }
        if read_only {
            return Some(false);
        }
        let mut result = Some(true);
        for scope in scopes {
            match scope {
                Some(false) => return Some(false),
                None => result = None,
                Some(true) => {}
            }
        }
        result
    }
    pub fn within<D: Logic>(
        d: &D,
        start: &D::Int,
        size: &D::Int,
        range: &std::ops::Range<D::Int>,
    ) -> D::Bool {
        d.at_most(&range.start, start)
            & d.less(start, &range.end)
            & d.at_most(&d.add(start, size), &range.end)
    }
}
