use super::{Allocated, InBound, Init};
use crate::formula::Logic;

impl Init {
    pub fn prefix_len<D: Logic>(d: &D, len: &D::Int, count: &D::Int) -> D::Bool {
        InBound::range(d, &d.zero(), count, len)
    }

    pub fn established<D: Logic>(
        d: &D,
        len: &D::Int,
        count: &D::Int,
        prefix: Option<&D::Int>,
    ) -> D::Bool {
        Self::prefix_len(d, len, count)
            & match prefix {
                Some(initialized) => d.at_most(count, initialized),
                None => d.equal(count, &d.zero()),
            }
    }

    /// A copied byte prefix proves initialization independently of type validity.
    pub fn copied_bytes<D: Logic>(
        d: &D,
        count: &D::Int,
        bytes: &D::Int,
        available: &D::Int,
    ) -> D::Bool {
        d.at_most(&d.zero(), count) & d.at_most(bytes, available)
    }

    /// Use the same unit for all operands.
    pub fn prefix<D: Logic>(d: &D, len: &D::Int, index: &D::Int, count: &D::Int) -> D::Bool {
        Allocated::covers(d, &d.zero(), len, index, count)
    }

    /// The caller resolves a positive stride and the byte offset modulo that stride.
    pub fn at_byte<D: Logic>(
        d: &D,
        len: &D::Int,
        offset: &D::Int,
        count: &D::Int,
        stride: &D::Int,
        remainder: &D::Int,
    ) -> D::Bool {
        d.equal(remainder, &d.zero())
            & Self::prefix(d, &d.mul(len, stride), offset, &d.mul(count, stride))
    }

    /// A single write into MaybeUninit initializes only the object at offset zero.
    pub fn written_object<T: Eq>(
        offset: Option<u64>,
        written: Option<T>,
        expected: Option<T>,
    ) -> bool {
        offset == Some(0) && written.is_some() && written == expected
    }

    /// A whole-allocation flag cannot replace field or MaybeUninit evidence.
    pub fn whole(initialized: bool, maybe_uninit: bool, needs_fields: bool) -> bool {
        initialized && !maybe_uninit && !needs_fields
    }
}
