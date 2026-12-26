use super::{Allocated, InBound, Init};
use crate::formula::Logic;

impl Init {
    /// Checked before proving initialization of a tracked allocation.
    /// A non-live allocation proceeds only when it denotes a `MaybeUninit` slot;
    /// this check alone does not establish initialized contents.
    pub fn check_storage(live: bool, maybe_uninit: impl FnOnce() -> bool) -> bool {
        live || maybe_uninit()
    }

    /// Checked when accessing the payload of a `MaybeUninit` slot.
    /// Complete byte evidence takes precedence over an unwritten origin.
    /// Otherwise the caller can continue with prefix or field evidence.
    pub fn check_maybe_uninit(
        all_bytes_written: impl FnOnce() -> bool,
        unwritten_origin: impl FnOnce() -> bool,
    ) -> Option<bool> {
        if all_bytes_written() {
            Some(true)
        } else {
            unwritten_origin().then_some(false)
        }
    }

    /// Checked when selecting an initialized prefix of an allocation.
    pub fn check_prefix_len<D: Logic>(d: &D, len: &D::Int, count: &D::Int) -> D::Bool {
        InBound::check_range(d, &d.zero(), count, len)
    }

    /// Checked when reusing a typed prefix. Without a recorded prefix only an empty request qualifies.
    pub fn check_established_prefix<D: Logic>(
        d: &D,
        len: &D::Int,
        count: &D::Int,
        prefix: Option<&D::Int>,
    ) -> D::Bool {
        Self::check_prefix_len(d, len, count)
            & match prefix {
                Some(initialized) => d.at_most(count, initialized),
                None => d.equal(count, &d.zero()),
            }
    }

    /// Checked when a copied byte prefix is used as initialization evidence.
    /// Byte coverage is independent of type validity.
    pub fn check_copied_bytes<D: Logic>(
        d: &D,
        count: &D::Int,
        bytes: &D::Int,
        available: &D::Int,
    ) -> D::Bool {
        d.at_most(&d.zero(), count) & d.at_most(bytes, available)
    }

    /// Checked when an access must fit inside an initialized prefix.
    /// Use the same unit for all operands.
    pub fn check_prefix<D: Logic>(d: &D, len: &D::Int, index: &D::Int, count: &D::Int) -> D::Bool {
        Allocated::check_subrange(d, &d.zero(), len, index, count)
    }

    /// Checked when a byte offset must align with and fit in an initialized prefix.
    /// The caller resolves a positive stride and the byte offset modulo that stride.
    pub fn check_at_byte<D: Logic>(
        d: &D,
        len: &D::Int,
        offset: &D::Int,
        count: &D::Int,
        stride: &D::Int,
        remainder: &D::Int,
    ) -> D::Bool {
        d.equal(remainder, &d.zero())
            & Self::check_prefix(d, &d.mul(len, stride), offset, &d.mul(count, stride))
    }

    /// A single write into MaybeUninit initializes only the object at offset zero.
    pub fn check_written_object<T: Eq>(
        offset: Option<u64>,
        written: Option<T>,
        expected: Option<T>,
    ) -> bool {
        offset == Some(0) && written.is_some() && written == expected
    }

    /// A whole-allocation flag cannot replace field or MaybeUninit evidence.
    pub fn check_whole(initialized: bool, maybe_uninit: bool, needs_fields: bool) -> bool {
        initialized && !maybe_uninit && !needs_fields
    }
}

/// A prefix of initialized elements with established type validity.
/// All quantities use the same unit.
pub struct InitEvidence<I> {
    pub live: bool,
    pub maybe_uninit: bool,
    pub initialized: I,
    pub offset: I,
    pub count: I,
}

impl Init {
    pub fn check_with<L: Logic, T, D, R, H: super::CheckHost<T, D, R, L::Int>>(
        logic: &L,
        host: &H,
        args: &super::InitArgs<'_, T, D, R>,
    ) -> Option<L::Bool>
    where
        L::Bool: std::ops::Not<Output = L::Bool>,
    {
        let evidence = match args {
            super::InitArgs::Pointer(args) => host.resolve_init_pointer(args)?,
            super::InitArgs::Elements(args) => host.resolve_init_elements(args)?,
        };
        if !Self::check_storage(evidence.live, || evidence.maybe_uninit) {
            return Some(!logic.truth());
        }
        Some(Self::check_prefix(
            logic,
            &evidence.initialized,
            &evidence.offset,
            &evidence.count,
        ))
    }
}
