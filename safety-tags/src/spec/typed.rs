use super::{Allocated, Typed};

/// Evidence for one access to a `MaybeUninit<T>` payload.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PayloadAccess {
    Read { uninitialized: bool },
    Write { raw_pointer: bool },
}

/// Type information recovered from an allocation's element.
#[derive(Clone, Copy, Debug)]
pub struct StoredType<T> {
    pub ty: T,
    pub aggregate: bool,
    pub payload: Option<T>,
    pub access: PayloadAccess,
    pub written: Option<T>,
    pub pointer_target: Option<T>,
    pub element_target: Option<T>,
}

/// Evidence for one `Typed` obligation. The host supplies byte quantities,
/// resolved types and queries for facts that can require layout or solver work.
pub struct TypedFacts<'a, T> {
    pub expected: T,
    pub sequence_element: Option<T>,
    pub accepts_uninit: bool,
    pub initialized: bool,
    pub for_each: bool,
    pub allocated: bool,
    pub offset: Option<u64>,
    /// Allocation size and requested byte count, when both are concrete.
    pub extent: Option<(u64, u64)>,
    /// A matching type contract for this exact access.
    pub recorded: &'a dyn Fn() -> bool,
    pub stored: &'a dyn Fn() -> Option<StoredType<T>>,
    /// Initialization of a matching field at the access offset, if present.
    pub field_initialized: &'a dyn Fn(T) -> Option<bool>,
    pub all_bits_valid: &'a dyn Fn() -> bool,
    pub aligned: &'a dyn Fn() -> bool,
    /// Pointee and requested widths in bytes, when both layouts are known.
    /// An unknown layout must not be reported as a zero-sized type.
    pub sizes: &'a dyn Fn() -> Option<(u64, u64)>,
}

impl Typed {
    /// Checked when a pointer is used as a value of the requested type.
    /// Concrete range failures take precedence over positive type evidence.
    pub fn check<T: Copy + Eq>(facts: TypedFacts<'_, T>) -> Option<bool> {
        if let (Some(offset), Some((size, bytes))) = (facts.offset, facts.extent)
            && !Allocated::check_extent(size, offset, bytes)
        {
            return Some(false);
        }
        if facts.accepts_uninit || (facts.recorded)() {
            return Some(true);
        }
        let stored = (facts.stored)();
        if let Some(slot) = stored {
            if let Some(result) =
                Self::check_maybe_uninit(facts.expected, slot.payload, slot.written, slot.access)
            {
                return Some(result);
            }
            let written = Self::written_at_base(facts.initialized, facts.offset, slot.written);
            if Self::check_direct(slot.ty, facts.expected, facts.sequence_element, written) {
                return Some(true);
            }
            if let Some(initialized) = (facts.field_initialized)(slot.ty) {
                return Some(initialized);
            }
            if (facts.for_each && slot.pointer_target == Some(facts.expected))
                || slot.element_target == Some(facts.expected)
                || ((facts.all_bits_valid)() && (facts.aligned)())
            {
                return Some(true);
            }
            if !slot.aggregate || !facts.initialized {
                return Some(false);
            }
        }

        // Equal widths do not establish type validity. A concrete width
        // mismatch can refute a tracked access, but a wrapper alone cannot.
        if !facts.allocated {
            return None;
        }
        let (actual, expected) = (facts.sizes)()?;
        (actual > 0 && expected > 0 && actual != expected).then_some(false)
    }

    /// Checked when accessing the payload of `MaybeUninit<T>`.
    /// Reject a read of an unwritten payload. A raw write can establish
    /// the payload type. Other accesses need separate type evidence.
    pub fn check_maybe_uninit<T: Eq>(
        expected: T,
        payload: Option<T>,
        written: Option<T>,
        access: PayloadAccess,
    ) -> Option<bool> {
        if payload.as_ref() != Some(&expected) {
            return None;
        }
        match access {
            PayloadAccess::Read { uninitialized } => {
                (uninitialized && written != Some(expected)).then_some(false)
            }
            PayloadAccess::Write { raw_pointer } => raw_pointer.then_some(true),
        }
    }

    /// Direct evidence for `Typed(p, T)`. A sequence view checks its element
    /// type. A recorded write applies only at the initialized object's base.
    /// A mismatch leaves field projections and conversions to [`Self::check`].
    pub fn check_direct<T: Eq>(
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
