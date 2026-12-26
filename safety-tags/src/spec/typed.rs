use super::{Allocated, Typed};

/// What the host can prove about the number of selected values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ElementCount {
    Zero,
    One,
    /// At least two, even if the exact count is symbolic.
    Many,
    Unknown,
}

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

/// Compiler-recognized wrapper and its payload type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FieldWrapper<T> {
    ManuallyDrop(T),
    UnsafeCell(T),
}

/// One declared struct field at its physical byte offset.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StructField<T> {
    pub offset: u64,
    pub ty: T,
    pub wrapper: Option<FieldWrapper<T>>,
}

/// Evidence for a struct access. A direct projection can identify one field
/// even when a generic struct has no concrete layout.
#[derive(Clone, Debug)]
pub enum StructFields<T> {
    Projected(T),
    Layout {
        fields: Vec<StructField<T>>,
        storage_initialized: bool,
        /// Width of the requested element, if known.
        element_width: Option<u64>,
    },
}

/// Evidence for one `Typed` obligation. The host supplies byte quantities,
/// resolved types and queries for facts that can require layout or solver work.
pub struct TypedEvidence<'a, T> {
    pub expected: T,
    pub sequence_element: Option<T>,
    pub accepts_uninit: bool,
    pub initialized: bool,
    pub for_each: bool,
    pub allocated: bool,
    pub count: ElementCount,
    pub offset: Option<u64>,
    /// Allocation size and requested byte count, when both are concrete.
    pub extent: Option<(u64, u64)>,
    /// Whether a symbolic range fits the allocation on the current path.
    /// Return None when both in-bounds and out-of-bounds accesses are possible.
    pub symbolic_range: &'a dyn Fn() -> Option<bool>,
    /// A matching type contract for this exact access.
    pub recorded: &'a dyn Fn() -> bool,
    pub stored: &'a dyn Fn() -> Option<StoredType<T>>,
    /// Struct field identities and layout. Union offsets cannot identify a field.
    pub fields: &'a dyn Fn(T) -> Option<StructFields<T>>,
    pub all_bits_valid: &'a dyn Fn() -> bool,
    pub aligned: &'a dyn Fn() -> bool,
    /// Pointee and requested widths in bytes, when both layouts are known.
    /// An unknown layout must not be reported as a zero-sized type.
    pub sizes: &'a dyn Fn() -> Option<(u64, u64)>,
}

impl Typed {
    /// Checked when a pointer is used as a value of the requested type.
    /// Concrete range failures take precedence over positive type evidence.
    pub fn check<T: Copy + Eq>(evidence: TypedEvidence<'_, T>) -> Option<bool> {
        if let (Some(offset), Some((size, bytes))) = (evidence.offset, evidence.extent) {
            if !Allocated::check_offset_range(size, offset, bytes) {
                return Some(false);
            }
        } else if evidence.allocated
            && matches!(evidence.count, ElementCount::Many | ElementCount::Unknown)
        {
            // Element type alone does not establish coverage of a symbolic range.
            if !(evidence.symbolic_range)()? {
                return Some(false);
            }
        }
        if evidence.count == ElementCount::Zero || evidence.accepts_uninit || (evidence.recorded)()
        {
            return Some(true);
        }
        let single = evidence.count == ElementCount::One;
        let stored = (evidence.stored)();
        if let Some(slot) = stored {
            // Keep an unwritten payload rejection. A raw write alone cannot
            // establish the type of a whole range.
            match Self::check_maybe_uninit(
                evidence.expected,
                slot.payload,
                slot.written,
                slot.access,
            ) {
                Some(false) => return (evidence.count != ElementCount::Unknown).then_some(false),
                Some(true) => return single.then_some(true),
                None => {}
            }
            let written = if single {
                Self::written_at_base(evidence.initialized, evidence.offset, slot.written)
            } else {
                None
            };
            if Self::check_direct(
                slot.ty,
                evidence.expected,
                evidence.sequence_element,
                written,
            ) {
                return Some(true);
            }
            if slot.aggregate
                && let Some(result) = Self::check_fields(&evidence, slot.ty)
            {
                return Some(result);
            }
            if (evidence.for_each && slot.pointer_target == Some(evidence.expected))
                || slot.element_target == Some(evidence.expected)
                || ((evidence.all_bits_valid)() && (evidence.aligned)())
            {
                return Some(true);
            }
            // A symbolic count may still select no elements.
            if evidence.count == ElementCount::Unknown {
                return None;
            }
            if !slot.aggregate || !evidence.initialized {
                return Some(false);
            }
        }

        // The pointee's width cannot refute a range viewed through a byte pointer.
        if !evidence.allocated || !single {
            return None;
        }
        let (actual, expected) = (evidence.sizes)()?;
        (actual > 0 && expected > 0 && actual != expected).then_some(false)
    }

    /// Checked when the stored aggregate may contain the requested value.
    /// A wrapper can expose one payload using its backing storage's initialization.
    /// A range requires a direct type match at every element offset.
    pub fn check_fields<T: Copy + Eq>(evidence: &TypedEvidence<'_, T>, stored: T) -> Option<bool> {
        match evidence.count {
            ElementCount::Zero | ElementCount::Unknown => None,
            ElementCount::One => match (evidence.fields)(stored)? {
                StructFields::Projected(ty) => {
                    (ty == evidence.expected).then_some(evidence.initialized)
                }
                StructFields::Layout {
                    fields,
                    storage_initialized,
                    ..
                } => {
                    let offset = evidence.offset?;
                    for field in fields.into_iter().filter(|field| field.offset == offset) {
                        if field.ty == evidence.expected {
                            return Some(evidence.initialized);
                        }
                        if let Some(
                            FieldWrapper::ManuallyDrop(inner) | FieldWrapper::UnsafeCell(inner),
                        ) = field.wrapper
                            && inner == evidence.expected
                        {
                            return Some(storage_initialized);
                        }
                    }
                    None
                }
            },
            ElementCount::Many => {
                let start = evidence.offset?;
                let (_, bytes) = evidence.extent?;
                let StructFields::Layout {
                    fields,
                    storage_initialized: true,
                    element_width: Some(width),
                } = (evidence.fields)(stored)?
                else {
                    return None;
                };
                let offsets = fields
                    .into_iter()
                    .filter(|field| field.ty == evidence.expected)
                    .map(|field| field.offset)
                    .collect();
                (evidence.initialized && Self::check_field_range(start, bytes, width, offsets))
                    .then_some(true)
            }
        }
    }

    /// Checked when several initialized fields could cover the requested range.
    /// Field order may differ from declaration order. A gap leaves the range unproved.
    pub fn check_field_range(start: u64, bytes: u64, width: u64, mut offsets: Vec<u64>) -> bool {
        let Some(end) = start.checked_add(bytes) else {
            return false;
        };
        if width == 0 || bytes <= width || !bytes.is_multiple_of(width) {
            return false;
        }
        offsets.sort_unstable();
        let mut next = start;
        for offset in offsets {
            if offset == next {
                next += width;
                if next == end {
                    return true;
                }
            }
        }
        false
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

impl<T: Copy + Eq, D, R> super::TypedArgs<'_, T, D, R> {
    pub(super) fn check_evidence(&self, evidence: TypedEvidence<'_, T>) -> Option<bool> {
        Typed::check(evidence)
    }
}
