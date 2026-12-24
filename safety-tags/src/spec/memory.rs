use super::{Allocated, NonVolatile};
use crate::formula::{Logic, MemoryLogic};
use safety_tags_macros::formula;

impl Allocated {
    /// Byte coverage after the host has discharged the storage lifetime check.
    /// A missing allocation or size leaves the spatial obligation unresolved.
    pub fn range<D: MemoryLogic>(d: &D, p: &D::Ptr, bytes: &D::Int) -> Option<D::Bool> {
        let a = d.allocation(p)?;
        Some(Self::covers(d, d.base(a), d.size(a)?, d.addr(p), bytes))
    }

    /// Concrete offset form of [Self::covers]. An overflowing endpoint cannot fit.
    pub fn covers_at(size: u64, offset: u64, bytes: u64) -> bool {
        offset.checked_add(bytes).is_some_and(|end| end <= size)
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
        let (base, end) = (&range.start, &range.end);
        formula!(d, base <= start && start < end && start + size <= end)
    }
}
