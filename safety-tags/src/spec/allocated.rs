use super::{Allocated, InBound};
use crate::formula::{Logic, MemoryLogic};

impl Allocated {
    /// Checked before proving spatial coverage. A parameter or a consumed
    /// `MaybeUninit` slot can supply independent storage evidence.
    pub fn check_storage(
        live: bool,
        maybe_uninit: impl FnOnce() -> bool,
        parameter_origin: impl FnOnce() -> bool,
    ) -> bool {
        live || maybe_uninit() || parameter_origin()
    }

    /// A dead allocation fails even if its endpoint is unknown.
    pub fn check<D: MemoryLogic>(d: &D, p: &D::Ptr, bytes: &D::Int) -> Option<D::Bool>
    where
        D::Bool: std::ops::Not<Output = D::Bool>,
    {
        let a = d.allocation(p)?;
        if !d.alive(a) {
            return Some(!d.truth());
        }
        Some(
            d.at_most(&d.zero(), bytes)
                & InBound::check_forward(d, d.base(a), &d.end(a)?, d.addr(p), bytes),
        )
    }

    /// Check a recorded subrange independently of storage lifetime.
    pub fn covers<D: Logic>(
        d: &D,
        base: &D::Int,
        size: &D::Int,
        p: &D::Int,
        bytes: &D::Int,
    ) -> D::Bool {
        d.at_most(&d.zero(), bytes) & InBound::check_forward(d, base, &d.add(base, size), p, bytes)
    }

    /// Byte coverage after the host has discharged the storage lifetime check.
    /// A missing allocation or size leaves the spatial obligation unresolved.
    pub fn range<D: MemoryLogic>(d: &D, p: &D::Ptr, bytes: &D::Int) -> Option<D::Bool> {
        let a = d.allocation(p)?;
        Some(Self::covers(d, d.base(a), d.size(a)?, d.addr(p), bytes))
    }

    /// Concrete offset form of [Self::covers]. An overflowing endpoint cannot fit.
    pub fn check_extent(size: u64, offset: u64, bytes: u64) -> bool {
        offset.checked_add(bytes).is_some_and(|end| end <= size)
    }
}
