use super::{Allocated, AllocatedArgs, CheckHost, InBound};
use crate::formula::Logic;

/// Facts a host resolves from the source operands of an `Allocated` contract.
pub struct AllocatedEvidence<I> {
    pub storage_accepted: bool,
    pub base: I,
    pub size: I,
    pub address: I,
    pub access_bytes: I,
}

impl Allocated {
    /// Checked when a host has resolved the declared operands to allocation facts.
    pub fn check_with<L: Logic, T, D, R, H: CheckHost<T, D, R, L::Int>>(
        logic: &L,
        host: &H,
        args: &AllocatedArgs<'_, T, D, R>,
    ) -> Option<L::Bool>
    where
        L::Bool: std::ops::Not<Output = L::Bool>,
    {
        let evidence = match args {
            AllocatedArgs::Pointer(args) => host.resolve_allocated_pointer(args)?,
            AllocatedArgs::Elements(args) => host.resolve_allocated_elements(args)?,
            AllocatedArgs::Allocator(args) => host.resolve_allocated_allocator(args)?,
        };
        if !evidence.storage_accepted {
            return Some(!logic.truth());
        }
        Some(Self::check_subrange(
            logic,
            &evidence.base,
            &evidence.size,
            &evidence.address,
            &evidence.access_bytes,
        ))
    }

    /// Check storage evidence before checking the access range. A parameter
    /// or a consumed `MaybeUninit` slot can supply independent evidence.
    pub fn check_storage(
        storage_live: bool,
        is_maybe_uninit_slot: impl FnOnce() -> bool,
        has_parameter_origin: impl FnOnce() -> bool,
    ) -> bool {
        storage_live || is_maybe_uninit_slot() || has_parameter_origin()
    }

    /// Check that the access fits within a known range. Use the same unit
    /// for both starts and lengths, such as bytes or element indices.
    pub fn check_subrange<D: Logic>(
        logic: &D,
        range_start: &D::Int,
        range_len: &D::Int,
        access_start: &D::Int,
        access_len: &D::Int,
    ) -> D::Bool {
        let range_end = logic.add(range_start, range_len);
        logic.at_most(&logic.zero(), access_len)
            & InBound::check_forward(logic, range_start, &range_end, access_start, access_len)
    }

    /// Check a concrete byte offset from the allocation base. Overflow fails.
    pub fn check_offset_range(allocation_bytes: u64, offset_bytes: u64, access_bytes: u64) -> bool {
        offset_bytes
            .checked_add(access_bytes)
            .is_some_and(|end| end <= allocation_bytes)
    }
}
