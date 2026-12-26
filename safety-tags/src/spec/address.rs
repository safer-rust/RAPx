use super::{Align, AlignArgs, CheckHost, NonNull, NonNullArgs, Null, NullArgs};
use crate::formula::Logic;
use crate::predicate::{AddressLogic, AddressPredicate};
use std::ops::Not;

pub struct NonNullEvidence<I> {
    pub address: I,
}

pub type NullEvidence<I> = NonNullEvidence<I>;

pub struct AlignEvidence<I> {
    pub address: I,
    /// Positive alignment of the declared type, including zero-sized types.
    pub alignment: I,
}

impl Null {
    /// Checked when the host resolves the address of `p`.
    pub fn check_with<L: Logic, T, D, R, H: CheckHost<T, D, R, L::Int>>(
        logic: &L,
        host: &H,
        args: &NullArgs<'_, T, D, R>,
    ) -> Option<L::Bool> {
        let evidence = host.resolve_null(args)?;
        Some(logic.equal(&evidence.address, &logic.zero()))
    }
}

impl NonNull {
    /// Checked when the host resolves the address of `p`.
    pub fn check_with<L: Logic, T, D, R, H: CheckHost<T, D, R, L::Int>>(
        logic: &L,
        host: &H,
        args: &NonNullArgs<'_, T, D, R>,
    ) -> Option<L::Bool>
    where
        L::Bool: Not<Output = L::Bool>,
    {
        let evidence = host.resolve_non_null(args)?;
        Some(!logic.equal(&evidence.address, &logic.zero()))
    }
}

impl Align {
    /// Checked when both the address of `p` and the alignment of `T` are known.
    pub fn check_with<L: AddressLogic, T, D, R, H: CheckHost<T, D, R, L::Int>>(
        logic: &L,
        host: &H,
        args: &AlignArgs<'_, T, D, R>,
    ) -> Option<L::Bool>
    where
        L::Bool: Not<Output = L::Bool>,
    {
        let evidence = host.resolve_align(args)?;
        AddressPredicate::ALIGNED.evaluate(logic, &evidence.address, Some(&evidence.alignment))
    }
}
