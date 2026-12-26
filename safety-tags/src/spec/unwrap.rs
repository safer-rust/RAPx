use super::{CheckHost, Unwrap, UnwrapArgs};
use crate::formula::Logic;

pub struct UnwrapEvidence<I> {
    pub actual: I,
    /// Discriminant of the named variant, including explicit repr values.
    pub expected: I,
}

impl Unwrap {
    /// Checked when the value and the requested variant have known discriminants.
    pub fn check_with<L: Logic, T, D, R, H: CheckHost<T, D, R, L::Int>>(
        logic: &L,
        host: &H,
        args: &UnwrapArgs<'_, T, D, R>,
    ) -> Option<L::Bool> {
        let evidence = host.resolve_unwrap(args)?;
        Some(Self::matches(logic, &evidence.actual, &evidence.expected))
    }

    /// Checked when unwrapping a variant with the expected discriminant.
    pub fn matches<D: Logic>(d: &D, actual: &D::Int, expected: &D::Int) -> D::Bool {
        d.equal(actual, expected)
    }
}
