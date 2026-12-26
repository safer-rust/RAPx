use super::Unreachable;
use crate::formula::Logic;

impl Unreachable {
    pub fn check_with<L: Logic, T, D, R, H: super::CheckHost<T, D, R, L::Int>>(
        logic: &L,
        _host: &H,
        _args: &super::UnreachableArgs<'_, T, D, R>,
    ) -> Option<L::Bool>
    where
        L::Bool: std::ops::Not<Output = L::Bool>,
    {
        Some(Self::condition(logic))
    }

    /// False on every execution. Only an infeasible path satisfies the obligation.
    pub fn condition<D: Logic>(d: &D) -> D::Bool
    where
        D::Bool: std::ops::Not<Output = D::Bool>,
    {
        !d.truth()
    }
}
