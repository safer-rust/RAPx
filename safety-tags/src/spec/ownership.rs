use super::{Owning, PtrFrom};

impl Owning {
    /// Only a distinct live local that drops this allocation competes
    /// with an owner being reconstructed at the call destination.
    pub fn competing<L: Eq>(
        local: L,
        destination: Option<L>,
        live: bool,
        needs_drop: impl FnOnce() -> bool,
        refers_to_allocation: impl FnOnce() -> bool,
    ) -> bool {
        Some(local) != destination && live && needs_drop() && refers_to_allocation()
    }
}

impl PtrFrom {
    /// Match a recorded transfer against both the owner type and
    /// the root allocation. The caller selects the transfer by its ID.
    pub fn matching_shares<T: Eq, A: Eq>(
        expected: T,
        root: Option<A>,
        owner: T,
        allocation: A,
        remaining: usize,
    ) -> Option<usize> {
        (owner == expected && root == Some(allocation)).then_some(remaining)
    }
}
