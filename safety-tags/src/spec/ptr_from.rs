use super::PtrFrom;

impl PtrFrom {
    /// A matching into_raw transfer establishes origin. Reconstructing an owner
    /// also consumes a share, so a previously exhausted transfer is insufficient.
    pub fn check(shares: Option<usize>, reconstructs_owner: impl FnOnce() -> bool) -> bool {
        shares.is_some_and(|n| n > 0 || !reconstructs_owner())
    }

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
