use super::{Owning, PtrFrom};

/// Access granted by a reference, independent of the raw pointer's type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Access {
    Shared,
    Exclusive,
}

/// A reference under comparison. The root identifies its backing allocation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReferenceView<A> {
    pub root: A,
    pub access: Access,
}

/// Verdict for one pair of references.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AliasResult {
    Conflict,
    NoConflict,
    Unknown,
}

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
