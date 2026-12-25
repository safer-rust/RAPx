//! Ownership evidence supplied by the verifier.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Storage {
    Raw,
    Local,
    Internal,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Origin {
    Unresolved,
    RawOrShared,
    MutableBorrow,
    Owner { standard: bool },
}

/// Evidence for a live allocation after checking container element contracts.
#[derive(Clone, Copy, Debug)]
pub struct Ownership {
    pub storage: Storage,
    pub origin: Origin,
    pub field_invariant: bool,
    pub declared_owner: bool,
    pub manually_drop: bool,
}
