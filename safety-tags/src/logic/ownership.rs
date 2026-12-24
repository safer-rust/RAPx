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

impl Ownership {
    /// Does the recorded origin establish a transfer to this owner?
    pub(crate) fn trusted_origin(self) -> bool {
        let fresh = self.storage == Storage::Internal;
        let local_drop = self.manually_drop && self.storage == Storage::Local;
        match self.origin {
            Origin::Unresolved => fresh,
            Origin::RawOrShared => false,
            Origin::MutableBorrow => self.field_invariant || local_drop,
            Origin::Owner { standard } => standard || self.field_invariant || fresh || local_drop,
        }
    }
}
