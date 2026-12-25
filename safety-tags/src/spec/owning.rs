use super::Owning;
use crate::ownership::{Origin, Ownership, Storage};

impl Owning {
    /// Checked when reconstructing an owner. A dead allocation fails even
    /// if a container contract grants ownership of its element pointees.
    /// Query the origin and competing owners only for ordinary live pointers.
    pub fn check(
        dead: bool,
        elements_own_pointees: impl FnOnce() -> bool,
        evidence: impl FnOnce() -> (Ownership, bool),
    ) -> Option<bool> {
        if dead {
            return Some(false);
        }
        if elements_own_pointees() {
            return Some(true);
        }
        let (facts, competing_owner) = evidence();
        // A competing owner overrides even an explicit ownership declaration.
        if competing_owner {
            return Some(false);
        }
        let fresh = facts.storage == Storage::Internal;
        let local_drop = facts.manually_drop && facts.storage == Storage::Local;
        let trusted = match facts.origin {
            Origin::Unresolved => fresh,
            Origin::RawOrShared => false,
            Origin::MutableBorrow => facts.field_invariant || local_drop,
            Origin::Owner { standard } => standard || facts.field_invariant || fresh || local_drop,
        };
        (facts.declared_owner || trusted).then_some(true)
    }

    /// Only a distinct live local that drops this allocation competes
    /// with an owner being reconstructed at the call destination.
    pub fn check_competing_owner<L: Eq>(
        local: L,
        destination: Option<L>,
        live: bool,
        needs_drop: impl FnOnce() -> bool,
        refers_to_allocation: impl FnOnce() -> bool,
    ) -> bool {
        Some(local) != destination && live && needs_drop() && refers_to_allocation()
    }
}
