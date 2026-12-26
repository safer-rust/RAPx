use super::Owning;
use crate::ownership::{Origin, Ownership, Storage};

impl Owning {
    /// Checked when proving an `Owning(p)` obligation. A dead allocation fails even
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
}

pub struct OwningEvidence {
    pub dead: bool,
    pub elements_own_pointees: bool,
    pub ownership: Ownership,
    pub competing_owner: bool,
}

impl<T: Copy + Eq, D, R> super::OwningArgs<'_, T, D, R> {
    pub(super) fn check_facts(&self, facts: OwningEvidence) -> Option<bool> {
        Owning::check(
            facts.dead,
            || facts.elements_own_pointees,
            || (facts.ownership, facts.competing_owner),
        )
    }
}
