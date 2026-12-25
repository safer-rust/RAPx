use super::Owning;
use crate::ownership::Ownership;

impl Owning {
    /// A competing live owner disproves uniqueness. Lack of a recognizable
    /// transfer alone leaves ownership undecided.
    pub fn check(facts: Ownership, competing_owner: bool) -> Option<bool> {
        if competing_owner {
            return Some(false);
        }
        (facts.declared_owner || facts.trusted_origin()).then_some(true)
    }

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
