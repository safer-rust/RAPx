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
        let (ownership, competing_owner) = evidence();
        // A competing owner overrides even an explicit ownership declaration.
        if competing_owner {
            return Some(false);
        }
        let fresh = ownership.storage == Storage::Internal;
        let local_drop = ownership.manually_drop && ownership.storage == Storage::Local;
        let trusted = match ownership.origin {
            Origin::Unresolved => fresh,
            Origin::RawOrShared => false,
            Origin::MutableBorrow => ownership.field_invariant || local_drop,
            Origin::Owner { standard } => {
                standard || ownership.field_invariant || fresh || local_drop
            }
        };
        (ownership.declared_owner || trusted).then_some(true)
    }
}

pub struct OwningEvidence {
    pub dead: bool,
    pub elements_own_pointees: bool,
    pub ownership: Ownership,
    pub competing_owner: bool,
}

impl<T: Copy + Eq, D, R> super::OwningArgs<'_, T, D, R> {
    pub(super) fn check_evidence(&self, evidence: OwningEvidence) -> Option<bool> {
        Owning::check(
            evidence.dead,
            || evidence.elements_own_pointees,
            || (evidence.ownership, evidence.competing_owner),
        )
    }
}

impl<'a, T, D, R> super::OwningArgs<'a, T, D, R> {
    pub fn target(&self) -> &'a crate::ir::PropertyArg<T, D, R> {
        match self {
            Self::Pointer(args) => args.p,
            Self::TypedPointer(args) => args.p,
            Self::Elements(args) => args.p,
        }
    }
}
