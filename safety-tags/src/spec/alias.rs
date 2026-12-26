use super::Alias;

/// Verdict for an aliasing hazard.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AliasResult {
    Conflict,
    NoConflict,
    Unknown,
}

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

/// Facts about one pair of references. Queries run only when needed.
pub struct BorrowFacts<'a> {
    /// Whether the byte ranges can overlap under the current path constraints.
    pub overlaps: &'a dyn Fn() -> Option<bool>,
    /// Whether the live reference's pointee implements `Freeze`.
    pub pointee_freeze: &'a dyn Fn() -> bool,
    /// Whether the new reference comes directly from an unchanged raw input.
    pub forwarded: bool,
    /// Whether the new reference's allocation derives from the live one.
    pub derived_from_live: &'a dyn Fn() -> bool,
    /// Whether the live reference is an inactive parent of the new borrow.
    pub inactive_parent: &'a dyn Fn() -> bool,
    /// Whether the new byte range is proven to lie inside the live range.
    pub within_parent: &'a dyn Fn() -> bool,
}

/// What happens to a value read from a source that cannot freely be copied.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReadEffect {
    Local,
    Returned,
    SourceAbandoned,
    BothDropped,
    Unknown,
}

/// Observations about aliases of a pointer transferred to an owner.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TransferEffect {
    /// No prior view or later use of the original pointer was found.
    Isolated,
    PreExistingView,
    RawAccess,
    PassedToCall,
    /// The analysis could not establish what happened to the pointer.
    Unknown,
}

impl Alias {
    // Reference aliasing

    /// Checked when a new reference is created, once per live reference.
    /// A conflict requires both feasible overlap and incompatible borrows.
    pub fn check_borrow<A: Eq>(
        new: ReferenceView<A>,
        live: ReferenceView<A>,
        facts: BorrowFacts<'_>,
    ) -> AliasResult {
        if new.root != live.root || (new.access == Access::Shared && live.access == Access::Shared)
        {
            return AliasResult::NoConflict;
        }
        let overlap = (facts.overlaps)();
        if overlap == Some(false) {
            return AliasResult::NoConflict;
        }

        let incompatible = match live.access {
            // Interior mutability alone does not establish exclusive access.
            Access::Shared => (facts.pointee_freeze)(),
            // An unchanged raw input predates every local borrow.
            Access::Exclusive => facts.forwarded || !(facts.derived_from_live)(),
        };
        if incompatible {
            return match overlap {
                Some(true) => AliasResult::Conflict,
                _ => AliasResult::Unknown,
            };
        }

        // Only an exclusive parent can justify a reborrow here.
        if live.access == Access::Exclusive && (facts.inactive_parent)() && (facts.within_parent)()
        {
            return AliasResult::NoConflict;
        }
        AliasResult::Unknown
    }

    // Ownership duplication and transfer

    /// Checked when a read such as `ptr::read` produces a value.
    /// Queries the source and result only if duplication needs justification.
    pub fn check_read(
        hazard_accepted: bool,
        is_copy: impl FnOnce() -> bool,
        effect: impl FnOnce() -> ReadEffect,
    ) -> AliasResult {
        if hazard_accepted || is_copy() {
            return AliasResult::NoConflict;
        }
        match effect() {
            ReadEffect::Local | ReadEffect::SourceAbandoned => AliasResult::NoConflict,
            ReadEffect::Returned | ReadEffect::BothDropped => AliasResult::Conflict,
            ReadEffect::Unknown => AliasResult::Unknown,
        }
    }

    /// Checked when an operation such as `ptr::copy` duplicates memory.
    /// Without an accepted source hazard or a `Copy` pointee, the result is unknown.
    pub fn check_copy(hazard_accepted: bool, is_copy: impl FnOnce() -> bool) -> AliasResult {
        if hazard_accepted || is_copy() {
            AliasResult::NoConflict
        } else {
            AliasResult::Unknown
        }
    }

    /// Checked when an operation such as `Box::from_raw` takes ownership of a pointer.
    pub fn check_ownership_transfer(effect: TransferEffect) -> AliasResult {
        match effect {
            TransferEffect::Isolated => AliasResult::NoConflict,
            TransferEffect::PreExistingView
            | TransferEffect::RawAccess
            | TransferEffect::PassedToCall => AliasResult::Conflict,
            TransferEffect::Unknown => AliasResult::Unknown,
        }
    }
}

pub enum AliasEvidence<'a> {
    Read {
        hazard_accepted: bool,
        is_copy: bool,
        effect: ReadEffect,
    },
    Copy {
        hazard_accepted: bool,
        is_copy: bool,
    },
    Transfer(TransferEffect),
    /// One entry per live reference. Root IDs are assigned by the host.
    Borrow {
        new: ReferenceView<usize>,
        live: Vec<(ReferenceView<usize>, BorrowFacts<'a>)>,
    },
}

impl<T: Copy + Eq, D, R> super::AliasArgs<'_, T, D, R> {
    pub(super) fn check_evidence(&self, evidence: AliasEvidence<'_>) -> Option<bool> {
        let result = match evidence {
            AliasEvidence::Read {
                hazard_accepted,
                is_copy,
                effect,
            } => Alias::check_read(hazard_accepted, || is_copy, || effect),
            AliasEvidence::Copy {
                hazard_accepted,
                is_copy,
            } => Alias::check_copy(hazard_accepted, || is_copy),
            AliasEvidence::Transfer(effect) => Alias::check_ownership_transfer(effect),
            AliasEvidence::Borrow { new, live } => {
                let mut result = AliasResult::NoConflict;
                for (reference, facts) in live {
                    match Alias::check_borrow(new, reference, facts) {
                        AliasResult::Conflict => return Some(false),
                        AliasResult::Unknown => result = AliasResult::Unknown,
                        AliasResult::NoConflict => {}
                    }
                }
                result
            }
        };
        match result {
            AliasResult::Conflict => Some(false),
            AliasResult::NoConflict => Some(true),
            AliasResult::Unknown => None,
        }
    }
}
