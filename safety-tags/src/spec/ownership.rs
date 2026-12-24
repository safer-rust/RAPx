use super::{Alias, Alive, Owning, Pinned, PtrFrom};
use crate::ownership::{Origin, Ownership, Storage};

impl Owning {
    /// A competing live owner disproves uniqueness. Lack of a recognizable
    /// transfer alone leaves ownership undecided.
    pub fn check(facts: Ownership, competing_owner: bool) -> Option<bool> {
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

    /// A matching into_raw transfer establishes origin. Reconstructing an owner
    /// also consumes a share, so a previously exhausted transfer is insufficient.
    pub fn check(shares: Option<usize>, reconstructs_owner: impl FnOnce() -> bool) -> bool {
        shares.is_some_and(|n| n > 0 || !reconstructs_owner())
    }
}

impl Alive {
    /// A source outlives itself and a static source outlives every region.
    /// The host resolves other relations from the signature's lifetime bounds.
    pub fn outlives<R: Eq>(
        source: R,
        required: R,
        static_region: R,
        declared: impl FnOnce() -> bool,
    ) -> bool {
        source == required || source == static_region || (required != static_region && declared())
    }

    /// Check a live pointer against an optional lifetime requirement. A live
    /// allocation alone supplies no proof of an explicit lifetime.
    pub fn covers<R>(
        source: Option<R>,
        required: Option<R>,
        covers: impl FnOnce(R, R) -> bool,
    ) -> Option<bool> {
        match required {
            None => Some(true),
            Some(required) => source.map(|source| covers(source, required)),
        }
    }

    /// A local owner disproves a static lifetime. Its absence alone
    /// does not establish that a heap allocation is static.
    pub fn static_heap(owned_here: bool) -> Option<bool> {
        owned_here.then_some(false)
    }

    /// An external allocation can be backed by a live reference or owner.
    /// Without an identifiable origin there is no liveness verdict.
    pub fn external(
        live_reference: bool,
        live_owner: bool,
        known_origin: impl FnOnce() -> bool,
    ) -> Option<bool> {
        if live_reference || live_owner {
            Some(true)
        } else {
            known_origin().then_some(false)
        }
    }
}

impl Alias {
    /// Alias hazard for two live references. Shared views
    /// coexist. Mixed mutability conflicts under the allocation-level model.
    /// Two unique views require a reborrow or disjoint byte ranges.
    pub fn conflict<A: Eq>(
        root: A,
        live_root: A,
        unique: bool,
        live_unique: bool,
        reborrow: impl FnOnce() -> bool,
        overlaps: impl FnOnce() -> Option<bool>,
    ) -> Option<bool> {
        if root != live_root {
            return Some(false);
        }
        match (unique, live_unique) {
            (false, false) => Some(false),
            (true, true) if reborrow() => Some(false),
            (true, true) => overlaps(),
            _ => Some(true),
        }
    }
}

impl Pinned {
    /// A null pointer has no pointee. A non-null address alone gives no
    /// evidence that the pointee stays in place for the required lifetime.
    pub fn check(null: bool, stable_for_lifetime: Option<bool>) -> Option<bool> {
        if null {
            Some(false)
        } else {
            stable_for_lifetime
        }
    }
}
