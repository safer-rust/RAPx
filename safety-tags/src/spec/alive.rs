use super::{Alive, AliveArgs, CheckHost};
use crate::formula::Logic;

pub enum StorageEvidence<I> {
    Known(bool),
    /// A live allocation conditional on successful allocation of its base.
    LiveIfNonNull(I),
    Unknown,
}

pub struct AliveStorageEvidence<I> {
    pub dangling: bool,
    pub storage: StorageEvidence<I>,
}

pub struct AliveLifetimeEvidence<I> {
    pub storage: AliveStorageEvidence<I>,
    /// Whether the source outlives the requested lifetime, if established.
    pub outlives: Option<bool>,
}

impl Alive {
    /// Checked at use. An explicit lifetime adds an independent obligation.
    pub fn check_with<L: Logic, T, D, R, H: CheckHost<T, D, R, L::Int>>(
        logic: &L,
        host: &H,
        args: &AliveArgs<'_, T, D, R>,
    ) -> Option<L::Bool>
    where
        L::Bool: std::ops::Not<Output = L::Bool>,
    {
        let (evidence, lifetime) = match args {
            AliveArgs::Storage(args) => (host.resolve_alive_storage(args)?, Some(true)),
            AliveArgs::Lifetime(args) => {
                let evidence = host.resolve_alive_lifetime(args)?;
                (evidence.storage, evidence.outlives)
            }
        };
        let live = match &evidence.storage {
            StorageEvidence::Known(live) => Some(*live),
            StorageEvidence::LiveIfNonNull(_) => Some(true),
            StorageEvidence::Unknown => None,
        };
        match (Self::check(evidence.dangling, live), lifetime) {
            (Some(false), _) | (_, Some(false)) => Some(!logic.truth()),
            (Some(true), Some(true)) => Some(match evidence.storage {
                StorageEvidence::LiveIfNonNull(base) => !logic.equal(&base, &logic.zero()),
                _ => logic.truth(),
            }),
            _ => None,
        }
    }

    /// Current storage liveness for `Alive(p)`. A known dangling pointer fails
    /// even without allocation evidence. Unknown storage stays unknown.
    pub fn check(dangling: bool, storage_live: Option<bool>) -> Option<bool> {
        if dangling { Some(false) } else { storage_live }
    }

    /// Additional obligation for `Alive(p, 'a)` or an escaping reference.
    /// Only an absent requirement skips the source lookup. A missing source
    /// cannot establish an explicit requirement.
    pub fn check_lifetime<R>(
        source_region: impl FnOnce() -> Option<R>,
        required_region: Option<R>,
        outlives: impl FnOnce(R, R) -> bool,
    ) -> Option<bool> {
        let Some(required) = required_region else {
            return Some(true);
        };
        Some(outlives(source_region()?, required))
    }

    /// A region outlives itself and a static source outlives every region.
    /// The host resolves other relations from the signature's lifetime bounds.
    pub fn check_outlives<R: Eq>(
        source_region: R,
        required_region: R,
        static_region: R,
        declared_outlives: impl FnOnce() -> bool,
    ) -> bool {
        source_region == required_region
            || source_region == static_region
            || (required_region != static_region && declared_outlives())
    }

    /// A local owner disproves a static lifetime. Its absence alone
    /// does not establish that a heap allocation is static.
    pub fn check_heap_static_lifetime(has_local_owner: bool) -> Option<bool> {
        has_local_owner.then_some(false)
    }

    /// A live reference or owner establishes current external storage
    /// liveness. Without an identifiable origin there is no verdict.
    pub fn check_external_liveness(
        has_live_reference: bool,
        has_live_owner: bool,
        has_known_origin: impl FnOnce() -> bool,
    ) -> Option<bool> {
        if has_live_reference || has_live_owner {
            Some(true)
        } else {
            has_known_origin().then_some(false)
        }
    }
}
