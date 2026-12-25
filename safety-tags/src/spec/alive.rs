use super::Alive;

impl Alive {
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
