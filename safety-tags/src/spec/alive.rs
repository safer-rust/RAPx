use super::Alive;

impl Alive {
    /// Checked when a live reference may escape. A required return lifetime
    /// needs a known source region, even if the allocation is still live.
    pub fn check_reference<R>(
        required: Option<R>,
        source: impl FnOnce() -> Option<R>,
        outlives: impl FnOnce(R, R) -> bool,
    ) -> Option<bool> {
        let Some(required) = required else {
            return Some(true);
        };
        Some(outlives(source()?, required))
    }

    /// A source outlives itself and a static source outlives every region.
    /// The host resolves other relations from the signature's lifetime bounds.
    pub fn check_outlives<R: Eq>(
        source: R,
        required: R,
        static_region: R,
        declared: impl FnOnce() -> bool,
    ) -> bool {
        source == required || source == static_region || (required != static_region && declared())
    }

    /// Check a live pointer against an optional lifetime requirement. A live
    /// allocation alone supplies no proof of an explicit lifetime.
    pub fn check_lifetime<R>(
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
    pub fn check_static_heap(owned_here: bool) -> Option<bool> {
        owned_here.then_some(false)
    }

    /// An external allocation can be backed by a live reference or owner.
    /// Without an identifiable origin there is no liveness verdict.
    pub fn check_external(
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
