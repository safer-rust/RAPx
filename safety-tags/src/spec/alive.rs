use super::Alive;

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
