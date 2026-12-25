use super::Pinned;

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
