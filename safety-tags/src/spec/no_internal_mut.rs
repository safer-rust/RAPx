use super::NoInternalMut;

impl NoInternalMut {
    /// Checked when neither plain writes nor atomic updates are allowed.
    pub fn check(plain_write: bool, atomic_update: impl FnOnce() -> bool) -> bool {
        !plain_write && !atomic_update()
    }
}
