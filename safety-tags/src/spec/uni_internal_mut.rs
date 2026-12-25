use super::{NoInternalMut, UniInternalMut};

impl UniInternalMut {
    /// Checked when interior mutation requires a type that cannot be cloned.
    pub fn check(
        plain_write: bool,
        atomic_update: impl FnOnce() -> bool,
        clonable: impl FnOnce() -> bool,
    ) -> bool {
        !NoInternalMut::check(plain_write, atomic_update) && !clonable()
    }
}
