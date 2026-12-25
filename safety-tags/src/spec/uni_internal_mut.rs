use super::{NoInternalMut, UniInternalMut};

impl UniInternalMut {
    pub fn check(
        plain_write: bool,
        atomic_update: impl FnOnce() -> bool,
        clonable: impl FnOnce() -> bool,
    ) -> bool {
        !NoInternalMut::check(plain_write, atomic_update) && !clonable()
    }
}
