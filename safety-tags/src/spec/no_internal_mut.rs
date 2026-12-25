use super::NoInternalMut;

impl NoInternalMut {
    pub fn check(plain_write: bool, atomic_update: impl FnOnce() -> bool) -> bool {
        !plain_write && !atomic_update()
    }
}
