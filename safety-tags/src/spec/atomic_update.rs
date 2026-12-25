use super::{AtomicUpdate, Contains, RefSend};

impl AtomicUpdate {
    /// An unrelated atomic operation cannot protect a plain write.
    pub fn check(
        unsynchronized: Contains,
        atomic_update: impl FnOnce() -> bool,
        plain_write: impl FnOnce() -> bool,
    ) -> Option<bool> {
        match unsynchronized {
            Contains::Yes => Some(atomic_update() && !plain_write()),
            other => RefSend::check(other),
        }
    }
}
