use super::{AtomicUpdate, Contains, RefSend};

impl AtomicUpdate {
    // TODO: Model synchronization and ordering; this only distinguishes atomic
    // updates from plain writes.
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
