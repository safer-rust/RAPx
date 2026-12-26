//! Incomplete safety property checks.

use super::{AtomicUpdate, Contains, NoInternalMut, NonVolatile, Opened, Pinned, RefSend};

impl NoInternalMut {
    // TODO: Account for all forms of interior mutation, not only plain raw
    // pointer writes and atomic updates.
    /// Checked when neither plain writes nor atomic updates are allowed.
    pub fn check(plain_write: bool, atomic_update: impl FnOnce() -> bool) -> bool {
        !plain_write && !atomic_update()
    }
}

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

impl NonVolatile {
    /// Accepts the precondition without inspecting memory or tracking volatile accesses.
    pub const fn check_nothing() -> bool {
        // TODO: Replace this assumption with a check over volatile access evidence.
        true
    }
}

impl Opened {
    // TODO: Track open descriptors in RAPx and supply the open-file evidence.
    /// A negative Unix file descriptor cannot refer to an open file.
    pub fn check(negative: bool, open: Option<bool>) -> Option<bool> {
        if negative { Some(false) } else { open }
    }
}

impl Pinned {
    // TODO: Track whether a pointee stays at its address for the required lifetime.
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
