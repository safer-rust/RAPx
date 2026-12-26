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

pub struct AtomicUpdateEvidence {
    pub unsynchronized: Contains,
    pub atomic_update: bool,
    pub plain_write: bool,
}

impl<T: Copy + Eq, D, R> super::AtomicUpdateArgs<'_, T, D, R> {
    pub(super) fn check_evidence(&self, evidence: AtomicUpdateEvidence) -> Option<bool> {
        AtomicUpdate::check(
            evidence.unsynchronized,
            || evidence.atomic_update,
            || evidence.plain_write,
        )
    }
}

pub struct NoInternalMutEvidence {
    pub plain_write: bool,
    pub atomic_update: bool,
}

impl<T: Copy + Eq, D, R> super::NoInternalMutArgs<'_, T, D, R> {
    pub(super) fn check_evidence(&self, evidence: NoInternalMutEvidence) -> Option<bool> {
        Some(NoInternalMut::check(evidence.plain_write, || {
            evidence.atomic_update
        }))
    }
}

pub struct NonVolatileEvidence {
    pub volatile: bool,
}

impl<T: Copy + Eq, D, R> super::NonVolatileArgs<'_, T, D, R> {
    pub(super) fn check_evidence(&self, evidence: NonVolatileEvidence) -> Option<bool> {
        Some(!evidence.volatile)
    }
}

pub struct OpenedEvidence {
    pub negative: bool,
    pub open: Option<bool>,
}

impl<T: Copy + Eq, D, R> super::OpenedArgs<'_, T, D, R> {
    pub(super) fn check_evidence(&self, evidence: OpenedEvidence) -> Option<bool> {
        Opened::check(evidence.negative, evidence.open)
    }
}

pub struct PinnedEvidence {
    pub null: bool,
    pub stable_for_lifetime: Option<bool>,
}

impl<T: Copy + Eq, D, R> super::PinnedArgs<'_, T, D, R> {
    pub(super) fn check_evidence(&self, evidence: PinnedEvidence) -> Option<bool> {
        Pinned::check(evidence.null, evidence.stable_for_lifetime)
    }
}
