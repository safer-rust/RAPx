use super::{
    AtomicUpdate, ContainNoType, Contains, NoInternalMut, NoRawPtr, RefSend, Trait, UniInternalMut,
};

impl Trait {
    /// Copy must hold for every instantiation. Missing evidence for an
    /// arbitrary named bound is inconclusive.
    pub fn check(
        name: &str,
        copy: impl FnOnce() -> bool,
        sized: impl FnOnce() -> bool,
        declared: impl FnOnce() -> bool,
    ) -> Option<bool> {
        match name {
            "Sized" => Some(sized()),
            "Copy" => Some(copy() || declared()),
            _ => declared().then_some(true),
        }
    }
}

impl ContainNoType {
    pub fn check(found: Contains) -> Option<bool> {
        match found {
            Contains::Yes => Some(false),
            Contains::No => Some(true),
            Contains::Maybe => None,
        }
    }
}

impl RefSend {
    pub fn check(unsynchronized: Contains) -> Option<bool> {
        ContainNoType::check(unsynchronized)
    }
}

impl NoRawPtr {
    pub fn check(raw_pointer: Contains) -> Option<bool> {
        ContainNoType::check(raw_pointer)
    }
}

impl NoInternalMut {
    pub fn check(plain_write: bool, atomic_update: impl FnOnce() -> bool) -> bool {
        !plain_write && !atomic_update()
    }
}

impl UniInternalMut {
    pub fn check(
        plain_write: bool,
        atomic_update: impl FnOnce() -> bool,
        clonable: impl FnOnce() -> bool,
    ) -> bool {
        !NoInternalMut::check(plain_write, atomic_update) && !clonable()
    }
}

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
