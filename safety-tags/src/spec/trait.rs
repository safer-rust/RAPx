use super::Trait;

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

pub struct TraitEvidence {
    pub copy: bool,
    pub sized: bool,
    pub declared: bool,
}

impl<T: Copy + Eq, D, R> super::TraitArgs<'_, T, D, R> {
    pub(super) fn check_evidence(&self, evidence: TraitEvidence) -> Option<bool> {
        Trait::check(
            self.bound,
            || evidence.copy,
            || evidence.sized,
            || evidence.declared,
        )
    }
}
