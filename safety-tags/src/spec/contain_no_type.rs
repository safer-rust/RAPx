use super::{ContainNoType, Contains, NoRawPtr};

impl ContainNoType {
    /// Checked when a type must exclude a set of named types. Unresolved fields yield no verdict.
    pub fn check(found: Contains) -> Option<bool> {
        match found {
            Contains::Yes => Some(false),
            Contains::No => Some(true),
            Contains::Maybe => None,
        }
    }
}

impl NoRawPtr {
    /// Checked when a type must contain no raw pointers, including nested fields.
    pub fn check(raw_pointer: Contains) -> Option<bool> {
        ContainNoType::check(raw_pointer)
    }
}

impl<T: Copy + Eq, D, R> super::ContainNoTypeArgs<'_, T, D, R> {
    pub(super) fn check_facts(&self, facts: Contains) -> Option<bool> {
        ContainNoType::check(facts)
    }
}

impl<T: Copy + Eq, D, R> super::NoRawPtrArgs<'_, T, D, R> {
    pub(super) fn check_facts(&self, facts: Contains) -> Option<bool> {
        NoRawPtr::check(facts)
    }
}
