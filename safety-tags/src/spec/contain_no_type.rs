use super::{ContainNoType, Contains, NoRawPtr};

impl ContainNoType {
    /// Checked when a type must exclude a set of named types. Unresolved fields yield no verdict.
    pub fn check(evidence: super::ContainNoTypeEvidence) -> Option<bool> {
        match evidence {
            Contains::Yes => Some(false),
            Contains::No => Some(true),
            Contains::Maybe => None,
        }
    }
}

impl NoRawPtr {
    /// Checked when a type must contain no raw pointers, including nested fields.
    pub fn check(evidence: super::NoRawPtrEvidence) -> Option<bool> {
        ContainNoType::check(evidence)
    }
}

impl<T: Copy + Eq, D, R> super::ContainNoTypeArgs<'_, T, D, R> {
    pub(super) fn check_evidence(&self, evidence: super::ContainNoTypeEvidence) -> Option<bool> {
        ContainNoType::check(evidence)
    }
}

impl<T: Copy + Eq, D, R> super::NoRawPtrArgs<'_, T, D, R> {
    pub(super) fn check_evidence(&self, evidence: super::NoRawPtrEvidence) -> Option<bool> {
        NoRawPtr::check(evidence)
    }
}
