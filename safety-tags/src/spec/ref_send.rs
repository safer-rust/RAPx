use super::{ContainNoType, RefSend};

impl RefSend {
    /// Checked when shared access requires all interior mutation to be synchronized.
    pub fn check(evidence: super::RefSendEvidence) -> Option<bool> {
        ContainNoType::check(evidence)
    }
}

impl<T: Copy + Eq, D, R> super::RefSendArgs<'_, T, D, R> {
    pub(super) fn check_evidence(&self, evidence: super::RefSendEvidence) -> Option<bool> {
        RefSend::check(evidence)
    }
}
