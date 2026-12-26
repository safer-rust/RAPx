use super::{ContainNoType, Contains, RefSend};

impl RefSend {
    /// Checked when shared access requires all interior mutation to be synchronized.
    pub fn check(unsynchronized: Contains) -> Option<bool> {
        ContainNoType::check(unsynchronized)
    }
}

impl<T: Copy + Eq, D, R> super::RefSendArgs<'_, T, D, R> {
    pub(super) fn check_facts(&self, facts: Contains) -> Option<bool> {
        RefSend::check(facts)
    }
}
