use super::{ContainNoType, Contains, RefSend};

impl RefSend {
    /// Checked when shared access requires all interior mutation to be synchronized.
    pub fn check(unsynchronized: Contains) -> Option<bool> {
        ContainNoType::check(unsynchronized)
    }
}
