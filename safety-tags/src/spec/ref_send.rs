use super::{ContainNoType, Contains, RefSend};

impl RefSend {
    pub fn check(unsynchronized: Contains) -> Option<bool> {
        ContainNoType::check(unsynchronized)
    }
}
