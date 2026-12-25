use super::{ContainNoType, Contains};

impl ContainNoType {
    pub fn check(found: Contains) -> Option<bool> {
        match found {
            Contains::Yes => Some(false),
            Contains::No => Some(true),
            Contains::Maybe => None,
        }
    }
}
