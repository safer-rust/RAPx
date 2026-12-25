use super::{ContainNoType, Contains, NoRawPtr};

impl NoRawPtr {
    pub fn check(raw_pointer: Contains) -> Option<bool> {
        ContainNoType::check(raw_pointer)
    }
}
