use super::{ContainNoType, Contains, NoRawPtr};

impl NoRawPtr {
    /// Checked when a type must contain no raw pointers, including nested fields.
    pub fn check(raw_pointer: Contains) -> Option<bool> {
        ContainNoType::check(raw_pointer)
    }
}
