use super::{ContainNoType, Contains};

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
