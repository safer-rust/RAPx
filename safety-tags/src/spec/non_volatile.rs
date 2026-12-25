use super::NonVolatile;

impl NonVolatile {
    /// Accepts the precondition without inspecting memory or tracking volatile accesses.
    pub const fn check_nothing() -> bool {
        // TODO: Replace this assumption with a check over volatile access evidence.
        true
    }
}
