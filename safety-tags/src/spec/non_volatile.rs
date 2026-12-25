use super::NonVolatile;

impl NonVolatile {
    /// Explicit model assumption until volatile accesses are tracked.
    pub const ASSUMED: bool = true;
}
