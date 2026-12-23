//! Layout checks with explicit unknown sizes and representation constraints.

/// Validity of a scalar's bit patterns.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Bits {
    /// Every bit pattern represents a valid value.
    Any,
    /// Only a subset represents valid values, as for bool and char.
    Restricted,
    /// Representation or validity requires more information.
    Unknown,
}
