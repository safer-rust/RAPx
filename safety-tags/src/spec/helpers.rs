//! Helpers shared by multiple safety properties.

use super::PropertyKind;
use crate::predicate::AddressPredicate;

impl PropertyKind {
    /// Interpret the same address predicate for assumptions and proof obligations.
    pub const fn addr_predicate(self) -> Option<AddressPredicate> {
        match self {
            Self::Null => Some(AddressPredicate::ZERO),
            Self::NonNull => Some(AddressPredicate::NON_ZERO),
            Self::Align => Some(AddressPredicate::ALIGNED),
            _ => None,
        }
    }
}
