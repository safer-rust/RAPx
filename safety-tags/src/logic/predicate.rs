//! Typed address predicates compiled from built-in tag declarations.
//! The target is argument zero. A remainder uses the alignment of type argument one.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Comparison {
    Eq(u64),
    Ne(u64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AddressPredicate {
    Address(Comparison),
    Remainder(Comparison),
}

/// Additional arithmetic needed to evaluate a pointer predicate.
pub trait AddressLogic: crate::formula::Logic {
    fn constant(&self, value: u64) -> Self::Int;
    fn remainder(&self, address: &Self::Int, alignment: &Self::Int) -> Self::Int;
}

impl AddressPredicate {
    /// Interpret the declared comparison for both assumptions and obligations.
    /// Only a remainder needs a resolved, positive alignment.
    pub fn evaluate<D: AddressLogic>(
        self,
        d: &D,
        address: &D::Int,
        alignment: Option<&D::Int>,
    ) -> Option<D::Bool>
    where
        D::Bool: std::ops::Not<Output = D::Bool>,
    {
        let remainder;
        let (lhs, op) = match self {
            Self::Address(cmp) => (address, cmp),
            Self::Remainder(cmp) => {
                remainder = d.remainder(address, alignment?);
                (&remainder, cmp)
            }
        };
        Some(match op {
            Comparison::Eq(n) => d.equal(lhs, &d.constant(n)),
            Comparison::Ne(n) => !d.equal(lhs, &d.constant(n)),
        })
    }

    pub const ZERO: Self = Self::Address(Comparison::Eq(0));

    /// Forms for which the VM can also use provenance and alignment facts.
    pub const NON_ZERO: Self = Self::Address(Comparison::Ne(0));
    pub const ALIGNED: Self = Self::Remainder(Comparison::Eq(0));
}
