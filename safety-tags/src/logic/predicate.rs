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

    /// Forms for which the VM can also use provenance and alignment facts.
    pub const NON_ZERO: Self = Self::Address(Comparison::Ne(0));
    pub const ALIGNED: Self = Self::Remainder(Comparison::Eq(0));
}

// Validate the body against its formal parameters at compile time. Matching
// the actual names prevents a typo from silently selecting an argument.
macro_rules! definition {
    ([$($forms:tt)*] $meaning:literal) => { (None, $meaning) };
    ([($p:ident: Target)] { addr($value:ident) $op:tt $n:literal }) => {{
        macro_rules! bind { ($p) => { AddressPredicate::Address }; }
        (
            Some(bind!($value)(definition!(@cmp $op $n))),
            concat!("{0} as usize ", stringify!($op), " ", stringify!($n)),
        )
    }};
    ([($p:ident: Target, $t:ident: Ty)] {
        addr($value:ident) % align_of($ty:ident) $op:tt $n:literal
    }) => {{
        macro_rules! bind { ($p, $t) => { AddressPredicate::Remainder }; }
        (
            Some(bind!($value, $ty)(definition!(@cmp $op $n))),
            concat!("({0} as usize) % align_of::<{1}>() ", stringify!($op), " ", stringify!($n)),
        )
    }};
    (@cmp == $n:literal) => { $crate::predicate::Comparison::Eq($n) };
    (@cmp != $n:literal) => { $crate::predicate::Comparison::Ne($n) };
}

pub(crate) use definition;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn comparison_and_operands_come_from_the_body() {
        assert_eq!(
            definition!([(ptr: Target)] { addr(ptr) == 8 }),
            (
                Some(AddressPredicate::Address(Comparison::Eq(8))),
                "{0} as usize == 8"
            )
        );
        assert_eq!(
            definition!([(ptr: Target, U: Ty)] { addr(ptr) % align_of(U) != 1 }),
            (
                Some(AddressPredicate::Remainder(Comparison::Ne(1))),
                "({0} as usize) % align_of::<{1}>() != 1"
            )
        );
    }
}
