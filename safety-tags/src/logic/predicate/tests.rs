use super::*;

#[test]
fn comparison_and_operands_come_from_the_body() {
    assert_eq!(
        definition!([(ptr: Target)] { addr(ptr) == 8 }),
        (
            Some(AddressPredicate::Address(Comparison::Eq(8))),
            "addr({0}) == 8"
        )
    );
    assert_eq!(
        definition!([(ptr: Target, U: Ty)] { addr(ptr) % align_of(U) != 1 }),
        (
            Some(AddressPredicate::Remainder(Comparison::Ne(1))),
            "addr({0}) % align_of({1}) != 1"
        )
    );
}
