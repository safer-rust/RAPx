//! Pure integer operations shared by contract evaluation and recursive inference.

use crate::contract::{BinOp, RelOp};
use safety_tags::predicate::{AddressPredicate, Comparison};
use z3::{
    DeclKind,
    ast::{Ast, BV, Bool, Int},
};

/// Division and remainder need proof of a valid divisor in the caller's context.
pub(crate) fn arithmetic(op: BinOp, left: &Int, right: &Int) -> Option<Int> {
    match op {
        BinOp::Add => Some(Int::add(&[left, right])),
        BinOp::Sub => Some(Int::sub(&[left, right])),
        BinOp::Mul => Some(Int::mul(&[left, right])),
        BinOp::Min => Some(left.le(right).ite(left, right)),
        BinOp::Max => Some(left.ge(right).ite(left, right)),
        _ => None,
    }
}

/// Translate the same address predicate for assumptions and proof obligations.
pub(crate) fn address_condition(
    predicate: AddressPredicate,
    address: &Int,
    alignment: Option<&Int>,
) -> Option<Bool> {
    let remainder;
    let (lhs, comparison) = match predicate {
        AddressPredicate::Address(cmp) => (address, cmp),
        AddressPredicate::Remainder(cmp) => {
            remainder = address.rem(alignment?);
            (&remainder, cmp)
        }
    };
    Some(match comparison {
        Comparison::Eq(n) => lhs.eq(Int::from_u64(n)),
        Comparison::Ne(n) => lhs.eq(Int::from_u64(n)).not(),
    })
}

pub(crate) fn compare(op: RelOp, left: &Int, right: &Int) -> Bool {
    op.compare(left, right, integer_eq, |a, b| a.lt(b), |a, b| a.le(b))
}

pub(crate) fn unsigned_bitvector(value: &Int) -> Option<BV> {
    if value.decl().kind() != DeclKind::Bv2int {
        return None;
    }
    value.nth_child(0)?.as_bv()
}

/// A zero test on an unsigned BV-to-Int conversion is a BV equality. Keeping
/// it in BV avoids introducing integer arithmetic for a bitwise result.
fn integer_eq(lhs: &Int, rhs: &Int) -> Bool {
    let bv = if rhs.as_u64() == Some(0) {
        unsigned_bitvector(lhs)
    } else if lhs.as_u64() == Some(0) {
        unsigned_bitvector(rhs)
    } else {
        None
    };
    match bv {
        Some(bits) => bits.eq(&BV::from_u64(0, bits.get_size())),
        None => lhs.eq(rhs),
    }
}
