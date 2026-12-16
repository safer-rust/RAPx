//! Machine integer semantics, symbolic VM operations, and solver helpers.
//!
//! Stored integer terms are the mathematical interpretation of machine values,
//! including negative signed values. Bit vectors are local to bitwise operations.

use super::state::VmExecutor;
use crate::util::mir_utils;
use rustc_abi::VariantIdx;
use rustc_middle::{
    mir::BinOp,
    ty::{Ty, TyKind},
};
use z3::{
    DeclKind,
    ast::{Ast, BV, Bool, Int},
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct IntLayout {
    pub(crate) signed: bool,
    pub(crate) bits: u16,
}

impl IntLayout {
    pub(crate) fn new(bits: u16, signed: bool) -> Option<Self> {
        (1..=128).contains(&bits).then_some(Self { signed, bits })
    }

    pub(crate) fn min(self) -> Int {
        if self.signed {
            let minimum = if self.bits == 128 {
                i128::MIN
            } else {
                -(1_i128 << (self.bits - 1))
            };
            Int::from_i128(minimum)
        } else {
            Int::from_u64(0)
        }
    }

    pub(crate) fn max(self) -> Int {
        let maximum = if self.signed {
            (1_u128 << (self.bits - 1)) - 1
        } else if self.bits == 128 {
            u128::MAX
        } else {
            (1_u128 << self.bits) - 1
        };
        Int::from_u128(maximum)
    }

    pub(crate) fn modulus(self) -> Int {
        let unsigned = Self {
            signed: false,
            ..self
        };
        Int::add(&[&unsigned.max(), &Int::from_u64(1)])
    }

    /// Interpret the low `bits` bits of an arbitrary mathematical integer.
    pub(crate) fn wrap(self, raw: &Int) -> Int {
        let modulus = self.modulus();
        let wrapped = raw.modulo(&modulus);
        if self.signed {
            wrapped
                .gt(&self.max())
                .ite(&Int::sub(&[&wrapped, &modulus]), &wrapped)
        } else {
            wrapped
        }
    }

    /// Return the condition that a value fits this integer layout.
    pub(crate) fn in_range(self, value: &Int) -> Bool {
        Bool::and(&[&value.ge(&self.min()), &value.le(&self.max())])
    }

    pub(crate) fn bitnot(self, value: &Int) -> Int {
        // The complement of a signed value is -1 - x, including for MIN.
        let all_ones = if self.signed {
            Int::from_i64(-1)
        } else {
            self.max()
        };
        Int::sub(&[&all_ones, &self.wrap(value)])
    }

    /// Apply one of MIR's `BitAnd`, `BitOr`, or `BitXor` operations.
    pub(crate) fn bitwise(self, op: BinOp, lhs: &Int, rhs: &Int) -> Int {
        // A contiguous unsigned mask is a bit extraction. Using integer
        // division and remainder avoids mixing bit vectors into bounds queries.
        if !self.signed && op == BinOp::BitAnd {
            for (value, mask) in [(lhs, rhs), (rhs, lhs)] {
                let Some(mask) = mask.simplify().as_u64() else {
                    continue;
                };

                if mask == 0 {
                    return Int::from_u64(0);
                }
                let shift = mask.trailing_zeros();
                let ones = mask >> shift;
                if u64::BITS - mask.leading_zeros() <= u32::from(self.bits)
                    && ones.count_ones() == ones.trailing_ones()
                {
                    let modulus = Int::from_u64(ones) + 1_u64;
                    if shift == 0 {
                        return value.modulo(&modulus);
                    }
                    let factor = Int::from_u64(1_u64 << shift);
                    return value.div(&factor).modulo(&modulus) * factor;
                }
            }
        }
        let left = BV::from_int(lhs, u32::from(self.bits));
        let right = BV::from_int(rhs, u32::from(self.bits));
        match op {
            BinOp::BitAnd => left.bvand(&right),
            BinOp::BitOr => left.bvor(&right),
            BinOp::BitXor => left.bvxor(&right),
            _ => unreachable!("non-bitwise operation: {op:?}"),
        }
        .to_int(self.signed)
    }

    /// Shift a machine integer by an amount already known to be below its width.
    pub(crate) fn shift(self, op: BinOp, lhs: &Int, rhs: &Int) -> Int {
        // Constant shifts stay linear. Wrap before unsigned division and
        // after multiplication to match the machine width.
        if !self.signed
            && let Some(k) = rhs.simplify().as_u64()
            && k < u64::from(self.bits)
        {
            let factor = Int::from_u128(1_u128 << k);
            return match op {
                BinOp::Shr | BinOp::ShrUnchecked => self.wrap(lhs).div(&factor),
                BinOp::Shl | BinOp::ShlUnchecked => self.wrap(&Int::mul(&[lhs, &factor])),
                _ => unreachable!("non-shift operation: {op:?}"),
            };
        }
        let value = BV::from_int(lhs, u32::from(self.bits));
        let amount = BV::from_int(rhs, u32::from(self.bits));
        match op {
            BinOp::Shl | BinOp::ShlUnchecked => value.bvshl(&amount),
            BinOp::Shr | BinOp::ShrUnchecked if self.signed => value.bvashr(&amount),
            BinOp::Shr | BinOp::ShrUnchecked => value.bvlshr(&amount),
            _ => unreachable!("non-shift operation: {op:?}"),
        }
        .to_int(self.signed)
    }
}

fn unsigned_bitvector(value: &Int) -> Option<BV> {
    if value.decl().kind() != DeclKind::Bv2int {
        return None;
    }
    value.nth_child(0)?.as_bv()
}

/// Recognize nonnegative Z3 integer terms without a solver query.
/// Covers nonnegative literals, unsigned BV-to-Int conversions, modulo by a
/// positive literal, and sums, products, or branches built from such terms.
/// `depth` bounds recursion; callers omit a redundant `value >= 0` constraint.
pub(crate) fn boost_known_nonnegative(value: &Int, depth: usize) -> bool {
    if depth == 0 {
        return false;
    }
    let child = |index| value.nth_child(index)?.as_int();
    match value.decl().kind() {
        DeclKind::Anum => value.as_u64().is_some() || value.to_string().parse::<u128>().is_ok(),
        DeclKind::Bv2int => unsigned_bitvector(value).is_some(),
        DeclKind::Mod => child(1).is_some_and(|divisor| {
            let divisor = divisor.simplify();
            if divisor.decl().kind() != DeclKind::Anum {
                return false;
            }
            divisor
                .as_u64()
                .map(u128::from)
                .or_else(|| divisor.to_string().parse().ok())
                .is_some_and(|divisor| divisor > 0)
        }),
        DeclKind::Add | DeclKind::Mul => (0..value.num_children()).all(|index| {
            child(index).is_some_and(|term| boost_known_nonnegative(&term, depth - 1))
        }),
        DeclKind::Ite => [1, 2].into_iter().all(|index| {
            child(index).is_some_and(|term| boost_known_nonnegative(&term, depth - 1))
        }),
        _ => false,
    }
}

/// A zero test on an unsigned BV-to-Int conversion is a BV equality. Keeping
/// it in BV avoids introducing integer arithmetic for a bitwise result.
pub(crate) fn boost_integer_eq(lhs: &Int, rhs: &Int) -> Bool {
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

/// Select an ITE arm when its guard or 0/1 flag is asserted on this path.
pub(crate) fn boost_known_ite_arm(term: &Int, assertions: &[Bool]) -> Option<Int> {
    if term.decl().kind() != DeclKind::Ite {
        return None;
    }
    let guard = term.nth_child(0)?.as_bool()?;
    let zero = Int::from_u64(0);
    let one = Int::from_u64(1);
    let flag = guard.ite(&one, &zero);
    for assertion in assertions.iter().rev() {
        if *assertion == guard || *assertion == flag.eq(&one) || *assertion == flag.eq(&zero).not()
        {
            return term.nth_child(1)?.as_int();
        }
        if *assertion == guard.not()
            || *assertion == flag.eq(&zero)
            || *assertion == flag.eq(&one).not()
        {
            return term.nth_child(2)?.as_int();
        }
    }
    None
}

pub(crate) struct OverflowResult {
    pub(crate) value: Int,
    pub(crate) overflow: Bool,
}

pub(crate) fn binop_with_overflow(
    layout: IntLayout,
    op: BinOp,
    lhs: &Int,
    rhs: &Int,
) -> OverflowResult {
    let raw = match op {
        BinOp::AddWithOverflow => Int::add(&[lhs, rhs]),
        BinOp::SubWithOverflow => Int::sub(&[lhs, rhs]),
        BinOp::MulWithOverflow => Int::mul(&[lhs, rhs]),
        _ => unreachable!("expected overflowing arithmetic: {op:?}"),
    };
    let overflow = layout.in_range(&raw).not().simplify();
    // Expose the unwrapped result on the no-overflow arm. A MIR overflow
    // assertion can then eliminate the expensive word-size remainder.
    let value = match overflow.as_bool() {
        Some(false) => raw,
        Some(true) => layout.wrap(&raw).simplify(),
        None => overflow.ite(&layout.wrap(&raw), &raw),
    };
    OverflowResult { value, overflow }
}

/// Rust signed division rounds toward zero; the remainder follows the dividend.
///
/// The caller handles division by zero and `MIN / -1` / `MIN % -1` definedness.
/// This helper adds no assumptions and does not normalize an invalid quotient.
pub(crate) fn signed_div_rem(lhs: &Int, rhs: &Int) -> (Int, Int) {
    let zero = Int::from_u64(0);
    let lhs_negative = lhs.lt(&zero);
    let rhs_negative = rhs.lt(&zero);
    let lhs_abs = lhs_negative.ite(&(-lhs.clone()), lhs);
    let rhs_abs = rhs_negative.ite(&(-rhs.clone()), rhs);
    let magnitude = lhs_abs.div(&rhs_abs);
    let quotient = lhs_negative
        .xor(&rhs_negative)
        .ite(&(-magnitude.clone()), &magnitude);
    let remainder = Int::sub(&[lhs, &Int::mul(&[&quotient, rhs])]);
    (quotient, remainder)
}

pub(crate) fn u128_term(value: u128) -> Int {
    if let Ok(value) = u64::try_from(value) {
        Int::from_u64(value)
    } else {
        Int::from_u128(value)
    }
}

impl<'tcx> VmExecutor<'tcx> {
    fn bool_as_int(&self, cond: &Bool) -> Int {
        cond.ite(&self.int(1), &self.int(0))
    }

    /// Evaluate remaining MIR binary operations as Z3 integer terms.
    /// The caller handles checked arithmetic, pointer offsets, division,
    /// remainder, and bitwise operations before reaching this function.
    pub(crate) fn eval_binary_term(&self, op: BinOp, lhs: &Int, rhs: &Int) -> Int {
        match op {
            BinOp::Add | BinOp::AddUnchecked => Int::add(&[lhs, rhs]),
            BinOp::Sub | BinOp::SubUnchecked => {
                // Preserve unary negation for `ptr.sub(n)` offset recovery.
                if lhs.as_u64() == Some(0) {
                    -rhs.clone()
                } else {
                    Int::sub(&[lhs, rhs])
                }
            }
            BinOp::Mul | BinOp::MulUnchecked => Int::mul(&[lhs, rhs]),
            BinOp::Eq => self.bool_as_int(&lhs.eq(rhs)),
            BinOp::Ne => self.bool_as_int(&lhs.eq(rhs).not()),
            BinOp::Lt => self.bool_as_int(&lhs.lt(rhs)),
            BinOp::Le => self.bool_as_int(&lhs.le(rhs)),
            BinOp::Gt => self.bool_as_int(&lhs.gt(rhs)),
            BinOp::Ge => self.bool_as_int(&lhs.ge(rhs)),
            _ => Int::fresh_const("binop"),
        }
    }

    pub(crate) fn integer_limits(&self, ty: Ty<'tcx>) -> Option<(Int, Int, Int, bool)> {
        let layout = self.integer_layout(ty)?;
        Some((layout.min(), layout.max(), layout.modulus(), layout.signed))
    }

    pub(crate) fn wrap_integer_term(&self, ty: Ty<'tcx>, raw: &Int) -> Int {
        let Some(layout) = self.integer_layout(ty) else {
            return raw.clone();
        };
        // Keeping the unwrapped term is optional. If proving its range is
        // expensive, use the exact modular expression.
        if self.path_implies_with(&layout.in_range(raw), super::solver::check_range_probe) {
            return raw.clone();
        }
        layout.wrap(raw)
    }

    /// A nonnegative integer literal in this VM's Z3 context.
    pub(crate) fn int(&self, value: u64) -> Int {
        Int::from_u64(value)
    }

    /// Target `isize::MAX` in this VM's Z3 context.
    pub(crate) fn isize_max(&self) -> Int {
        let pointer_bits = self.tcx.data_layout.pointer_size().bits() as u16;
        IntLayout::new(pointer_bits, true)
            .expect("supported pointer width")
            .max()
    }

    /// Resolve integer width from the analysis target, including `isize`/`usize`.
    pub(crate) fn integer_layout(&self, ty: Ty<'tcx>) -> Option<IntLayout> {
        let signed = match ty.kind() {
            TyKind::Int(_) => true,
            TyKind::Uint(_) => false,
            _ => return None,
        };
        let (_, bytes) =
            mir_utils::type_layout(self.tcx, self.path_state.current_frame.current_def_id, ty)?;
        let bits = u16::try_from(bytes.checked_mul(8)?).ok()?;
        IntLayout::new(bits, signed)
    }

    /// Convert a scalar's raw bits to a Z3 value using its type's layout.
    pub(crate) fn scalar_bits_term(&self, ty: Ty<'tcx>, bits: u128) -> Option<Int> {
        if matches!(ty.kind(), TyKind::Int(_) | TyKind::Uint(_)) {
            return self
                .integer_layout(ty)
                .map(|layout| layout.wrap(&u128_term(bits)).simplify());
        }
        let bytes = self.size_of_ty(ty);
        if bytes == 0 || bytes > 16 {
            return None;
        }
        if bytes == 16 {
            return Some(u128_term(bits));
        }
        u64::try_from(bits).ok().map(|unsigned| self.int(unsigned))
    }

    /// Encode a variant's discriminant as a Z3 integer.
    pub(crate) fn variant_discriminant_term(
        &self,
        ty: Ty<'tcx>,
        variant: VariantIdx,
    ) -> Option<Int> {
        let TyKind::Adt(adt, _) = ty.kind() else {
            return None;
        };
        if !adt.is_enum() {
            return None;
        }
        let discr = adt.discriminant_for_variant(self.tcx, variant);
        self.scalar_bits_term(discr.ty, discr.val)
    }

    /// Constrain an incoming machine integer at its introduction. The original
    /// symbol keeps this domain after its parameter local is overwritten.
    pub(crate) fn fresh_integer_input(&mut self, prefix: &str, ty: Ty<'tcx>) -> Int {
        let term = Int::fresh_const(prefix);
        self.constrain_integer_input(&term, ty);
        term
    }

    pub(crate) fn constrain_integer_input(&mut self, term: &Int, ty: Ty<'tcx>) {
        if let Some(layout) = self.integer_layout(ty) {
            self.push_path_constraint(layout.in_range(term));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unsigned_masks_and_constant_shifts_match_machine_bits() {
        for width in [8, 32, 64, 128] {
            let layout = IntLayout::new(width, false).unwrap();
            let bits = u32::from(width);
            for input in [-257, -1, 0, 1, 255, 256, i64::MAX] {
                let x = Int::from_i64(input);
                let bv = BV::from_int(&x, bits);
                for amount in [0, 1, 5, u64::from(width - 1)] {
                    let k = Int::from_u64(amount);
                    let shift = BV::from_int(&k, bits);
                    for (op, expected) in [
                        (BinOp::Shl, bv.bvshl(&shift)),
                        (BinOp::Shr, bv.bvlshr(&shift)),
                    ] {
                        assert_eq!(
                            layout.shift(op, &x, &k).simplify(),
                            expected.to_int(false).simplify()
                        );
                    }
                }
                for mask in [
                    0,
                    1,
                    2,
                    31,
                    42,
                    0b11100,
                    128,
                    255,
                    256,
                    1_u64 << 63,
                    u64::MAX,
                ] {
                    let m = Int::from_u64(mask);
                    let expected = bv.bvand(&BV::from_int(&m, bits)).to_int(false).simplify();
                    assert_eq!(layout.bitwise(BinOp::BitAnd, &x, &m).simplify(), expected);
                    assert_eq!(layout.bitwise(BinOp::BitAnd, &m, &x).simplify(), expected);
                }
            }
        }
    }
}
