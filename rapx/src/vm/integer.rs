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
    Context, DeclKind,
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

    pub(crate) fn min<'z3>(self, ctx: &'z3 Context) -> Int<'z3> {
        if self.signed {
            let minimum = if self.bits == 128 {
                i128::MIN
            } else {
                -(1_i128 << (self.bits - 1))
            };
            Int::from_str(ctx, &minimum.to_string()).expect("integer numeral")
        } else {
            Int::from_u64(ctx, 0)
        }
    }

    pub(crate) fn max<'z3>(self, ctx: &'z3 Context) -> Int<'z3> {
        let maximum = if self.signed {
            (1_u128 << (self.bits - 1)) - 1
        } else if self.bits == 128 {
            u128::MAX
        } else {
            (1_u128 << self.bits) - 1
        };
        Int::from_str(ctx, &maximum.to_string()).expect("integer numeral")
    }

    pub(crate) fn modulus<'z3>(self, ctx: &'z3 Context) -> Int<'z3> {
        let unsigned = Self {
            signed: false,
            ..self
        };
        Int::add(ctx, &[&unsigned.max(ctx), &Int::from_u64(ctx, 1)])
    }

    /// Interpret the low `bits` bits of an arbitrary mathematical integer.
    pub(crate) fn wrap<'z3>(self, ctx: &'z3 Context, raw: &Int<'z3>) -> Int<'z3> {
        let modulus = self.modulus(ctx);
        let wrapped = raw.modulo(&modulus);
        if self.signed {
            wrapped
                .gt(&self.max(ctx))
                .ite(&Int::sub(ctx, &[&wrapped, &modulus]), &wrapped)
        } else {
            wrapped
        }
    }

    /// Return the condition that a value fits this integer layout.
    pub(crate) fn in_range<'z3>(self, ctx: &'z3 Context, value: &Int<'z3>) -> Bool<'z3> {
        Bool::and(ctx, &[&value.ge(&self.min(ctx)), &value.le(&self.max(ctx))])
    }

    pub(crate) fn bitnot<'z3>(self, ctx: &'z3 Context, value: &Int<'z3>) -> Int<'z3> {
        // The complement of a signed value is -1 - x, including for MIN.
        let all_ones = if self.signed {
            Int::from_i64(ctx, -1)
        } else {
            self.max(ctx)
        };
        Int::sub(ctx, &[&all_ones, &self.wrap(ctx, value)])
    }

    /// Apply one of MIR's `BitAnd`, `BitOr`, or `BitXor` operations.
    pub(crate) fn bitwise<'z3>(self, op: BinOp, lhs: &Int<'z3>, rhs: &Int<'z3>) -> Int<'z3> {
        // A low-bit mask is a remainder even when the input needs wrapping.
        // Keep this common operation in integer arithmetic alongside bounds.
        if !self.signed && op == BinOp::BitAnd {
            for (value, mask) in [(lhs, rhs), (rhs, lhs)] {
                if let Some(mask) = mask.simplify().as_u64() {
                    let bits = mask.trailing_ones();
                    if bits <= u32::from(self.bits) && mask.count_ones() == bits {
                        let modulus = Int::from_u64(value.get_ctx(), mask) + 1_u64;
                        return value.modulo(&modulus);
                    }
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
    pub(crate) fn shift<'z3>(self, op: BinOp, lhs: &Int<'z3>, rhs: &Int<'z3>) -> Int<'z3> {
        // Constant shifts stay linear. Wrap before unsigned division and
        // after multiplication to match the machine width.
        if !self.signed
            && let Some(k) = rhs.simplify().as_u64()
            && k < u64::from(self.bits)
        {
            let ctx = lhs.get_ctx();
            let factor = Int::from_str(ctx, &(1_u128 << k).to_string()).expect("integer numeral");
            return match op {
                BinOp::Shr | BinOp::ShrUnchecked => self.wrap(ctx, lhs).div(&factor),
                BinOp::Shl | BinOp::ShlUnchecked => self.wrap(ctx, &Int::mul(ctx, &[lhs, &factor])),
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

fn unsigned_bitvector<'z3>(value: &Int<'z3>) -> Option<BV<'z3>> {
    if value.decl().kind() != DeclKind::BV2INT {
        return None;
    }
    value.nth_child(0)?.as_bv()
}

/// Recognize nonnegative Z3 integer terms without a solver query.
/// Covers nonnegative literals, unsigned BV-to-Int conversions, modulo by a
/// positive literal, and sums, products, or branches built from such terms.
/// `depth` bounds recursion; callers omit a redundant `value >= 0` constraint.
pub(crate) fn boost_known_nonnegative(value: &Int<'_>, depth: usize) -> bool {
    if depth == 0 {
        return false;
    }
    let child = |index| value.nth_child(index)?.as_int();
    match value.decl().kind() {
        DeclKind::ANUM => value.as_u64().is_some() || value.to_string().parse::<u128>().is_ok(),
        DeclKind::BV2INT => unsigned_bitvector(value).is_some(),
        DeclKind::MOD => child(1).is_some_and(|divisor| {
            let divisor = divisor.simplify();
            if divisor.decl().kind() != DeclKind::ANUM {
                return false;
            }
            divisor
                .as_u64()
                .map(u128::from)
                .or_else(|| divisor.to_string().parse().ok())
                .is_some_and(|divisor| divisor > 0)
        }),
        DeclKind::ADD | DeclKind::MUL => (0..value.num_children()).all(|index| {
            child(index).is_some_and(|term| boost_known_nonnegative(&term, depth - 1))
        }),
        DeclKind::ITE => [1, 2].into_iter().all(|index| {
            child(index).is_some_and(|term| boost_known_nonnegative(&term, depth - 1))
        }),
        _ => false,
    }
}

/// A zero test on an unsigned BV-to-Int conversion is a BV equality. Keeping
/// it in BV avoids introducing integer arithmetic for a bitwise result.
pub(crate) fn boost_integer_eq<'z3>(lhs: &Int<'z3>, rhs: &Int<'z3>) -> Bool<'z3> {
    let bv = if rhs.as_u64() == Some(0) {
        unsigned_bitvector(lhs)
    } else if lhs.as_u64() == Some(0) {
        unsigned_bitvector(rhs)
    } else {
        None
    };
    match bv {
        Some(bits) => bits._eq(&BV::from_u64(bits.get_ctx(), 0, bits.get_size())),
        None => lhs._eq(rhs),
    }
}

/// Select an ITE arm when its guard or 0/1 flag is asserted on this path.
pub(crate) fn boost_known_ite_arm<'z3>(
    term: &Int<'z3>,
    assertions: &[Bool<'z3>],
) -> Option<Int<'z3>> {
    if term.decl().kind() != DeclKind::ITE {
        return None;
    }
    let guard = term.nth_child(0)?.as_bool()?;
    let zero = Int::from_u64(term.get_ctx(), 0);
    let one = Int::from_u64(term.get_ctx(), 1);
    let flag = guard.ite(&one, &zero);
    for assertion in assertions.iter().rev() {
        if *assertion == guard
            || *assertion == flag._eq(&one)
            || *assertion == flag._eq(&zero).not()
        {
            return term.nth_child(1)?.as_int();
        }
        if *assertion == guard.not()
            || *assertion == flag._eq(&zero)
            || *assertion == flag._eq(&one).not()
        {
            return term.nth_child(2)?.as_int();
        }
    }
    None
}

pub(crate) struct OverflowResult<'z3> {
    pub(crate) value: Int<'z3>,
    pub(crate) overflow: Bool<'z3>,
}

pub(crate) fn binop_with_overflow<'z3>(
    ctx: &'z3 Context,
    layout: IntLayout,
    op: BinOp,
    lhs: &Int<'z3>,
    rhs: &Int<'z3>,
) -> OverflowResult<'z3> {
    let raw = match op {
        BinOp::AddWithOverflow => Int::add(ctx, &[lhs, rhs]),
        BinOp::SubWithOverflow => Int::sub(ctx, &[lhs, rhs]),
        BinOp::MulWithOverflow => Int::mul(ctx, &[lhs, rhs]),
        _ => unreachable!("expected overflowing arithmetic: {op:?}"),
    };
    let overflow = layout.in_range(ctx, &raw).not().simplify();
    // Expose the unwrapped result on the no-overflow arm. A MIR overflow
    // assertion can then eliminate the expensive word-size remainder.
    let value = match overflow.as_bool() {
        Some(false) => raw,
        Some(true) => layout.wrap(ctx, &raw).simplify(),
        None => overflow.ite(&layout.wrap(ctx, &raw), &raw),
    };
    OverflowResult { value, overflow }
}

/// Rust signed division rounds toward zero; the remainder follows the dividend.
///
/// The caller handles division by zero and `MIN / -1` / `MIN % -1` definedness.
/// This helper adds no assumptions and does not normalize an invalid quotient.
pub(crate) fn signed_div_rem<'z3>(
    ctx: &'z3 Context,
    lhs: &Int<'z3>,
    rhs: &Int<'z3>,
) -> (Int<'z3>, Int<'z3>) {
    let zero = Int::from_u64(ctx, 0);
    let lhs_negative = lhs.lt(&zero);
    let rhs_negative = rhs.lt(&zero);
    let lhs_abs = lhs_negative.ite(&(-lhs.clone()), lhs);
    let rhs_abs = rhs_negative.ite(&(-rhs.clone()), rhs);
    let magnitude = lhs_abs.div(&rhs_abs);
    let quotient = lhs_negative
        .xor(&rhs_negative)
        .ite(&(-magnitude.clone()), &magnitude);
    let remainder = Int::sub(ctx, &[lhs, &Int::mul(ctx, &[&quotient, rhs])]);
    (quotient, remainder)
}

pub(crate) fn u128_term<'z3>(ctx: &'z3 Context, value: u128) -> Int<'z3> {
    if let Ok(value) = u64::try_from(value) {
        Int::from_u64(ctx, value)
    } else {
        Int::from_str(ctx, &value.to_string()).expect("u128 is a valid Z3 numeral")
    }
}

impl<'z3, 'tcx> VmExecutor<'z3, 'tcx> {
    fn bool_as_int(&self, cond: &Bool<'z3>) -> Int<'z3> {
        cond.ite(&self.int(1), &self.int(0))
    }

    /// Evaluate remaining MIR binary operations as Z3 integer terms.
    /// The caller handles checked arithmetic, pointer offsets, division,
    /// remainder, and bitwise operations before reaching this function.
    pub(crate) fn eval_binary_term(&self, op: BinOp, lhs: &Int<'z3>, rhs: &Int<'z3>) -> Int<'z3> {
        match op {
            BinOp::Add | BinOp::AddUnchecked => Int::add(self.z3_ctx, &[lhs, rhs]),
            BinOp::Sub | BinOp::SubUnchecked => {
                // Preserve unary negation for `ptr.sub(n)` offset recovery.
                if lhs.as_u64() == Some(0) {
                    -rhs.clone()
                } else {
                    Int::sub(self.z3_ctx, &[lhs, rhs])
                }
            }
            BinOp::Mul | BinOp::MulUnchecked => Int::mul(self.z3_ctx, &[lhs, rhs]),
            BinOp::Eq => self.bool_as_int(&lhs._eq(rhs)),
            BinOp::Ne => self.bool_as_int(&lhs._eq(rhs).not()),
            BinOp::Lt => self.bool_as_int(&lhs.lt(rhs)),
            BinOp::Le => self.bool_as_int(&lhs.le(rhs)),
            BinOp::Gt => self.bool_as_int(&lhs.gt(rhs)),
            BinOp::Ge => self.bool_as_int(&lhs.ge(rhs)),
            _ => Int::fresh_const(self.z3_ctx, "binop"),
        }
    }

    pub(crate) fn integer_limits(
        &self,
        ty: Ty<'tcx>,
    ) -> Option<(Int<'z3>, Int<'z3>, Int<'z3>, bool)> {
        let layout = self.integer_layout(ty)?;
        Some((
            layout.min(self.z3_ctx),
            layout.max(self.z3_ctx),
            layout.modulus(self.z3_ctx),
            layout.signed,
        ))
    }

    pub(crate) fn wrap_integer_term(&self, ty: Ty<'tcx>, raw: &Int<'z3>) -> Int<'z3> {
        let Some(layout) = self.integer_layout(ty) else {
            return raw.clone();
        };
        let min = layout.min(self.z3_ctx);
        let max = layout.max(self.z3_ctx);
        if self.path_implies(&raw.ge(&min)) && self.path_implies(&raw.le(&max)) {
            return raw.clone();
        }
        layout.wrap(self.z3_ctx, raw)
    }

    /// A nonnegative integer literal in this VM's Z3 context.
    pub(crate) fn int(&self, value: u64) -> Int<'z3> {
        Int::from_u64(self.z3_ctx, value)
    }

    /// Target `isize::MAX` in this VM's Z3 context.
    pub(crate) fn isize_max(&self) -> Int<'z3> {
        let pointer_bits = self.tcx.data_layout.pointer_size().bits() as u16;
        IntLayout::new(pointer_bits, true)
            .expect("supported pointer width")
            .max(self.z3_ctx)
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
    pub(crate) fn scalar_bits_term(&self, ty: Ty<'tcx>, bits: u128) -> Option<Int<'z3>> {
        if matches!(ty.kind(), TyKind::Int(_) | TyKind::Uint(_)) {
            return self.integer_layout(ty).map(|layout| {
                layout
                    .wrap(self.z3_ctx, &u128_term(self.z3_ctx, bits))
                    .simplify()
            });
        }
        let bytes = self.size_of_ty(ty);
        if bytes == 0 || bytes > 16 {
            return None;
        }
        if bytes == 16 {
            return Some(u128_term(self.z3_ctx, bits));
        }
        u64::try_from(bits).ok().map(|unsigned| self.int(unsigned))
    }

    /// Encode a variant's discriminant as a Z3 integer.
    pub(crate) fn variant_discriminant_term(
        &self,
        ty: Ty<'tcx>,
        variant: VariantIdx,
    ) -> Option<Int<'z3>> {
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
    pub(crate) fn fresh_integer_input(&mut self, prefix: &str, ty: Ty<'tcx>) -> Int<'z3> {
        let term = Int::fresh_const(self.z3_ctx, prefix);
        self.constrain_integer_input(&term, ty);
        term
    }

    pub(crate) fn constrain_integer_input(&mut self, term: &Int<'z3>, ty: Ty<'tcx>) {
        if let Some(layout) = self.integer_layout(ty) {
            self.push_path_constraint(layout.in_range(self.z3_ctx, term));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use z3::Config;

    #[test]
    fn unsigned_masks_and_constant_shifts_match_machine_bits() {
        let ctx = Context::new(&Config::new());
        for width in [8, 32, 64, 128] {
            let layout = IntLayout::new(width, false).unwrap();
            let bits = u32::from(width);
            for input in [-257, -1, 0, 1, 255, 256, i64::MAX] {
                let x = Int::from_i64(&ctx, input);
                let bv = BV::from_int(&x, bits);
                for amount in [0, 1, 5, u64::from(width - 1)] {
                    let k = Int::from_u64(&ctx, amount);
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
                for mask in [0, 1, 31, 42, 255, u64::MAX] {
                    let m = Int::from_u64(&ctx, mask);
                    let expected = bv.bvand(&BV::from_int(&m, bits)).to_int(false).simplify();
                    assert_eq!(layout.bitwise(BinOp::BitAnd, &x, &m).simplify(), expected);
                    assert_eq!(layout.bitwise(BinOp::BitAnd, &m, &x).simplify(), expected);
                }
            }
        }
    }
}
