//! Machine integer semantics, symbolic VM operations, and solver helpers.
//!
//! Stored integer terms are the mathematical interpretation of machine values,
//! including negative signed values. Bit vectors are local to bitwise operations.

use super::state::{VmExecutor, VmValue};
use crate::compat::{FxHashSet, MirTerminatorExt};
use crate::util::mir_utils;
use rustc_abi::VariantIdx;
use rustc_middle::{mir::{BinOp, Operand, UnOp}, ty::{Ty, TyKind}};
use z3::{
    AstKind, Config, Context, DeclKind, Params, SatResult, Solver, Tactic,
    ast::{Ast, BV, Bool, Dynamic, Int},
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct IntLayout {
    pub(crate) bits: u16,
    pub(crate) signed: bool,
}

impl IntLayout {
    pub(crate) fn new(bits: u16, signed: bool) -> Option<Self> {
        (1..=128).contains(&bits).then_some(Self { bits, signed })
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
    pub(crate) fn normalize<'z3>(self, ctx: &'z3 Context, raw: &Int<'z3>) -> Int<'z3> {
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

    pub(crate) fn in_domain<'z3>(self, ctx: &'z3 Context, value: &Int<'z3>) -> Bool<'z3> {
        let magnitude_bits = self.bits - u16::from(self.signed);
        if natural_upper_bound(value, 5)
            .is_some_and(|bound| magnitude_bits == 128 || bound < (1_u128 << magnitude_bits))
        {
            return Bool::from_bool(ctx, true);
        }
        Bool::and(ctx, &[&value.ge(&self.min(ctx)), &value.le(&self.max(ctx))])
    }

    /// Decode a scalar's bit pattern, including the full 128-bit range.
    pub(crate) fn from_bits<'z3>(self, ctx: &'z3 Context, bits: u128) -> Int<'z3> {
        self.normalize(ctx, &u128_term(ctx, bits)).simplify()
    }

    pub(crate) fn bitnot<'z3>(self, ctx: &'z3 Context, value: &Int<'z3>) -> Int<'z3> {
        // The complement of a signed value is -1 - x, including for MIN.
        let all_ones = if self.signed {
            Int::from_i64(ctx, -1)
        } else {
            self.max(ctx)
        };
        Int::sub(ctx, &[&all_ones, &self.normalize(ctx, value)])
    }

    pub(crate) fn bitwise<'z3>(
        self,
        ctx: &'z3 Context,
        op: BitwiseOp,
        lhs: &Int<'z3>,
        rhs: &Int<'z3>,
    ) -> Int<'z3> {
        if let Some((value, mask)) = numeral_bits(rhs)
            .map(|mask| (lhs, mask))
            .or_else(|| numeral_bits(lhs).map(|mask| (rhs, mask)))
            && let Some(term) = self.bitwise_constant(ctx, op, value, mask)
        {
            return term;
        }
        let left = BV::from_int(lhs, u32::from(self.bits));
        let right = BV::from_int(rhs, u32::from(self.bits));
        match op {
            BitwiseOp::And => left.bvand(&right),
            BitwiseOp::Or => left.bvor(&right),
            BitwiseOp::Xor => left.bvxor(&right),
        }
        .to_int(self.signed)
    }

    /// Extract the bit runs selected by the constant mask using Int residues.
    /// The run containing the sign bit uses its signed positional weights.
    /// Masks with many runs keep the compact BV encoding.
    fn bitwise_constant<'z3>(
        self,
        ctx: &'z3 Context,
        op: BitwiseOp,
        value: &Int<'z3>,
        mask: u128,
    ) -> Option<Int<'z3>> {
        let word_mask = u128::MAX >> (128 - self.bits);
        let mask = mask & word_mask;
        if mask == 0 {
            return Some(match op {
                BitwiseOp::And => Int::from_u64(ctx, 0),
                _ => self.normalize(ctx, value),
            });
        }
        if mask == word_mask {
            return Some(match op {
                BitwiseOp::And => self.normalize(ctx, value),
                BitwiseOp::Or => self.from_bits(ctx, mask),
                BitwiseOp::Xor => self.bitnot(ctx, value),
            });
        }
        if !matches!(op, BitwiseOp::And) || (mask & !(mask << 1)).count_ones() > 2 {
            return None;
        }

        let mut runs = Vec::new();
        let mut remaining = mask;
        while remaining != 0 {
            let start = remaining.trailing_zeros();
            let width = (remaining >> start).trailing_ones();
            let run_mask = (u128::MAX >> (128 - width)) << start;
            remaining &= !run_mask;
            let stride = u128_term(ctx, 1_u128 << start);
            let end = start + width;
            let run = if end == u32::from(self.bits) {
                // The discarded low bits have the same residue before and
                // after word normalization, including on signed words.
                Int::sub(ctx, &[&self.normalize(ctx, value), &value.modulo(&stride)])
            } else {
                let residue = value.modulo(&u128_term(ctx, 1_u128 << end));
                if start == 0 {
                    residue
                } else if width == 1 {
                    residue.ge(&stride).ite(&stride, &Int::from_u64(ctx, 0))
                } else {
                    Int::sub(ctx, &[&residue, &value.modulo(&stride)])
                }
            };
            runs.push(run);
        }
        Some(Int::add(ctx, &runs.iter().collect::<Vec<_>>()))
    }

    /// A bitwise AND with a constant mask clears its trailing zero bits in
    /// every result. Return the corresponding power-of-two divisor when it
    /// fits in `u64`. This fact supplements the exact bitwise result.
    pub(crate) fn bitand_multiple<'z3>(self, ctx: &'z3 Context, mask: &Int<'z3>) -> Option<Int<'z3>> {
        let bits = mask.simplify().as_u64()?;
        let zeros = bits.trailing_zeros().min(u32::from(self.bits));
        (zeros > 0 && zeros < 64).then(|| Int::from_u64(ctx, 1_u64 << zeros))
    }
}

fn numeral_bits(value: &Int<'_>) -> Option<u128> {
    let value = value.simplify();
    if let Some(unsigned) = value.as_u64() {
        return Some(u128::from(unsigned));
    }
    if let Some(signed) = value.as_i64() {
        return Some(i128::from(signed) as u128);
    }
    if value.decl().kind() == DeclKind::ANUM {
        return value.to_string().parse().ok();
    }
    None
}

fn unsigned_bitvector<'z3>(value: &Int<'z3>) -> Option<BV<'z3>> {
    if value.decl().kind() != DeclKind::BV2INT {
        return None;
    }
    value.nth_child(0)?.as_bv()
}

/// A syntactic bound for terms that are already nonnegative by construction.
/// This keeps redundant Int inequalities out of queries over bitwise terms.
pub(crate) fn natural_upper_bound(value: &Int<'_>, depth: usize) -> Option<u128> {
    if depth == 0 {
        return None;
    }
    let child = |index| value.nth_child(index)?.as_int();
    match value.decl().kind() {
        DeclKind::ANUM => value
            .as_u64()
            .map(u128::from)
            .or_else(|| value.to_string().parse().ok()),
        DeclKind::BV2INT => {
            let width = unsigned_bitvector(value)?.get_size();
            (1..=128).contains(&width).then(|| u128::MAX >> (128 - width))
        }
        DeclKind::MOD => {
            let divisor = child(1)?;
            let divisor = divisor.simplify();
            if divisor.decl().kind() != DeclKind::ANUM {
                return None;
            }
            divisor
                .as_u64()
                .map(u128::from)
                .or_else(|| divisor.to_string().parse().ok())?
                .checked_sub(1)
        }
        DeclKind::ADD | DeclKind::MUL => {
            let product = value.decl().kind() == DeclKind::MUL;
            (0..value.num_children()).try_fold(u128::from(product), |acc, index| {
                let bound = natural_upper_bound(&child(index)?, depth - 1)?;
                if product {
                    acc.checked_mul(bound)
                } else {
                    acc.checked_add(bound)
                }
            })
        }
        DeclKind::ITE => {
            let yes = natural_upper_bound(&child(1)?, depth - 1)?;
            let no = natural_upper_bound(&child(2)?, depth - 1)?;
            Some(yes.max(no))
        }
        _ => None,
    }
}

/// A zero test on an unsigned BV-to-Int conversion is a BV equality. Keeping
/// it in BV avoids introducing integer arithmetic for a bitwise result.
pub(crate) fn integer_eq<'z3>(lhs: &Int<'z3>, rhs: &Int<'z3>) -> Bool<'z3> {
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

/// Select a numeric conditional arm when the VM already asserted its guard.
/// Checked arithmetic flags can appear in constraints as Boolean values or
/// as an equality on the corresponding MIR 0/1 representation.
pub(crate) fn known_ite_arm<'z3>(term: &Int<'z3>, assertions: &[Bool<'z3>]) -> Option<Int<'z3>> {
    if term.decl().kind() != DeclKind::ITE {
        return None;
    }
    let guard = term.nth_child(0)?.as_bool()?;
    let not_guard = guard.not();
    let zero = Int::from_u64(term.get_ctx(), 0);
    let flag_is_zero = guard.ite(&Int::from_u64(term.get_ctx(), 1), &zero)._eq(&zero);
    let flag_is_one = flag_is_zero.not();
    for assertion in assertions.iter().rev() {
        if *assertion == guard || *assertion == flag_is_one {
            return term.nth_child(1)?.as_int();
        }
        if *assertion == not_guard || *assertion == flag_is_zero {
            return term.nth_child(2)?.as_int();
        }
    }
    None
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum BitwiseOp {
    And,
    Or,
    Xor,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum AddSubMul {
    Add,
    Sub,
    Mul,
}

pub(crate) struct OverflowResult<'z3> {
    pub(crate) value: Int<'z3>,
    pub(crate) overflow: Bool<'z3>,
}

pub(crate) fn overflowing_binary<'z3>(
    ctx: &'z3 Context,
    layout: IntLayout,
    op: AddSubMul,
    lhs: &Int<'z3>,
    rhs: &Int<'z3>,
) -> OverflowResult<'z3> {
    let raw = match op {
        AddSubMul::Add => Int::add(ctx, &[lhs, rhs]),
        AddSubMul::Sub => Int::sub(ctx, &[lhs, rhs]),
        AddSubMul::Mul => Int::mul(ctx, &[lhs, rhs]),
    };
    let overflow = layout.in_domain(ctx, &raw).not().simplify();
    // Expose the unwrapped result on the no-overflow arm. A MIR overflow
    // assertion can then eliminate the expensive word-size remainder.
    let value = match overflow.as_bool() {
        Some(false) => raw,
        Some(true) => layout.normalize(ctx, &raw).simplify(),
        None => overflow.ite(&layout.normalize(ctx, &raw), &raw),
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
    let low = Int::from_u64(ctx, value as u64);
    if value <= u64::MAX as u128 {
        return low;
    }
    let high = Int::from_u64(ctx, (value >> 64) as u64);
    let two_64 = Int::add(
        ctx,
        &[&Int::from_u64(ctx, u64::MAX), &Int::from_u64(ctx, 1)],
    );
    Int::add(ctx, &[&Int::mul(ctx, &[&high, &two_64]), &low])
}

impl<'z3, 'tcx> VmExecutor<'z3, 'tcx> {
    /// Preserve the divisibility relation of the recursive gcd const
    /// expression used by slice::align_to_offsets. CTFE leaves its result
    /// symbolic for generic element sizes.
    pub(crate) fn try_emit_gcd_divisibility(&mut self, operand: &Operand<'tcx>, val: &VmValue<'z3, 'tcx>) {
        let Operand::Constant(constant) = operand else {
            return;
        };
        let rustc_middle::mir::Const::Unevaluated(uneval, _) = constant.const_ else {
            return;
        };
        let def_name = self.tcx.def_path_str(uneval.def);
        if !def_name.contains("align_to_offsets::{constant")
            || !mir_utils::ctfe_mir_available(self.tcx, uneval.def)
        {
            return;
        }
        let body = self.tcx.mir_for_ctfe(uneval.def);
        let calls_gcd = body.basic_blocks.iter().any(|bb| {
            if let rustc_middle::mir::TerminatorKind::Call { func, .. } = &bb.rapx_terminator().kind
                && let Some(did) = mir_utils::dep_callee_def_id(func)
            {
                return crate::def_ids::other_api::is_gcd(self.tcx, did);
            }
            false
        });
        if !calls_gcd || uneval.args.len() < 2 {
            return;
        }
        let a = self.size_sym(uneval.args.type_at(0));
        let b = self.size_sym(uneval.args.type_at(1));
        let g = &val.z3_term;
        let zero = Int::from_u64(self.z3_ctx, 0);
        self.path_state.constraints.assertions.push(a.rem(g)._eq(&zero));
        self.path_state.constraints.assertions.push(b.rem(g)._eq(&zero));
        // State the lcm identity directly because Z3 may not infer it from
        // divisibility in nonlinear integer arithmetic.
        let a_div_g = a.div(g);
        let b_div_g = b.div(g);
        let lhs = Int::mul(self.z3_ctx, &[&a_div_g, &b]);
        let rhs = Int::mul(self.z3_ctx, &[&b_div_g, &a]);
        self.path_state.constraints.assertions.push(lhs._eq(&rhs));
    }

    /// Conditional facts for the legacy nonnegative mathematical division path.
    /// Typed machine division uses the integer kernel instead: signed Rust
    /// division cannot inherit Euclidean or nonnegative remainder assumptions.
    ///
    /// `term` must be the *same* Z3 term returned by `eval_binary_term` (the
    /// quotient), not a separate `lhs.div(rhs)` call, so the axiom constrains
    /// the term used in subsequent operations.
    pub(crate) fn emit_div_rem_axioms(
        &mut self,
        op: BinOp,
        term: &Int<'z3>,
        lhs: &Int<'z3>,
        rhs: &Int<'z3>,
    ) {
        let quot = if matches!(op, BinOp::Div) { term } else { &lhs.div(rhs) };
        let rem = lhs.rem(rhs);
        let mul_term = Int::mul(self.z3_ctx, &[quot, rhs]);
        let sum_term = Int::add(self.z3_ctx, &[&mul_term, &rem]);
        let zero = Int::from_u64(self.z3_ctx, 0);
        let positive_divisor = rhs.gt(&zero);
        let nonnegative_division = Bool::and(self.z3_ctx, &[&lhs.ge(&zero), &positive_divisor]);
        self.path_state.constraints
            .assertions
            .push(positive_divisor.implies(&lhs._eq(&sum_term)));
        self.path_state.constraints
            .assertions
            .push(positive_divisor.implies(&rem.ge(&zero)));
        self.path_state.constraints
            .assertions
            .push(positive_divisor.implies(&rem.lt(rhs)));
        self.path_state.constraints
            .assertions
            .push(nonnegative_division.implies(&rem.le(lhs)));
        self.path_state.constraints
            .assertions
            .push(nonnegative_division.implies(&quot.ge(&zero)));
        // Direct inequality: (lhs/rhs)*rhs <= lhs
        self.path_state.constraints
            .assertions
            .push(positive_divisor.implies(&mul_term.le(lhs)));
        if rhs.as_u64().is_some_and(|r| r >= 2) {
            let one = Int::from_u64(self.z3_ctx, 1);
            let qp1 = Int::add(self.z3_ctx, &[quot, &one]);
            self.path_state.constraints.assertions.push(
                Bool::and(self.z3_ctx, &[&nonnegative_division, &lhs.ge(&one)])
                    .implies(&qp1.le(lhs)),
            );
        } else if rhs.as_u64().is_some_and(|r| r >= 1) {
            self.path_state.constraints.assertions.push(nonnegative_division.implies(&quot.le(lhs)));
        }
    }

    fn bool_as_int(&self, cond: &Bool<'z3>) -> Int<'z3> {
        cond.ite(&Int::from_u64(self.z3_ctx, 1), &Int::from_u64(self.z3_ctx, 0))
    }

    fn negate(&self, val: &Int<'z3>) -> Int<'z3> {
        let zero = Int::from_u64(self.z3_ctx, 0);
        Int::sub(self.z3_ctx, &[&zero, val])
    }

    pub(crate) fn eval_binary_term(&mut self, op: BinOp, lhs: &Int<'z3>, rhs: &Int<'z3>) -> Int<'z3> {
        match op {
            BinOp::Add | BinOp::AddWithOverflow | BinOp::AddUnchecked => {
                Int::add(self.z3_ctx, &[lhs, rhs])
            }
            BinOp::Sub | BinOp::SubWithOverflow | BinOp::SubUnchecked => {
                // `intrinsics::unchecked_sub(0, n)` lowers to `0 - n`; normalize it
                // to a unary negation `-n` so `apply_pointer_add`'s single-child
                // detection recovers the positive count (`ptr.sub(n)`).
                if lhs.as_u64() == Some(0) {
                    -rhs.clone()
                } else {
                    Int::sub(self.z3_ctx, &[lhs, rhs])
                }
            }
            BinOp::Mul | BinOp::MulWithOverflow | BinOp::MulUnchecked => {
                // `us_len = (len / ts) * us`: a non-exact division result times
                // an exact gcd quotient.  Model the product as a fresh symbol
                // and emit its byte bound `us_len * sizeof_U <= len * sizeof_T`
                // directly, so the later `from_raw_parts_mut` InBound check
                // (`us_len * sizeof_U`) stays degree-2 rather than the
                // degree-3 `div * us * sizeof_U` that Z3's NIA cannot rewrite.
                if let Some((div_lhs, div_rhs)) = self.path_state.constraints.term_caches.div_roots.get(lhs)
                    && let Some(us_dividend) = self.path_state.constraints.term_caches.exact_div_roots.get(rhs)
                    && let Some(ts_dividend) =
                        self.path_state.constraints.term_caches.exact_div_roots.get(div_rhs)
                {
                    let us_len = Int::fresh_const(self.z3_ctx, "us_len");
                    self.path_state.constraints
                        .assertions
                        .push(us_len._eq(&Int::mul(self.z3_ctx, &[lhs, rhs])));
                    let byte_len = Int::mul(self.z3_ctx, &[&us_len, ts_dividend]);
                    let byte_bound = Int::mul(self.z3_ctx, &[div_lhs, us_dividend]);
                    self.path_state.constraints.assertions.push(byte_len.le(&byte_bound));
                    return us_len;
                }
                Int::mul(self.z3_ctx, &[lhs, rhs])
            }
            BinOp::Div => {
                // An *exact* division (`lhs % rhs == 0` known) is represented as
                // a fresh variable rather than the `lhs / rhs` term. The caller
                // still emits the Euclidean identity `lhs == quot*rhs + rem`
                // (with `rem == 0` from the divisibility), so the fresh variable
                // satisfies `quot*rhs == lhs` linearly. This avoids the *nested*
                // division (`x / (b/gcd)`) that Z3's nonlinear solver can't
                // handle, leaving only degree-2 products that `nlsat` handles
                // far more reliably. General (any exact division), not a
                // per-function effect.
                let zero = Int::from_u64(self.z3_ctx, 0);
                let exact = self.path_state
                    .constraints
                    .assertions
                    .iter()
                    .any(|c| *c == lhs.rem(rhs)._eq(&zero));
                if exact {
                    let q = Int::fresh_const(self.z3_ctx, "exact_div");
                    self.path_state.constraints
                        .term_caches
                        .exact_div_roots
                        .insert(q.clone(), lhs.clone());
                    q
                } else {
                    // A *non-exact* division is likewise a fresh variable (the
                    // caller's Euclidean identity `lhs == q*rhs + rem` links it
                    // back), so a later `(len/ts) * us` product stays a degree-2
                    // product of two symbols instead of a `div` term that Z3's
                    // nonlinear solver cannot combine with a multiplier.
                    let q = Int::fresh_const(self.z3_ctx, "div");
                    self.path_state.constraints
                        .term_caches
                        .div_roots
                        .insert(q.clone(), (lhs.clone(), rhs.clone()));
                    q
                }
            }
            BinOp::Rem => lhs.rem(rhs),
            BinOp::Eq => self.bool_as_int(&lhs._eq(rhs)),
            BinOp::Ne => self.bool_as_int(&lhs._eq(rhs).not()),
            BinOp::Lt => self.bool_as_int(&lhs.lt(rhs)),
            BinOp::Le => self.bool_as_int(&lhs.le(rhs)),
            BinOp::Gt => self.bool_as_int(&lhs.gt(rhs)),
            BinOp::Ge => self.bool_as_int(&lhs.ge(rhs)),
            BinOp::Offset => Int::add(self.z3_ctx, &[lhs, rhs]),
            BinOp::BitAnd => {
                let left = lhs.simplify();
                let right = rhs.simplify();
                let all_bits = Int::from_i64(self.z3_ctx, -1);
                if left == all_bits {
                    return rhs.clone();
                }
                if right == all_bits {
                    return lhs.clone();
                }
                if let (Some(left), Some(right)) = (left.as_u64(), right.as_u64()) {
                    return Int::from_u64(self.z3_ctx, left & right);
                }
                let result = Int::fresh_const(self.z3_ctx, "binop");
                if let Some(mask) = rhs.simplify().as_u64() {
                    let zero = Int::from_u64(self.z3_ctx, 0);
                    if mask == 0 {
                        self.path_state.constraints.assertions.push(result._eq(&zero));
                    } else if mask.trailing_zeros() > 0 {
                        // AND preserves the zero low bits of a constant mask.
                        let divisor = Int::from_u64(self.z3_ctx, 1_u64 << mask.trailing_zeros());
                        self.path_state.constraints.assertions.push(result.rem(&divisor)._eq(&zero));
                    }
                }
                // `x & y` lies in `[0, x]` only when `x >= 0`. For example,
                // `-1 & 1 == 1`; asserting `result <= x` would make a reachable
                // branch unsatisfiable and could hide an unsafe call.
                let zero = Int::from_u64(self.z3_ctx, 0);
                self.path_state.constraints.assertions.push(
                    lhs.ge(&zero)
                        .implies(&Bool::and(self.z3_ctx, &[&result.ge(&zero), &result.le(lhs)])),
                );
                // A non-negative constant mask also bounds the result in
                // `[0, mask]`, even when `lhs` is negative.
                // This lets `(rhs & (BITS - 1)) < BITS` be discharged. The
                // mask may be a folded expression (`SubWithOverflow(BITS, 1)`),
                // so `simplify()` is used to recover its constant value.
                if rhs.simplify().as_u64().is_some() {
                    self.path_state.constraints.assertions.push(result.ge(&zero));
                    self.path_state.constraints.assertions.push(result.le(rhs));
                }
                if self.path_state.constraints.term_caches.not_mask_terms.contains(rhs) {
                    // rhs is a two's-complement mask `!(align-1) == -align`,
                    // so `align = -rhs`. The result of `x & !(align-1)` is
                    // `x` rounded down to a multiple of `align` (i.e. align_up
                    // of the pre-incremented value).
                    let zero = Int::from_u64(self.z3_ctx, 0);
                    let align = Int::sub(self.z3_ctx, &[&zero, rhs]);
                    self.path_state.constraints
                        .assertions
                        .push(result.rem(&align)._eq(&zero));
                    let one = Int::from_u64(self.z3_ctx, 1);
                    let addr = Int::add(self.z3_ctx, &[lhs, rhs, &one]);
                    self.path_state.constraints.assertions.push(result.ge(&addr));
                }
                result
            }
            BinOp::BitOr => {
                let result = Int::fresh_const(self.z3_ctx, "binop");
                let zero = Int::from_u64(self.z3_ctx, 0);
                // Bitwise OR only sets bits, so the result is non-zero whenever
                // either operand is non-zero.  Emit an implication (rather than
                // `result >= lhs`, which is only valid for non-negative values)
                // so `NonZero` bit-or methods discharge their `!= 0` obligation
                // for both signed and unsigned instantiations.
                self.path_state.constraints
                    .assertions
                    .push(lhs._eq(&zero).not().implies(&result._eq(&zero).not()));
                self.path_state.constraints
                    .assertions
                    .push(rhs._eq(&zero).not().implies(&result._eq(&zero).not()));
                result
            }
            _ => Int::fresh_const(self.z3_ctx, "binop"),
        }
    }

    pub(crate) fn eval_unary_term(&mut self, op: UnOp, val: &Int<'z3>, is_bool: bool) -> Int<'z3> {
        match op {
            UnOp::Not => {
                if is_bool {
                    let zero = Int::from_u64(self.z3_ctx, 0);
                    let one = Int::from_u64(self.z3_ctx, 1);
                    val._eq(&zero).ite(&one, &zero)
                } else {
                    let one = Int::from_u64(self.z3_ctx, 1);
                    let result = Int::sub(self.z3_ctx, &[&self.negate(val), &one]);
                    self.path_state.constraints
                        .term_caches
                        .not_mask_terms
                        .insert(result.clone());
                    result
                }
            }
            UnOp::Neg => self.negate(val),
            UnOp::PtrMetadata => Int::fresh_const(self.z3_ctx, "ptr_metadata"),
        }
    }

    pub(crate) fn integer_limits(&self, ty: Ty<'tcx>) -> Option<(Int<'z3>, Int<'z3>, Int<'z3>, bool)> {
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
        layout.normalize(self.z3_ctx, raw)
    }
}

/// First try a weaker formula for a proof and a stronger, specialized
/// formula for a witness. All inconclusive attempts fall through to the
/// original solver with its usual timeout and diagnostics.
/// Callers must use only the returned status, as a fast result does not
/// populate the original solver's model or unsat core.
pub(crate) fn check<'z3>(solver: &Solver<'z3>) -> SatResult {
    let assertions = solver.get_assertions();
    let mut visited = FxHashSet::default();
    let mut pending: Vec<_> = assertions
        .iter()
        .map(|term| Dynamic::from_ast(term))
        .collect();
    let mut conversions = Vec::new();
    while let Some(term) = pending.pop() {
        match term.kind() {
            AstKind::Quantifier | AstKind::Var => return solver.check(),
            AstKind::App if visited.insert(term.clone()) => {
                if matches!(term.decl().kind(), DeclKind::BV2INT | DeclKind::INT2BV) {
                    conversions.push(term.clone());
                }
                pending.extend(term.children());
            }
            _ => {}
        }
    }
    if conversions.is_empty() {
        return solver.check();
    }

    let ctx = solver.get_context();
    let mut params = Params::new(ctx);
    // Use a deterministic work budget for each speculative solve. This also
    // avoids arming a short timeout alongside the context's existing timeout.
    params.set_u32("rlimit", 50_000);
    let relaxed = Solver::new(ctx);
    relaxed.set_params(&params);
    let replacements: Vec<_> = conversions
        .iter()
        .map(|term| Dynamic::fresh_const(ctx, "word_value", &term.get_sort()))
        .collect();
    let substitutions: Vec<_> = conversions.iter().zip(&replacements).collect();
    for assertion in &assertions {
        relaxed.assert(&assertion.substitute(&substitutions));
    }
    match relaxed.check() {
        // Every model of the original ground formula interprets each fresh
        // value as the concrete result of its corresponding conversion.
        SatResult::Unsat => return SatResult::Unsat,
        SatResult::Unknown => return solver.check(),
        SatResult::Sat => {}
    }
    let Some(model) = relaxed.get_model() else {
        return solver.check();
    };

    // Fix only inputs to the bitwise computation using the candidate model.
    // Simplification can then evaluate the bitwise computation before solving
    // the rest of the original formula. A failed candidate proves nothing.
    let mut visited = FxHashSet::default();
    let mut values = Vec::new();
    let mut pending = conversions;
    while let Some(term) = pending.pop() {
        if term.kind() != AstKind::App || !visited.insert(term.clone()) {
            continue;
        }
        if term.decl().kind() == DeclKind::UNINTERPRETED && term.num_children() == 0 {
            if let Some(value) = model.eval(&term, true)
                && (value.kind() == AstKind::Numeral
                    || value
                        .as_bool()
                        .is_some_and(|value| value.as_bool().is_some()))
            {
                values.push((term, value));
            }
        } else {
            pending.extend(term.children());
        }
    }
    if !values.is_empty() {
        let substitutions: Vec<_> = values.iter().map(|(term, value)| (term, value)).collect();
        let specialized = Solver::new(ctx);
        specialized.set_params(&params);
        for assertion in &assertions {
            specialized.assert(&assertion.substitute(&substitutions).simplify());
        }
        if specialized.check() == SatResult::Sat {
            return SatResult::Sat;
        }
    }
    solver.check()
}

/// Try another arithmetic strategy on a byte bound with a symbolic divisor.
/// Only a proof discharges the bound. The original assertions are unchanged.
pub(crate) fn prove_symbolic_division_bound<'z3>(
    solver: &Solver<'z3>,
    negated_bound: &Bool<'z3>,
) -> bool {
    let mut pending = vec![Dynamic::from_ast(negated_bound)];
    let mut visited = FxHashSet::default();
    while let Some(term) = pending.pop() {
        if term.kind() != AstKind::App || !visited.insert(term.clone()) {
            continue;
        }
        if term.decl().kind() == DeclKind::IDIV
            && term
                .nth_child(1)
                .is_some_and(|divisor| divisor.kind() != AstKind::Numeral)
        {
            // Keep the alternate strategy's search independent of earlier
            // queries in the VM context.
            let ctx = Context::new(&Config::new());
            let arithmetic = Tactic::new(&ctx, "smt").solver();
            let mut params = Params::new(&ctx);
            params.set_u32("arith.solver", 2);
            params.set_u32("rlimit", 3_000_000);
            arithmetic.set_params(&params);
            for assertion in solver.get_assertions() {
                arithmetic.assert(&assertion.translate(&ctx));
            }
            return arithmetic.check() == SatResult::Unsat;
        }
        pending.extend(term.children());
    }
    false
}

impl<'z3, 'tcx> VmExecutor<'z3, 'tcx> {
    /// Resolve integer width from the analysis target, including `isize`/`usize`.
    pub(crate) fn integer_layout(&self, ty: Ty<'tcx>) -> Option<IntLayout> {
        let signed = match ty.kind() {
            TyKind::Int(_) => true,
            TyKind::Uint(_) => false,
            _ => return None,
        };
        let (_, bytes) = mir_utils::type_layout(self.tcx, self.path_state.current_frame.current_def_id, ty)?;
        let bits = u16::try_from(bytes.checked_mul(8)?).ok()?;
        IntLayout::new(bits, signed)
    }

    pub(crate) fn scalar_bits_term(&self, ty: Ty<'tcx>, bits: u128) -> Option<Int<'z3>> {
        if matches!(ty.kind(), TyKind::Int(_) | TyKind::Uint(_)) {
            return self
                .integer_layout(ty)
                .map(|layout| layout.from_bits(self.z3_ctx, bits));
        }
        let bytes = self.size_of_ty(ty);
        if bytes == 0 || bytes > 16 {
            return None;
        }
        if bytes == 16 {
            return Some(u128_term(self.z3_ctx, bits));
        }
        u64::try_from(bits)
            .ok()
            .map(|unsigned| Int::from_u64(self.z3_ctx, unsigned))
    }

    pub(crate) fn enum_discriminant_term(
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
            self.path_state.constraints
                .assertions
                .push(layout.in_domain(self.z3_ctx, term));
        }
    }
}
