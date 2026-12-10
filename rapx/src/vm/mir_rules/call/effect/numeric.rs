use super::*;
use crate::compat::MirTerminatorExt;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::def_ids::{diagnostic_api, other_api};
use crate::vm::integer::binop_with_overflow;
use rustc_middle::mir::{BinOp, Const, RETURN_PLACE, StatementKind, TerminatorKind};
use z3::ast::BV;

impl<'z3, 'tcx> VmExecutor<'z3, 'tcx> {
    /// Apply the standard gcd effect when a symbolic const passes two type sizes to it.
    pub(crate) fn apply_const_gcd_effect(
        &mut self,
        operand: &Operand<'tcx>,
        val: &VmValue<'z3, 'tcx>,
    ) {
        let Operand::Constant(constant) = operand else {
            return;
        };
        let Const::Unevaluated(uneval, _) = constant.const_ else {
            return;
        };
        let Some(a_ty) = uneval.args.get(0).and_then(|arg| arg.as_type()) else {
            return;
        };
        let Some(b_ty) = uneval.args.get(1).and_then(|arg| arg.as_type()) else {
            return;
        };
        if !mir_utils::ctfe_mir_available(self.tcx, uneval.def) {
            return;
        }
        let body = self.tcx.mir_for_ctfe(uneval.def);
        let [first, second, third, last] = &body.basic_blocks[..] else {
            return;
        };
        if body.arg_count != 0
            || !matches!(last.rapx_terminator().kind, TerminatorKind::Return)
            || body
                .basic_blocks
                .iter()
                .flat_map(|bb| &bb.statements)
                .any(|stmt| {
                    !matches!(
                        stmt.kind,
                        StatementKind::StorageLive(_)
                            | StatementKind::StorageDead(_)
                            | StatementKind::ConstEvalCounter
                    )
                })
        {
            return;
        }
        let mut size_locals = Vec::with_capacity(2);
        for (index, data) in [first, second].into_iter().enumerate() {
            let TerminatorKind::Call {
                func: Operand::Constant(func),
                args,
                destination,
                target: Some(target),
                ..
            } = &data.rapx_terminator().kind
            else {
                return;
            };
            let TyKind::FnDef(did, fn_args) = func.const_.ty().kind_ref() else {
                return;
            };
            if !diagnostic_api::is_mem_size_of(self.tcx, *did)
                || !args.is_empty()
                || !destination.projection.is_empty()
                || target.as_usize() != index + 1
            {
                return;
            }
            let Some(ty) = fn_args.skip_binder().first().and_then(|arg| arg.as_type()) else {
                return;
            };
            size_locals.push((destination.local, ty));
        }
        if size_locals[0].0 == size_locals[1].0 {
            return;
        }
        let TerminatorKind::Call {
            func: Operand::Constant(func),
            args,
            destination,
            target: Some(target),
            ..
        } = &third.rapx_terminator().kind
        else {
            return;
        };
        let TyKind::FnDef(gcd, _) = func.const_.ty().kind_ref() else {
            return;
        };
        if !other_api::is_gcd(self.tcx, *gcd)
            || destination.local != RETURN_PLACE
            || !destination.projection.is_empty()
            || target.as_usize() != 3
        {
            return;
        }
        let [lhs, rhs] = args.as_ref() else { return };
        let [lhs, rhs] = [lhs, rhs].map(|arg| match &arg.node {
            Operand::Copy(place) | Operand::Move(place) if place.projection.is_empty() => {
                Some(place.local)
            }
            _ => None,
        });
        if !size_locals
            .iter()
            .any(|(local, ty)| Some(*local) == lhs && *ty == a_ty)
            || !size_locals
                .iter()
                .any(|(local, ty)| Some(*local) == rhs && *ty == b_ty)
        {
            return;
        }

        let a = self.size_sym(a_ty);
        let b = self.size_sym(b_ty);
        let g = &val.z3_term;
        self.push_path_constraint(a.rem(g)._eq(&self.int(0)));
        self.push_path_constraint(b.rem(g)._eq(&self.int(0)));
        // Z3 may not derive this identity from nonlinear divisibility alone.
        let a_div_g = a.div(g);
        let b_div_g = b.div(g);
        let lhs = Int::mul(self.z3_ctx, &[&a_div_g, &b]);
        let rhs = Int::mul(self.z3_ctx, &[&b_div_g, &a]);
        self.push_path_constraint(lhs._eq(&rhs));
    }

    fn apply_binary_num(
        &mut self,
        dest: Local,
        args: &[VmValue<'z3, 'tcx>],
        lhs_arg: usize,
        rhs_arg: usize,
        f: impl Fn(&Int<'z3>, &Int<'z3>) -> Int<'z3>,
    ) {
        if let (Some(lhs), Some(rhs)) = (args.get(lhs_arg), args.get(rhs_arg)) {
            let dest_ty = self.frame_body().local_decls[dest].ty;
            self.set_local(dest, VmValue::new(f(&lhs.z3_term, &rhs.z3_term), dest_ty));
        }
    }

    pub(super) fn apply_numeric_effect(
        &mut self,
        effect: &CallEffect,
        args: &[VmValue<'z3, 'tcx>],
        dest: Local,
    ) {
        match effect {
            CallEffect::ReturnMin { lhs_arg, rhs_arg } => {
                // Keep min as an `ite` so path conditions can simplify it
                // during later alignment and bounds checks.
                self.apply_binary_num(dest, args, *lhs_arg, *rhs_arg, |lhs, rhs| {
                    lhs.le(rhs).ite(lhs, rhs)
                });
            }
            CallEffect::ReturnMax { lhs_arg, rhs_arg } => {
                self.apply_binary_num(dest, args, *lhs_arg, *rhs_arg, |lhs, rhs| {
                    lhs.ge(rhs).ite(lhs, rhs)
                });
            }
            CallEffect::ReturnAdd { lhs_arg, rhs_arg } => {
                self.apply_binary_num(dest, args, *lhs_arg, *rhs_arg, |lhs, rhs| {
                    Int::add(self.z3_ctx, &[lhs, rhs])
                });
            }
            CallEffect::ReturnMul { lhs_arg, rhs_arg } => {
                self.apply_binary_num(dest, args, *lhs_arg, *rhs_arg, |lhs, rhs| {
                    Int::mul(self.z3_ctx, &[lhs, rhs])
                });
            }
            CallEffect::ReturnBoundedArithmetic {
                lhs_arg,
                rhs_arg,
                op,
            } => {
                if let (Some(lhs), Some(rhs)) = (args.get(*lhs_arg), args.get(*rhs_arg)) {
                    let dest_ty = self.frame_body().local_decls[dest].ty;
                    let Some(layout) = self.integer_layout(dest_ty) else {
                        self.record_unsupported("bounded arithmetic result type");
                        return;
                    };
                    let raw = match op {
                        BoundedArithmeticOp::SaturatingAdd | BoundedArithmeticOp::WrappingAdd => {
                            Int::add(self.z3_ctx, &[&lhs.z3_term, &rhs.z3_term])
                        }
                        BoundedArithmeticOp::SaturatingSub | BoundedArithmeticOp::WrappingSub => {
                            Int::sub(self.z3_ctx, &[&lhs.z3_term, &rhs.z3_term])
                        }
                    };
                    let term = match op {
                        BoundedArithmeticOp::SaturatingAdd | BoundedArithmeticOp::SaturatingSub => {
                            let min = layout.min(self.z3_ctx);
                            let max = layout.max(self.z3_ctx);
                            raw.lt(&min).ite(&min, &raw.gt(&max).ite(&max, &raw))
                        }
                        BoundedArithmeticOp::WrappingAdd | BoundedArithmeticOp::WrappingSub => {
                            layout.wrap(self.z3_ctx, &raw)
                        }
                    };
                    self.set_local(dest, VmValue::new(term, dest_ty));
                }
            }
            CallEffect::ReturnWithOverflow {
                lhs_arg,
                rhs_arg,
                op,
            } => {
                if let (Some(lhs), Some(rhs)) = (args.get(*lhs_arg), args.get(*rhs_arg)) {
                    let dest_ty = self.frame_body().local_decls[dest].ty;
                    let TyKind::Tuple(fields) = dest_ty.kind() else {
                        self.record_unsupported("overflow arithmetic result type");
                        return;
                    };
                    if fields.len() != 2
                        || fields[0] != lhs.ty
                        || fields[0] != rhs.ty
                        || fields[1] != self.tcx.types.bool
                    {
                        self.record_unsupported("overflow arithmetic tuple fields");
                        return;
                    }
                    let Some(layout) = self.integer_layout(fields[0]) else {
                        self.record_unsupported("overflow arithmetic operand type");
                        return;
                    };
                    let op = match op {
                        OverflowOp::Add => BinOp::AddWithOverflow,
                        OverflowOp::Sub => BinOp::SubWithOverflow,
                        OverflowOp::Mul => BinOp::MulWithOverflow,
                    };
                    let result =
                        binop_with_overflow(self.z3_ctx, layout, op, &lhs.z3_term, &rhs.z3_term);

                    // Match ordinary tuple construction: the root is a fresh
                    // aggregate placeholder, and the scalar fields carry the
                    // numeric result. It has no pointer identity to propagate
                    // when the tuple is copied or moved.
                    self.ensure_local_allocation(dest);
                    let alloc_id = self.path_state.current_frame.local_alloc[&dest];
                    let mut root =
                        VmValue::new(Int::fresh_const(self.z3_ctx, "overflow_tuple"), dest_ty);
                    root.facts.init = true;
                    self.write_local_path(dest, Vec::new(), root);
                    let mut value = VmValue::new(result.value, fields[0]);
                    value.facts.init = true;
                    self.set_field_value(dest, vec![0], value);
                    let overflow_term = result.overflow.ite(&self.int(1), &self.int(0));
                    let mut overflow = VmValue::new(overflow_term, fields[1]);
                    overflow.facts.init = true;
                    self.set_field_value(dest, vec![1], overflow);
                    self.content_mut(alloc_id).facts.init = true;
                }
            }
            CallEffect::ReturnNonZeroIff { arg } => {
                if let Some(a) = args.get(*arg) {
                    let dest_ty = self.frame_body().local_decls[dest].ty;
                    let term =
                        Int::fresh_const(self.z3_ctx, &format!("ret_nz_iff_{}", dest.as_usize()));
                    self.push_path_constraint(
                        term._eq(&self.int(0))._eq(&a.z3_term._eq(&self.int(0))),
                    );
                    self.set_local(dest, VmValue::new(term, dest_ty));
                }
            }
            CallEffect::ReturnLeadingZeros { arg } | CallEffect::ReturnTrailingZeros { arg } => {
                if let Some(value) = args.get(*arg) {
                    let Some(layout) = self.integer_layout(value.ty) else {
                        self.record_unsupported("zero count operand type");
                        return;
                    };
                    let width = u32::from(layout.bits);
                    let bits = BV::from_int(&value.z3_term, width);
                    let bit_one = BV::from_u64(self.z3_ctx, 1, 1);
                    let leading = matches!(effect, CallEffect::ReturnLeadingZeros { .. });
                    let mut term = self.int(u64::from(width));
                    // Interpret signed values by their width-bit representation.
                    // The last set bit visited determines the exact count; an
                    // all-zero operand retains the full width.
                    for index in 0..width {
                        let bit = if leading { index } else { width - index - 1 };
                        let count = if leading { width - bit - 1 } else { bit };
                        term = bits
                            .extract(bit, bit)
                            ._eq(&bit_one)
                            .ite(&self.int(u64::from(count)), &term);
                    }
                    let dest_ty = self.frame_body().local_decls[dest].ty;
                    self.set_local(dest, VmValue::new(term.simplify(), dest_ty));
                }
            }
            _ => unreachable!("non-numeric call effect"),
        }
    }
}
