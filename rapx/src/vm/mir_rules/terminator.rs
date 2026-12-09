use crate::compat::MirTerminatorExt as _;
use crate::def_ids::{diagnostic_api, type_ids};
use rustc_middle::mir::{
    BasicBlock, Body, Operand, Place, StatementKind, SwitchTargets, TerminatorKind,
};
use z3::ast::{Ast, Int};

use super::super::state::{ValueSource, VmExecutor};
use super::RuleFlow;
use crate::util::def_use::PlaceKey;
use crate::util::mir_utils;

/// Select a known discriminator before trying MIR-wide constant folds.
pub(crate) fn forced_inline_switch_target<'z3, 'tcx>(
    state: &VmExecutor<'z3, 'tcx>,
    body: &Body<'tcx>,
    discr: &Operand<'tcx>,
    targets: &SwitchTargets,
) -> Option<BasicBlock> {
    let value = state
        .value_of_operand(discr)
        .z3_term
        .simplify()
        .as_u64()
        .or_else(|| inline_switch_discr_const(state, body, discr))?;
    Some(
        targets
            .iter()
            .find(|(candidate, _)| *candidate == value as u128)
            .map(|(_, target)| target)
            .unwrap_or_else(|| targets.otherwise()),
    )
}

fn inline_switch_discr_const<'z3, 'tcx>(
    state: &VmExecutor<'z3, 'tcx>,
    body: &Body<'tcx>,
    discr: &Operand<'tcx>,
) -> Option<u64> {
    if let Some(value) = mir_utils::operand_const_u64(discr) {
        return Some(value);
    }
    if let Operand::RuntimeChecks(_) = discr {
        return Some(0);
    }
    let (Operand::Copy(place) | Operand::Move(place)) = discr else {
        return None;
    };
    if place.local.as_usize() <= body.arg_count {
        return None;
    }
    let mut definition_seen = false;
    let mut folded = None;
    for block in body.basic_blocks.iter() {
        for statement in &block.statements {
            let StatementKind::Assign(assign) = &statement.kind else {
                continue;
            };
            let (dest, rvalue) = &**assign;
            if dest != place {
                continue;
            }
            if definition_seen {
                return None;
            }
            definition_seen = true;
            folded = mir_utils::rvalue_runtime_checks_value(rvalue);
        }
        let terminator = &block.rapx_terminator();
        if let TerminatorKind::Call {
            func, destination, ..
        } = &terminator.kind
            && destination == place
        {
            if definition_seen {
                return None;
            }
            definition_seen = true;
            folded = mir_utils::dep_callee_def_id(func)
                .filter(|callee| crate::def_ids::other_api::is_ub_check(state.tcx, *callee))
                .map(|_| 0);
        }
    }
    folded
}

pub(crate) fn exec_switch_int<'z3, 'tcx>(
    state: &mut VmExecutor<'z3, 'tcx>,
    discr: &Operand<'tcx>,
    targets: &SwitchTargets,
    switch_succ: Option<BasicBlock>,
) -> RuleFlow {
    let discr_val = state.value_of_operand(discr);
    let discr_ty = discr.ty(&state.frame_body().local_decls, state.tcx);
    let known_value = match &discr_val.source {
        ValueSource::Comparison { cond, .. } => cond.simplify().as_bool().map(u64::from),
        ValueSource::CallsiteConst | ValueSource::KnownDiscriminant(_) => {
            discr_val.z3_term.simplify().as_u64()
        }
        _ => discr_val.z3_term.simplify().as_u64(),
    };
    if !state.path_state.diagnostics.is_unsupported()
        && !state.path_state.diagnostics.has_incomplete_inline_branch()
        && let Some(value) = known_value
        && let Some(chosen) = switch_succ
    {
        let actual = targets
            .iter()
            .find(|(candidate, _)| *candidate == value as u128)
            .map(|(_, target)| target)
            .unwrap_or_else(|| targets.otherwise());
        if actual != chosen {
            return RuleFlow::Pruned;
        }
    }
    // If the discriminator is a comparison result, record the direct boolean
    // condition alongside the ite-encoded `discr == value` fact, so the SMT
    // solver can reason about `offset <= len` directly.
    let cmp_cond = discr_val.bool_cond().cloned();

    if let Some(chosen) = switch_succ {
        for (value, target) in targets.iter() {
            if target == chosen {
                let Some(val_term) = state.scalar_bits_term(discr_ty, value) else {
                    state.record_unsupported("SwitchInt target width");
                    return RuleFlow::Continue;
                };
                state.push_path_constraint(discr_val.z3_term._eq(&val_term));
                if value != 0 {
                    if let Some(ref cond) = cmp_cond {
                        state.push_path_constraint(cond.clone());
                    }
                    state.infer_switch_guard(discr);
                } else if let Some(ref cond) = cmp_cond {
                    state.push_path_constraint(cond.not());
                }
                return RuleFlow::Continue;
            }
        }
        if targets.otherwise() == chosen {
            for (value, _) in targets.iter() {
                let Some(val_term) = state.scalar_bits_term(discr_ty, value) else {
                    state.record_unsupported("SwitchInt target width");
                    return RuleFlow::Continue;
                };
                state.push_path_constraint(discr_val.z3_term._eq(&val_term).not());
            }
            if let Some(ref cond) = cmp_cond {
                // For a boolean discriminator, `otherwise` means the comparison
                // result is *not* any explicit value:
                //   - targets include 0 → `discr != 0` → comparison true;
                //   - targets include 1 → `discr != 1` → comparison false.
                if targets.iter().any(|(v, _)| v == 0) {
                    state.push_path_constraint(cond.clone());
                } else if targets.iter().any(|(v, _)| v == 1) {
                    state.push_path_constraint(cond.not());
                }
            }
        }
    }
    RuleFlow::Continue
}

pub(crate) fn exec_assert<'z3, 'tcx>(
    state: &mut VmExecutor<'z3, 'tcx>,
    cond: &Operand<'tcx>,
    expected: bool,
) {
    let cond_val = state.value_of_operand(cond);
    // If the asserted operand is a comparison result, record the direct boolean
    // condition (`idx < len`) alongside the ite-encoded fact, so the SMT solver
    // can unfold it (mirrors `exec_switchint`).
    let cmp_cond = cond_val.bool_cond().cloned();
    if expected {
        state.push_path_constraint(cond_val.z3_term._eq(&state.int(0)).not());
        if let Some(c) = &cmp_cond {
            state.push_path_constraint(c.clone());
        }
    } else {
        state.push_path_constraint(cond_val.z3_term._eq(&state.int(0)));
        if let Some(c) = &cmp_cond {
            state.push_path_constraint(c.not());
        }
    }

    state.infer_guard_non_null(cond, expected);
    // Infer alignment from == 0 guards on Rem expressions
    state.infer_guard_align(cond, expected);
}

/// Execute a drop and report whether it marked the container's data allocation dead.
pub(crate) fn exec_drop<'z3, 'tcx>(state: &mut VmExecutor<'z3, 'tcx>, place: &Place<'tcx>) -> bool {
    let mut dropped_data = false;
    if let Some(alloc_id) = state
        .path_state
        .current_frame
        .local_alloc
        .get(&place.local)
        .copied()
    {
        let is_param = place.local.as_usize() <= state.frame_body().arg_count;
        let local_ty = state.frame_body().local_decls[place.local].ty;
        let is_vec = |ty: rustc_middle::ty::Ty<'_>| {
            matches!(ty.kind(), rustc_middle::ty::TyKind::Adt(def, _)
                if type_ids::is_std_vec(def.did()))
        };
        let vec_param = place.projection.is_empty() && is_vec(local_ty);
        // In the MIR for mem::drop<T>, the formal can still have type T.
        // The actual owner recorded in the caller frame gives its concrete type.
        let consuming_param = place.projection.is_empty()
            && (vec_param || diagnostic_api::is_drop(state.tcx, state.current_def_id()));
        let owner = if !is_param || vec_param {
            Some((alloc_id, local_ty, place.local))
        } else {
            state.path_state.caller_frames.last().and_then(|saved| {
                let crate::contract::place::CallArgBinding::Local(source) = saved
                    .postcondition_args
                    .get(place.local.as_usize().checked_sub(1)?)?
                else {
                    return None;
                };
                let source = *source;
                let header = *saved.frame.local_alloc.get(&source)?;
                let ty = state.frame_local_ty(&saved.frame, source);
                Some((header, ty, source))
            })
        };
        if let Some((header, ty, source)) = owner {
            let drops_vec_buffer = consuming_param && is_vec(ty);
            for path in state.container_ptr_fields(ty) {
                let Some((owner_ty, owning)) = state.pointer_ownership_at_path(ty, &path) else {
                    continue;
                };
                let Some(data_id) = state
                    .load_value(header, ty, &path)
                    .and_then(|field| field.provenance_alloc_id())
                else {
                    continue;
                };
                if !owning {
                    state.alloc_mut(data_id).drop_may_free = true;
                    if let Some(mut field) = state.load_value(header, ty, &path).cloned() {
                        state.decrement_strong_ref_count(&field, owner_ty);
                        field.provenance = None;
                        state.store_value(header, ty, path, field);
                    }
                    state.alloc_mut(header).dead = true;
                } else if !is_param || drops_vec_buffer {
                    let backing = if drops_vec_buffer {
                        state.root_alloc(data_id)
                    } else {
                        data_id
                    };
                    state.record_memory_drop(backing, source);
                    dropped_data = true;
                }
            }
        }
        state.alloc_mut(alloc_id).dead = true;
        if place.projection.is_empty() {
            state.invalidate_owner_field(place.local);
        }
    }
    dropped_data
}

impl<'z3, 'tcx> VmExecutor<'z3, 'tcx> {
    /// The `(lhs, rhs, op)` of the binary-op/comparison source recorded on the
    /// value bound to `pk`'s local, if any.
    fn op_source_of(
        &self,
        pk: &PlaceKey,
    ) -> Option<(Option<PlaceKey>, Option<PlaceKey>, rustc_middle::mir::BinOp)> {
        let local = pk.local()?;
        let val = self.local_value(local)?;
        val.source
            .operands()
            .map(|(l, r, o)| (l.clone(), r.clone(), o))
    }

    fn operand_place_key(op: &Operand<'tcx>) -> Option<PlaceKey> {
        match op {
            Operand::Copy(p) | Operand::Move(p) => Some(PlaceKey::from_mir_place(p)),
            _ => None,
        }
    }

    /// Infer alignment constraints from guards of the form `(x % n) == 0`.
    fn infer_guard_align(&mut self, cond: &Operand<'tcx>, expected: bool) {
        if !expected {
            return;
        }
        let Some(cond_pk) = Self::operand_place_key(cond) else {
            return;
        };

        if let Some((lhs_pk, rhs_pk, _)) = self.op_source_of(&cond_pk) {
            let inner_pk = match (&lhs_pk, &rhs_pk) {
                (Some(pk), None) => pk.clone(),
                (None, Some(pk)) => pk.clone(),
                _ => return,
            };
            if let Some((div_lhs, div_rhs, inner_op)) = self.op_source_of(&inner_pk) {
                match inner_op {
                    // `x % n == 0`: div_rhs is the concrete divisor constant.
                    rustc_middle::mir::BinOp::Rem => {
                        if let Some(divisor) = resolve_u64_from_place_key(&div_rhs, self)
                            && divisor > 0
                        {
                            self.mark_align_n(&div_lhs, self.int(divisor));
                        }
                    }
                    // `x & (align-1) == 0`: the mask is `align-1` (symbolic for a
                    // generic `T`), so `align = mask + 1`.
                    rustc_middle::mir::BinOp::BitAnd => {
                        if let Some(rhs_local) = div_rhs.as_ref().and_then(|pk| pk.local())
                            && let Some(rhs_val) = self.local_value(rhs_local)
                        {
                            let align = Int::add(self.z3_ctx, &[&rhs_val.z3_term, &self.int(1)]);
                            self.mark_align_n(&div_lhs, align);
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    fn mark_align_n(&mut self, src_pk: &Option<PlaceKey>, align: Int<'z3>) {
        if let Some(src_pk) = src_pk
            && let Some(local) = src_pk.local()
            && let Some(mut val) = self.local_value(local).cloned()
        {
            val.facts.align_n = Some(align);
            self.set_local(local, val);
        }
    }

    /// Infer non_null invariants from branch guards.
    fn infer_guard_non_null(&mut self, cond: &Operand<'tcx>, expected: bool) {
        if !expected {
            return;
        }
        let Some(cond_pk) = Self::operand_place_key(cond) else {
            return;
        };

        // Check if cond was defined by BinaryOp(Ne, (ptr, 0)) or similar:
        // mark the non-constant side as non-null.  Only `Ne` guards imply
        // non-nullness; an `Eq` guard (`assert (addr & mask) == 0`, the
        // alignment check) means the value *is* zero, not non-null.
        if let Some((lhs_pk, rhs_pk, op)) = self.op_source_of(&cond_pk) {
            if op != rustc_middle::mir::BinOp::Ne {
                return;
            }
            if rhs_pk.is_none() {
                self.mark_guard_pointer(&lhs_pk, &None);
            }
            if lhs_pk.is_none() {
                self.mark_guard_pointer(&rhs_pk, &None);
            }
        }
    }

    /// Infer non_null from SwitchInt discriminant.
    fn infer_switch_guard(&mut self, discr: &Operand<'tcx>) {
        let Some(pk) = Self::operand_place_key(discr) else {
            return;
        };
        if let Some((lhs_pk, rhs_pk, _)) = self.op_source_of(&pk) {
            self.mark_guard_pointer(&lhs_pk, &rhs_pk);
        }
    }

    fn mark_guard_pointer(&mut self, lhs: &Option<PlaceKey>, rhs: &Option<PlaceKey>) {
        for pk in [lhs, rhs].into_iter().flatten() {
            if let Some(local) = pk.local()
                && let Some(mut val) = self.local_value(local).cloned()
            {
                val.facts.non_null = true;
                self.set_local(local, val);
            }
        }
    }
}

fn resolve_u64_from_place_key<'z3, 'tcx>(
    pk: &Option<PlaceKey>,
    state: &VmExecutor<'z3, 'tcx>,
) -> Option<u64> {
    let pk = pk.as_ref()?;
    let local = pk.local()?;
    let val = state.local_value(local)?;
    val.z3_term.as_u64()
}
