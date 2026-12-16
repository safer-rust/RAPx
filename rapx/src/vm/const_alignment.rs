//! Layout facts from assertions rustc requires to pass at compile time.

use crate::compat::MirTerminatorExt as _;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::def_ids::{diagnostic_api, lang_api};
use crate::util::mir_utils;
use rustc_middle::{
    mir::{BasicBlock, BinOp, Body, Const, Operand, Rvalue, StatementKind, TerminatorKind},
    ty::{EarlyBinder, Ty, TyCtxt, TyKind},
};

use super::VmExecutor;

impl<'z3, 'tcx> VmExecutor<'z3, 'tcx> {
    pub(super) fn assume_required_const_alignments(&mut self) {
        let Some(required) = &self.frame_body().required_consts else {
            return;
        };
        for operand in required {
            let Const::Unevaluated(constant, _) = operand.const_ else {
                continue;
            };
            if !mir_utils::ctfe_mir_available(self.tcx, constant.def) {
                continue;
            }
            let body = self.tcx.mir_for_ctfe(constant.def);
            if let Some((lhs, rhs)) = required_alignment(self.tcx, body) {
                let instantiate = |ty| {
                    EarlyBinder::bind(self.tcx, ty)
                        .instantiate(self.tcx, constant.args)
                        .skip_norm_wip()
                };
                let [lhs, rhs] = [instantiate(lhs), instantiate(rhs)];
                if [lhs, rhs].iter().any(|&ty| {
                    !matches!(ty.kind_ref(), TyKind::Param(_))
                        && mir_utils::layout_of_ty(self.tcx, self.current_def_id(), ty).is_none()
                }) {
                    continue;
                }
                let lhs = self.align_sym(lhs);
                let rhs = self.align_sym(rhs);
                self.push_path_constraint(lhs.le(&rhs));
            }
        }
    }
}

fn required_alignment<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<(Ty<'tcx>, Ty<'tcx>)> {
    let mut block = BasicBlock::from_usize(0);
    let mut reads = Vec::with_capacity(2);
    for _ in 0..2 {
        let data = &body.basic_blocks[block];
        if data
            .statements
            .iter()
            .any(|stmt| !is_bookkeeping(&stmt.kind))
        {
            return None;
        }
        let TerminatorKind::Call {
            func: Operand::Constant(func),
            args,
            destination,
            target: Some(next),
            ..
        } = &data.rapx_terminator().kind
        else {
            return None;
        };
        let TyKind::FnDef(did, types) = func.const_.ty().kind_ref() else {
            return None;
        };
        if !diagnostic_api::is_mem_size_or_align_of(tcx, *did)
            || diagnostic_api::is_mem_size_of(tcx, *did)
            || !args.is_empty()
            || !destination.projection.is_empty()
        {
            return None;
        }
        reads.push((destination.local, types.skip_binder().types().next()?));
        block = *next;
    }
    let [(lhs_local, lhs), (rhs_local, rhs)] = reads.as_slice() else {
        return None;
    };
    if lhs_local == rhs_local {
        return None;
    }
    let data = &body.basic_blocks[block];
    let mut statements = data
        .statements
        .iter()
        .filter(|stmt| !is_bookkeeping(&stmt.kind));
    let StatementKind::Assign(assign) = &statements.next()?.kind else {
        return None;
    };
    let (result, Rvalue::BinaryOp(BinOp::Le, operands)) = &**assign else {
        return None;
    };
    let local = |operand: &Operand<'_>| match operand {
        Operand::Copy(place) | Operand::Move(place) if place.projection.is_empty() => {
            Some(place.local)
        }
        _ => None,
    };
    let TerminatorKind::SwitchInt { discr, targets } = &data.rapx_terminator().kind else {
        return None;
    };
    if statements.next().is_some()
        || !result.projection.is_empty()
        || local(discr) != Some(result.local)
        || local(&operands.0) != Some(*lhs_local)
        || local(&operands.1) != Some(*rhs_local)
    {
        return None;
    }

    // Only use the comparison if its false branch necessarily fails CTFE.
    let mut block = targets.target_for_value(0);
    for _ in 0..body.basic_blocks.len() {
        let data = &body.basic_blocks[block];
        if data
            .statements
            .iter()
            .any(|stmt| !is_bookkeeping(&stmt.kind))
        {
            return None;
        }
        match &data.rapx_terminator().kind {
            TerminatorKind::Goto { target, .. } => block = *target,
            TerminatorKind::Call {
                func, target: None, ..
            } if mir_utils::dep_callee_def_id(func)
                .is_some_and(|callee| lang_api::is_panic_family(tcx, callee)) =>
            {
                return Some((*lhs, *rhs));
            }
            _ => return None,
        }
    }
    None
}

fn is_bookkeeping(kind: &StatementKind<'_>) -> bool {
    matches!(
        kind,
        StatementKind::StorageLive(_)
            | StatementKind::StorageDead(_)
            | StatementKind::ConstEvalCounter
            | StatementKind::Nop
    )
}
