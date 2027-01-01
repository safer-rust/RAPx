//! Layout facts from constants evaluated at compile time.

use crate::compat::MirTerminatorExt as _;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::def_ids::{diagnostic_api, lang_api};
use crate::util::mir_utils;
use rustc_middle::{
    mir::{BinOp, Body, Const, Operand, Rvalue, StatementKind, TerminatorKind},
    ty::{EarlyBinder, Ty, TyCtxt, TyKind},
};

use super::VmExecutor;

impl<'tcx> VmExecutor<'tcx> {
    pub(super) fn assume_required_layouts(&mut self) {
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
            let instantiate = |ty| {
                EarlyBinder::bind(self.tcx, ty)
                    .instantiate(self.tcx, constant.args)
                    .skip_norm_wip()
            };
            if let Some((container, variant, field)) = field_offset(self.tcx, body) {
                let container = instantiate(container);
                if let Some(ty) = mir_utils::part_ty(self.tcx, container, variant, field)
                    && container.is_sized(
                        self.tcx,
                        crate::compat::typing_env_post_analysis(self.tcx, self.current_def_id()),
                    )
                    && mir_utils::eval_const_bits(self.tcx, self.current_def_id(), operand.const_)
                        .is_none()
                {
                    let offset = self
                        .value_of_operand(&Operand::Constant(Box::new(operand.clone())))
                        .z3_term;
                    let size = self.size_sym(container);
                    let width = self.size_sym(ty);
                    self.push_path_constraint(offset.ge(0));
                    self.push_path_constraint((&offset + width).le(size));
                    if !matches!(container.kind(), TyKind::Adt(def, _) if def.repr().packed()) {
                        let align = self.align_sym(ty);
                        let base_align = self.align_sym(container);
                        self.push_path_constraint(base_align.ge(&align));
                        self.push_path_constraint(offset.modulo(&align).eq(0));
                    }
                }
            } else if let Some((lhs, rhs)) = required_alignment(self.tcx, body) {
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

/// Only a direct return of the intrinsic denotes the field offset itself.
fn field_offset<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
) -> Option<(Ty<'tcx>, rustc_abi::VariantIdx, rustc_abi::FieldIdx)> {
    let entry = &body.basic_blocks[rustc_middle::mir::START_BLOCK];
    let TerminatorKind::Call {
        func,
        args,
        destination,
        target: Some(next),
        ..
    } = &entry.rapx_terminator().kind
    else {
        return None;
    };
    let exit = &body.basic_blocks[*next];
    if destination.as_local() != Some(rustc_middle::mir::RETURN_PLACE)
        || !matches!(exit.rapx_terminator().kind, TerminatorKind::Return)
        || !exit.statements.iter().all(|s| is_bookkeeping(&s.kind))
        || !lang_api::matches(tcx, func.const_fn_def()?.0, lang_api::LangItem::OffsetOf)
    {
        return None;
    }
    let [variant, field] = args.as_ref() else {
        return None;
    };
    let index = |op: &Operand<'tcx>| {
        let Operand::Constant(c) = op else {
            return None;
        };
        usize::try_from(mir_utils::eval_const_bits(
            tcx,
            body.source.def_id(),
            c.const_,
        )?)
        .ok()
    };
    Some((
        mir_utils::fn_def_first_type_arg(func)?,
        rustc_abi::VariantIdx::from_usize(index(&variant.node)?),
        rustc_abi::FieldIdx::from_usize(index(&field.node)?),
    ))
}

fn required_alignment<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<(Ty<'tcx>, Ty<'tcx>)> {
    #[derive(Clone, Copy)]
    enum Fact<'tcx> {
        Alignment(Ty<'tcx>),
        AtMost(Ty<'tcx>, Ty<'tcx>),
    }
    // Follow only the unconditional prefix. Track the origins of copied
    // operands rather than relying on the order or adjacency of align_of calls.
    let mut facts = vec![None; body.local_decls.len()];
    let local = |operand: &Operand<'_>| operand.place()?.as_local().map(|l| l.as_usize());
    let mut block = rustc_middle::mir::START_BLOCK;
    let mut visited = crate::compat::FxHashSet::default();
    let (lhs, rhs, failure) = loop {
        if !visited.insert(block) {
            return None;
        }
        let data = &body.basic_blocks[block];
        for stmt in &data.statements {
            match &stmt.kind {
                StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => {
                    facts[l.as_usize()] = None
                }
                StatementKind::Assign(assign) => {
                    let (dest, value) = &**assign;
                    let index = dest.as_local()?.as_usize();
                    facts[index] = match value {
                        Rvalue::Use(op, ..) => facts[local(op)?],
                        Rvalue::BinaryOp(op, args) => {
                            let Fact::Alignment(a) = facts[local(&args.0)?]? else {
                                return None;
                            };
                            let Fact::Alignment(b) = facts[local(&args.1)?]? else {
                                return None;
                            };
                            match op {
                                BinOp::Le => Some(Fact::AtMost(a, b)),
                                BinOp::Ge => Some(Fact::AtMost(b, a)),
                                _ => return None,
                            }
                        }
                        _ => return None,
                    };
                }
                StatementKind::ConstEvalCounter | StatementKind::Nop => {}
                _ => return None,
            }
        }
        match &data.rapx_terminator().kind {
            TerminatorKind::Goto { target, .. } => block = *target,
            TerminatorKind::Call {
                func: Operand::Constant(func),
                args,
                destination,
                target: Some(next),
                ..
            } => {
                let TyKind::FnDef(did, types) = func.const_.ty().kind_ref() else {
                    return None;
                };
                if !diagnostic_api::is_mem_size_or_align_of(tcx, *did)
                    || diagnostic_api::is_mem_size_of(tcx, *did)
                    || !args.is_empty()
                {
                    return None;
                }
                facts[destination.as_local()?.as_usize()] =
                    Some(Fact::Alignment(types.skip_binder().types().next()?));
                block = *next;
            }
            TerminatorKind::SwitchInt { discr, targets } => {
                let Fact::AtMost(lhs, rhs) = facts[local(discr)?]? else {
                    return None;
                };
                break (lhs, rhs, targets.target_for_value(0));
            }
            _ => return None,
        }
    };

    // Only use the comparison if its false branch necessarily fails CTFE.
    let mut block = failure;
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
                return Some((lhs, rhs));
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
