//! Unsafe calls and operations lowered to MIR statements.
use super::is_unsafe_fn;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::{compat::MirTerminatorExt as _, def_ids::intrinsic_api};
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{
        Body, Local, Location, NonDivergingIntrinsic, Operand, Rvalue, StatementKind,
        TerminatorKind,
    },
    ty::{GenericArgs, TyCtxt, TyKind},
};

/// An unsafe operation with its original MIR operands, before contract lookup.
#[derive(Clone, Debug)]
pub struct UnsafeCallSite<'tcx> {
    pub location: Location,
    /// A direct definition or the diagnostic item of a lowered intrinsic, when available.
    pub callee: Option<DefId>,
    pub args: Vec<Operand<'tcx>>,
    /// Tail calls and statement intrinsics have no destination local.
    pub destination: Option<Local>,
}

/// Name of an intrinsic represented by a statement instead of a call terminator.
pub(crate) fn lowered_call_name(body: &Body<'_>, location: Location) -> Option<&'static str> {
    let stmt = body.basic_blocks[location.block]
        .statements
        .get(location.statement_index)?;
    match &stmt.kind {
        StatementKind::Intrinsic(intrinsic) => Some(intrinsic_api::lowered_mir_path(intrinsic)),
        StatementKind::Assign(assign) if let Rvalue::BinaryOp(op, _) = &assign.1 => {
            intrinsic_api::unchecked_binop_path(*op)
        }
        _ => None,
    }
}

impl<'tcx> UnsafeCallSite<'tcx> {
    /// Only direct call terminators can forward a callee's generic contract.
    pub(crate) fn direct_callee(&self, body: &Body<'tcx>) -> Option<(DefId, GenericArgs<'tcx>)> {
        let data = &body.basic_blocks[self.location.block];
        if self.location.statement_index != data.statements.len() {
            return None;
        }
        match &data.rapx_terminator().kind {
            TerminatorKind::Call { func, .. } | TerminatorKind::TailCall { func, .. } => {
                func.const_fn_def()
            }
            _ => None,
        }
    }
}

/// Collect unsafe calls in MIR order, including tail calls, function pointers
/// and lowered intrinsics. A function without available MIR has no sites.
pub fn collect_unsafe_calls<'tcx>(tcx: TyCtxt<'tcx>, caller: DefId) -> Vec<UnsafeCallSite<'tcx>> {
    let mut sites = Vec::new();
    if !tcx.is_mir_available(caller) {
        return sites;
    }
    let body = tcx.optimized_mir(caller);
    for (block, data) in body.basic_blocks.iter_enumerated() {
        for (statement_index, stmt) in data.statements.iter().enumerate() {
            let (callee, args, destination) = match &stmt.kind {
                StatementKind::Intrinsic(intrinsic) => {
                    let args = match &**intrinsic {
                        NonDivergingIntrinsic::CopyNonOverlapping(copy) => {
                            vec![copy.src.clone(), copy.dst.clone(), copy.count.clone()]
                        }
                        NonDivergingIntrinsic::Assume(condition) => vec![condition.clone()],
                    };
                    (
                        intrinsic_api::lowered_mir_def_id(tcx, intrinsic),
                        args,
                        None,
                    )
                }
                StatementKind::Assign(assign)
                    if let (place, Rvalue::BinaryOp(op, operands)) = &**assign
                        && intrinsic_api::unchecked_binop_path(*op).is_some() =>
                {
                    let (lhs, rhs) = &**operands;
                    (None, vec![lhs.clone(), rhs.clone()], Some(place.local))
                }
                _ => continue,
            };
            sites.push(UnsafeCallSite {
                location: Location {
                    block,
                    statement_index,
                },
                callee,
                args,
                destination,
            });
        }
        let (func, args, destination) = match &data.rapx_terminator().kind {
            TerminatorKind::Call {
                func,
                args,
                destination,
                ..
            } => (func, args, Some(destination.local)),
            TerminatorKind::TailCall { func, args, .. } => (func, args, None),
            _ => continue,
        };
        if matches!(func, Operand::RuntimeChecks(_)) {
            continue;
        }
        let callee = match func.ty(body, tcx).kind_ref() {
            TyKind::FnDef(id, _) if is_unsafe_fn(tcx, *id) => Some(*id),
            TyKind::FnPtr(_, header) if header.safety().is_unsafe() => None,
            _ => continue,
        };
        sites.push(UnsafeCallSite {
            location: Location {
                block,
                statement_index: data.statements.len(),
            },
            callee,
            args: args.iter().map(|arg| arg.node.clone()).collect(),
            destination,
        });
    }
    sites
}
