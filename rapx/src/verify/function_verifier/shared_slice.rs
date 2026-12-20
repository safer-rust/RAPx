//! Preserve a live shared slice when every operation retains its typed storage.

use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{
        BasicBlock, BinOp, Body, BorrowKind, CastKind, Local, Location, Operand, Place, Rvalue,
        StatementKind, TerminatorKind,
        visit::{NonMutatingUseContext, PlaceContext, Visitor},
    },
    ty::{Mutability, Ty, TyCtxt, TyKind},
};

use crate::{
    analysis::dataflow::{closure, mir_effects},
    compat::{MirTerminatorExt as _, Spanned},
    contract::{
        ContractExpr, PlaceBase, Property, PropertyArg, PropertyKind, RelOp,
        type_invariants::get_type_invariants_from_json,
    },
    verify::{
        checkpoint::CheckpointLocation,
        report::{CheckResult, PropertyCheckResult},
        target::FunctionTarget,
    },
};

/// Prove these exit obligations by preservation over the MIR operations,
/// including operations on cleanup paths. Each unsafe premise must already
/// have a complete checkpoint proof from the caller of this pass.
pub(in crate::verify) fn preserved_exit_invariants<'tcx>(
    tcx: TyCtxt<'tcx>,
    target: &FunctionTarget<'tcx>,
    results: &[PropertyCheckResult<'tcx>],
) -> Option<Vec<PropertyCheckResult<'tcx>>> {
    if !target.raw_ptr_deref_checks.is_empty() || !target.static_mut_checks.is_empty() {
        return None;
    }
    let body = target
        .body
        .unwrap_or_else(|| tcx.optimized_mir(target.def_id));
    if body
        .local_decls
        .iter()
        .any(|decl| matches!(decl.ty.kind(), TyKind::RawPtr(..)))
    {
        return None;
    }
    let mut preserved = Vec::new();
    for input in body.args_iter() {
        let ty = body.local_decls[input].ty;
        if matches!(ty.kind(), TyKind::Ref(_, pointee, Mutability::Not) if matches!(pointee.kind(), TyKind::Slice(_)))
            && binding_is_live(body, input)
        {
            preserved.extend(get_type_invariants_from_json(
                tcx,
                ty,
                PlaceBase::Local(input.as_usize()),
            ));
        }
    }
    if !target
        .invariants
        .iter()
        .all(|property| preserved.contains(property) && target.caller_requires.contains(property))
    {
        return None;
    }

    let mut exits = Vec::new();
    for (block, data) in body.basic_blocks.iter_enumerated() {
        if !data
            .statements
            .iter()
            .all(|statement| preserves_storage(&statement.kind))
        {
            return None;
        }
        match &data.rapx_terminator().kind {
            TerminatorKind::Return | TerminatorKind::UnwindResume => exits.push(block),
            TerminatorKind::Goto { .. }
            | TerminatorKind::SwitchInt { .. }
            | TerminatorKind::Assert { .. }
            | TerminatorKind::UnwindTerminate(_)
            | TerminatorKind::Unreachable => {}
            TerminatorKind::Drop { place, .. }
                if place.as_local().is_some_and(|local| {
                    (1..=body.arg_count).contains(&local.as_usize())
                        && matches!(body.local_decls[local].ty.kind(), TyKind::Param(_))
                }) => {}
            TerminatorKind::Call {
                func,
                args,
                destination,
                ..
            } if destination.as_local().is_some()
                && call_preserves_storage(tcx, target, body, block, func, args, results) => {}
            _ => return None,
        }
    }
    if exits.is_empty() {
        return None;
    }
    Some(
        exits
            .into_iter()
            .flat_map(|block| {
                target
                    .invariants
                    .iter()
                    .map(move |property| PropertyCheckResult {
                        checkpoint: CheckpointLocation {
                            caller: target.def_id,
                            block,
                        },
                        checkpoint_index: block.as_usize(),
                        callee_name: format!("invariants({block:?})"),
                        path_desc: "shared slice invariant preserved by MIR effects".into(),
                        property: property.clone(),
                        result: CheckResult::ProvedByRule,
                    })
            })
            .collect(),
    )
}

fn preserves_storage(statement: &StatementKind<'_>) -> bool {
    match statement {
        StatementKind::Assign(assign) if assign.0.as_local().is_some() => match &assign.1 {
            Rvalue::Use(..)
            | Rvalue::Ref(_, BorrowKind::Shared, _)
            | Rvalue::Discriminant(..)
            | Rvalue::UnaryOp(..)
            | Rvalue::Cast(CastKind::IntToInt, ..) => true,
            Rvalue::Ref(_, BorrowKind::Mut { .. }, place) => place.as_local().is_some(),
            Rvalue::Aggregate(kind, _) => {
                !matches!(&**kind, rustc_middle::mir::AggregateKind::RawPtr(..))
            }
            Rvalue::BinaryOp(op, _) => matches!(
                op,
                BinOp::Add
                    | BinOp::Sub
                    | BinOp::Div
                    | BinOp::Rem
                    | BinOp::Eq
                    | BinOp::Ne
                    | BinOp::Lt
                    | BinOp::Le
                    | BinOp::Gt
                    | BinOp::Ge
            ),
            _ => false,
        },
        StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop => true,
        _ => false,
    }
}

fn call_preserves_storage<'tcx>(
    tcx: TyCtxt<'tcx>,
    target: &FunctionTarget<'tcx>,
    body: &Body<'tcx>,
    block: BasicBlock,
    func: &Operand<'tcx>,
    args: &[Spanned<Operand<'tcx>>],
    results: &[PropertyCheckResult<'tcx>],
) -> bool {
    let Some((callee, _)) = func.const_fn_def() else {
        return false;
    };
    let ty = |index: usize| {
        args.get(index)
            .map(|arg| arg.node.ty(&body.local_decls, tcx))
    };
    if args.len() == 2 && closure::is_opaque_fn_call(tcx, callee) {
        // Opaque Rust callbacks can mutate captures and interior-mutable
        // values. A live shared reference retains its allocation and the
        // validity of its referent, including during unwinding.
        return matches!(ty(0).map(Ty::kind), Some(TyKind::Ref(_, receiver, Mutability::Mut)) if matches!(receiver.kind(), TyKind::Param(_)))
            && matches!(ty(1).map(Ty::kind), Some(TyKind::Tuple(fields)) if fields.iter().all(|field| {
                field.is_integral() || field.is_bool() || matches!(field.kind(), TyKind::Ref(_, _, Mutability::Not))
            }));
    }
    let safety = crate::util::mir_scan::get_fn_safety(tcx, callee);
    let checked = safety == rustc_hir::Safety::Safe
        || (ty(1) == Some(tcx.types.usize)
            && proved_call_premise(target, block, callee, results, slice_index_premise))
        || (ty(0) == Some(tcx.types.bool)
            && proved_call_premise(target, block, callee, results, assertion_premise));
    checked && mir_effects::call_preserves_storage(tcx, target.def_id, func)
}

fn proved_call_premise<'tcx>(
    target: &FunctionTarget<'tcx>,
    block: BasicBlock,
    callee: DefId,
    results: &[PropertyCheckResult<'tcx>],
    expected: impl Fn(&Property<'tcx>) -> bool,
) -> bool {
    target.checkpoints.iter().any(|checkpoint| {
        checkpoint.block == block
            && checkpoint.callee == Some(callee)
            && target
                .properties_for_callsite(checkpoint)
                .iter()
                .any(|property| {
                    expected(property)
                        && results.iter().any(|result| {
                            result.checkpoint == checkpoint.location()
                                && result.property == *property
                                && result.result.is_proved()
                        })
                })
    })
}

fn argument(expr: &ContractExpr<'_>, index: usize) -> bool {
    matches!(expr, ContractExpr::Place(place) if place.projections.is_empty() && place.base.to_local().as_usize() == index + 1)
}

fn assertion_premise(property: &Property<'_>) -> bool {
    property.kind() == Some(PropertyKind::ValidNum)
        && matches!(property.args(), [PropertyArg::Predicates(predicates)] if predicates.iter().any(|pred| {
            pred.op == RelOp::Ne && argument(&pred.lhs, 0) && matches!(pred.rhs, ContractExpr::Const(0))
        }))
}

fn slice_index_premise(property: &Property<'_>) -> bool {
    property.kind() == Some(PropertyKind::InBound)
        && matches!(property.args(), [PropertyArg::Expr(ContractExpr::IndexAccess { slice, index })]
            if argument(slice, 0) && argument(index, 1))
}

fn binding_is_live(body: &Body<'_>, local: Local) -> bool {
    struct BindingUse {
        local: Local,
        invalidated: bool,
    }
    impl<'tcx> Visitor<'tcx> for BindingUse {
        fn visit_place(&mut self, place: &Place<'tcx>, context: PlaceContext, _: Location) {
            self.invalidated |= place.as_local() == Some(self.local)
                && (context.is_mutating_use()
                    || context.may_observe_address()
                    || matches!(
                        context,
                        PlaceContext::NonMutatingUse(NonMutatingUseContext::Move)
                    ));
        }
        fn visit_statement(
            &mut self,
            statement: &rustc_middle::mir::Statement<'tcx>,
            location: Location,
        ) {
            self.invalidated |=
                matches!(statement.kind, StatementKind::StorageDead(local) if local == self.local);
            self.super_statement(statement, location);
        }
    }
    let mut uses = BindingUse {
        local,
        invalidated: false,
    };
    uses.visit_body(body);
    !uses.invalidated
}
