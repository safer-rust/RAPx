//! Structural induction over the suffix consumed by an owning destructor.
//! Field-local pointer contracts alone cannot exclude a cycle. Establish the
//! representation invariant separately before generalizing the first visit.
mod representation;

use super::{
    builder::{self, BuilderChain},
    *,
};
use crate::{
    contract::AtomProperty,
    def_ids::{
        diagnostic_api,
        lang_api::{self, LangItem},
        type_ids,
    },
    util::mir_utils,
};
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{AggregateKind, START_BLOCK},
    ty::{GenericArgKind, Ty},
};

fn nonnull_method(tcx: TyCtxt<'_>, did: DefId, name: &str) -> bool {
    tcx.inherent_impl_of_assoc(did).is_some_and(|id| {
        tcx.type_of(id)
            .instantiate_identity()
            .skip_norm_wip()
            .ty_adt_def()
            .is_some_and(|adt| type_ids::is_std_nonnull(adt.did()))
    }) && tcx.item_name(did).as_str() == name
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Origin {
    Cursor,
    Head,
    Borrow,
    View,
    Next(usize),
    Raw,
    Boxed,
    Scalar,
}

pub(super) fn owned_suffix<'tcx>(
    graph: &PathGraph<'tcx>,
    target: &FunctionTarget<'tcx>,
    header: BasicBlock,
    limit: usize,
    budget: TargetTimeBudget,
) -> Option<(BasicBlock, Property<'tcx>)> {
    use Origin::*;
    let tcx = graph.tcx();
    let body = graph.cfg.body();
    let owner = tcx.trait_impl_of_assoc(target.def_id)?;
    if !lang_api::matches(tcx, tcx.impl_trait_id(owner), LangItem::Drop)
        || target.body.is_some()
        || budget.expired()
        || !other_api::uses_default_global_allocator(tcx)
    {
        return None;
    }
    let root = Local::from_usize(1);
    let list = body.local_decls[root].ty.peel_refs();
    let entry = &body.basic_blocks[START_BLOCK];
    if !matches!(entry.rapx_terminator().kind, TerminatorKind::Goto{target,..} if target == header)
    {
        return None;
    }
    let test = &body.basic_blocks[header];
    let TerminatorKind::SwitchInt { discr, targets, .. } = &test.rapx_terminator().kind else {
        return None;
    };
    let [stmt] = test.statements.as_slice() else {
        return None;
    };
    let StatementKind::Assign(a) = &stmt.kind else {
        return None;
    };
    let Rvalue::Discriminant(p) = a.1 else {
        return None;
    };
    let cursor = p.as_local()?;
    let link = body.local_decls[cursor].ty;
    let node = builder::link_target(tcx, link)?;
    if a.0.as_local()? != discr.place()?.as_local()?
        || targets.target_for_value(0) == targets.target_for_value(1)
    {
        return None;
    }
    let mut head = None;
    for stmt in &entry.statements {
        match &stmt.kind {
            StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop => {}
            StatementKind::Assign(a) => {
                let dst = a.0.as_local()?;
                let Rvalue::Use(Operand::Copy(src), ..) = a.1 else {
                    return None;
                };
                if dst == cursor && src.local == root && head.is_none() {
                    head = Some(deref_field(&src)?);
                } else if !body.local_decls[dst].ty.is_integral()
                    || !(src.as_local().is_some()
                        || src.local == root && deref_field(&src).is_some())
                {
                    return None;
                }
            }
            _ => return None,
        }
    }
    // Track a single Some iteration. No side exits except an unwind directly
    // out of the destructor. No use of a previous iteration's temporaries.
    let mut values = FxHashMap::from_iter([(cursor, Cursor)]);
    let mut block = targets.target_for_value(1);
    let mut seen = FxHashSet::from_iter([START_BLOCK, header]);
    let mut freed = false;
    let mut checks = Vec::new();
    let latch = loop {
        if !seen.insert(block) || budget.expired() {
            return None;
        }
        let data = &body.basic_blocks[block];
        for stmt in &data.statements {
            let a = match &stmt.kind {
                StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::Nop => continue,
                StatementKind::Assign(a) => a,
                _ => return None,
            };
            let dst = a.0.as_local()?;
            let ty = body.local_decls[dst].ty;
            let origin = match &a.1 {
                Rvalue::Use(Operand::Constant(_), ..) if ty.is_unit() => Scalar,
                Rvalue::Use(op, ..) => {
                    let src = op.place()?;
                    if ty.is_integral() && src.as_local().is_some() {
                        Scalar
                    } else if freed {
                        return None;
                    } else if let Some(l) = src.as_local() {
                        *values.get(&l)?
                    } else if is_some_payload(&src) && values.get(&src.local) == Some(&Cursor) {
                        Head
                    } else if values.get(&src.local) == Some(&View) && ty == link {
                        Next(deref_field(&src)?)
                    } else {
                        return None;
                    }
                }
                Rvalue::Ref(_, BorrowKind::Shared, src)
                    if !freed && values.get(&src.as_local()?) == Some(&Head) =>
                {
                    Borrow
                }
                _ => return None,
            };
            values.insert(dst, origin);
        }
        match &data.rapx_terminator().kind {
            TerminatorKind::Goto { target, .. } if *target == header && freed => break block,
            TerminatorKind::Goto { target, .. } => block = *target,
            // A discarded Box::from_raw result is dropped at the end of the statement.
            TerminatorKind::Drop { place, target, .. }
                if !freed
                    && values.get(&place.as_local()?) == Some(&Boxed)
                    && matches!(values.get(&cursor), Some(Next(_))) =>
            {
                freed = true;
                block = *target;
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                target: Some(dest),
                ..
            } => {
                let did = func.const_fn_def()?.0;
                let dst = destination.as_local()?;
                let origin = if body.local_decls[dst].ty.is_integral()
                    && args
                        .iter()
                        .all(|a| a.node.ty(&body.local_decls, tcx).is_integral())
                    && crate::analysis::dataflow::mir_effects::scalar_call_uses_only_local_storage(
                        tcx,
                        target.def_id,
                        func,
                    ) {
                    Scalar
                } else {
                    if freed {
                        return None;
                    }
                    let [arg] = &args[..] else { return None };
                    match *values.get(&arg.node.place()?.as_local()?)? {
                        Borrow if nonnull_method(tcx, did, "as_ref") && checks.is_empty() => {
                            checks.push(block);
                            View
                        }
                        Head if nonnull_method(tcx, did, "as_ptr") => Raw,
                        Raw if other_api::is_box_method(tcx, did, &["from_raw"])
                            && checks.len() == 1 =>
                        {
                            checks.push(block);
                            Boxed
                        }
                        Boxed
                            if diagnostic_api::is_drop(tcx, did)
                                && matches!(values.get(&cursor), Some(Next(_))) =>
                        {
                            freed = true;
                            Scalar
                        }
                        _ => return None,
                    }
                };
                values.insert(dst, origin);
                block = *dest;
            }
            _ => return None,
        }
    };
    if checks.len() != 2 || !target.all_checkpoints().map(|c| c.block).eq(checks) {
        return None;
    }
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        if seen.contains(&bb) {
            continue;
        }
        if !matches!(
            data.rapx_terminator().kind,
            TerminatorKind::Return | TerminatorKind::UnwindResume
        ) || !data.statements.iter().all(|s| match &s.kind {
            StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop => {
                true
            }
            StatementKind::Assign(a) => {
                a.0.as_local().is_some() && matches!(a.1, Rvalue::Use(Operand::Constant(_), ..))
            }
            _ => false,
        }) {
            return None;
        }
    }
    if seen.contains(&targets.target_for_value(0)) {
        return None;
    }
    let Next(next) = *values.get(&cursor)? else {
        return None;
    };
    let head = head?;
    // Checkpoint replay starts from the receiver's entry assumptions. Only
    // facts about the current endpoint carry over to an arbitrary suffix.
    let tail = representation::prove(tcx, target.def_id, list, node, head, next, limit, budget)?;
    let endpoints = FxHashMap::from_iter([(head, node), (tail, node)]);
    if target
        .caller_requires
        .iter()
        .any(|p| p.kind() == Some(PropertyKind::OwnedList))
    {
        return None;
    }
    builder::check_link_goals(&target.caller_requires, root, &endpoints)?;
    for kind in [
        PropertyKind::Allocated,
        PropertyKind::Typed,
        PropertyKind::Owning,
        PropertyKind::Align,
    ] {
        if !target.caller_requires.iter().any(|p| {
            p.kind() == Some(kind) && p.target_place().is_some_and(|place| {
                matches!(place.projections.first(), Some(crate::contract::ContractProjection::Field { index }) if *index == head)
            })
        }) { return None; }
    }
    let name =
        node.ty_adt_def()?.non_enum_variant().fields[rustc_abi::FieldIdx::from_usize(next)].name;
    Some((
        latch,
        Property::Atom(AtomProperty {
            kind: PropertyKind::OwnedList,
            contract_kind: ContractKind::Precond,
            origin: None,
            args: vec![
                PropertyArg::Expr(ContractExpr::Place(ContractPlace::local(
                    cursor.as_usize(),
                    vec![],
                ))),
                PropertyArg::Ident(name.to_string()),
            ],
        }),
    ))
}
