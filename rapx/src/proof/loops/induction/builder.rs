//! Induction for a private accumulator fed by an owning iterator.
//! A constructor and step can establish the full type invariant.
//! For endpoint induction, initially every optional link is absent. Each step may retain an endpoint
//! or replace it with a fresh allocation, and may install fresh links in old
//! nodes. No pointer from the input payload may become an endpoint.

use super::{
    LoopVerifier, deref_field, entry_paths_to, is_some_payload, link_payload_field,
    reentered_from_outside,
};
use crate::{
    analysis::{
        dataflow::mir_effects::{OwnedVecIteratorCall, owned_vec_iterator_call},
        path::graph::PathGraph,
    },
    compat::{FxHashMap, FxHashSet, MirTerminatorExt as _},
    contract::{ContractExpr, PlaceBase, Property, PropertyArg, PropertyKind, RelOp},
    def_ids::{
        diagnostic_api,
        lang_api::{self, LangItem},
        other_api, type_ids,
    },
    limit::TargetTimeBudget,
    proof::result::CheckResult,
    util::mir_utils,
    vm::{LoopProofTarget, SliceCursor, outcome::ExecutionStatus},
};
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{
        AggregateKind, BasicBlock, BinOp, Body, BorrowKind, Local, Operand, Place, ProjectionElem,
        Rvalue, StatementKind, TerminatorKind,
    },
    ty::{Ty, TyCtxt, TyKind},
};

enum Evidence<'tcx> {
    Endpoints(FxHashMap<usize, Ty<'tcx>>),
    // A candidate until the verifier proves both bodies independently.
    Methods { init: DefId, step: DefId },
}

pub(crate) struct BuilderReturn<'tcx> {
    evidence: Evidence<'tcx>,
    pub header: BasicBlock,
    iter: Local,
    receiver: Local,
}

#[derive(Default)]
struct StepWrites {
    locals: FxHashSet<Local>,
    snapshots: FxHashMap<Local, usize>,
}

impl<'tcx> LoopVerifier<'_, 'tcx> {
    pub(super) fn prove_builder_loop(
        &mut self,
        target: &LoopProofTarget,
        links: &[Property<'tcx>],
        numbers: &[Property<'tcx>],
    ) -> Option<BuilderReturn<'tcx>> {
        let header = target.header;
        let tcx = self.graph.tcx();
        let body = self.graph.cfg.body();
        let TerminatorKind::Call { func, args, .. } =
            &body.basic_blocks[header].rapx_terminator().kind
        else {
            return None;
        };
        if owned_vec_iterator_call(tcx, body, func, args)? != OwnedVecIteratorCall::Next
            || reentered_from_outside(self.graph, header)
        {
            return None;
        }
        let paths = self.iteration_paths(header, &[], None)?;
        let [path] = paths.as_slice() else {
            return None;
        };
        let (iter, receiver, call, writes) = builder_step(header, body, path)?;
        let ty = body.local_decls[receiver].ty;
        let TyKind::Adt(adt, args) = ty.kind() else {
            return None;
        };
        if !adt.is_struct() {
            return None;
        }
        let (callee, _) = call.const_fn_def()?;
        if !callee.is_local() || !tcx.is_mir_available(callee) {
            return None;
        }
        let graph = PathGraph::new(tcx, callee);
        let method = graph.cfg.body();
        if method.arg_count != 2 || method.local_decls[Local::from_usize(1)].ty.peel_refs() != ty {
            return None;
        }
        // For an empty invariant we can also induct over the entire object.
        // Keep the endpoint proof available for builders without a constructor.
        if links.is_empty()
            && numbers.is_empty()
            && ty == body.return_ty()
            && other_api::uses_default_global_allocator(tcx)
            && crate::util::fn_info::is_mut_self_method(tcx, callee)
            && identity_call(tcx, call).is_some()
            && let Some(incoming) = self.entry_paths(header)
            && let [entry] = incoming.as_slice()
            && let Some(init) = builder_init(tcx, body, entry, receiver, iter)
        {
            return Some(BuilderReturn {
                header,
                iter,
                receiver,
                evidence: Evidence::Methods { init, step: callee },
            });
        }
        let mut endpoints = FxHashMap::default();
        for (i, field) in adt.non_enum_variant().fields.iter().enumerate() {
            let field_ty = mir_utils::field_ty(tcx, field, args);
            if let Some(node) = link_target(tcx, field_ty) {
                // A link inside the node guarantees a nonzero allocation even
                // with an unknown generic payload. A Box of a ZST need not be fresh.
                let TyKind::Adt(def, params) = node.kind() else {
                    return None;
                };
                if !def.is_struct()
                    || !def
                        .non_enum_variant()
                        .fields
                        .iter()
                        .any(|f| link_target(tcx, mir_utils::field_ty(tcx, f, params)).is_some())
                {
                    return None;
                }
                endpoints.insert(i, node);
            }
        }
        let mut count = None;
        let mut remaining = self.path_limit;
        for (block, data) in method.basic_blocks.iter_enumerated() {
            if !matches!(data.rapx_terminator().kind, TerminatorKind::Return) {
                continue;
            }
            let end = block.as_usize();
            let returns = entry_paths_to(&graph, end, remaining, self.cache.budget)?;
            remaining -= returns.len();
            for path in returns {
                let field = append_effect(&graph, &path, &endpoints, None, numbers.is_empty())?;
                if count.replace(field).is_some_and(|other| other != field) {
                    return None;
                }
            }
        }
        let count = count?;
        check_link_goals(links, receiver, &endpoints)?;
        let (bounds, snapshots) = length_bounds(body, numbers, receiver, count, iter, &writes)?;
        let incoming = self.entry_paths(header)?;
        let cursor = SliceCursor::new(
            tcx,
            target.def_id,
            iter,
            body.local_decls[iter].ty,
            super::cursors::checkable_slice_next,
        )?;
        for mut state in self.replay_loop_entries(Some(&incoming)).ok()? {
            if state.execution_status() != ExecutionStatus::Complete || self.cache.budget.expired()
            {
                return None;
            }
            for &i in endpoints.keys() {
                if !state.path_implies(&state.field_value(receiver, &[i])?.discriminant()?.eq(0)) {
                    return None;
                }
            }
            // On the Some edge, next decreases remaining by one and every
            // normal method return increments the same usize field once.
            // Prove the stronger conservation law even for a lone upper bound.
            let len = &state.field_value(receiver, &[count])?.z3_term;
            if !state.path_implies(&len.eq(0)) {
                return None;
            }
            for &local in &snapshots {
                if !state.path_implies(&state.local_value(local)?.z3_term.eq(len)) {
                    return None;
                }
            }
            let left = state.std_iter_remaining(iter)?;
            for &bound in &bounds {
                if !state.path_implies(&(len + &left).eq(&state.local_value(bound)?.z3_term)) {
                    return None;
                }
            }
            state.generalize_slice_cursor(&cursor)?;
        }
        for fact in links.iter().chain(numbers) {
            self.record(
                target,
                "first entry",
                "empty endpoints and initial length".into(),
                fact,
                CheckResult::ProvedByRule,
            );
            self.record(
                target,
                "backedge",
                "private allocation and iterator progress".into(),
                fact,
                CheckResult::ProvedByRule,
            );
        }
        Some(BuilderReturn {
            header,
            iter,
            receiver,
            evidence: Evidence::Endpoints(endpoints),
        })
    }
}

fn check_link_goals<'tcx>(
    links: &[Property<'tcx>],
    receiver: Local,
    endpoints: &FxHashMap<usize, Ty<'tcx>>,
) -> Option<()> {
    for fact in links {
        let [PropertyArg::Expr(ContractExpr::Place(place)), rest @ ..] = fact.args() else {
            return None;
        };
        let index = link_payload_field(place)?;
        let node = endpoints.get(&index)?;
        if place.local_base()? != receiver.as_usize()
            || !(super::is_link_fact(fact, *node)
                || matches!((fact.kind()?, rest), (PropertyKind::Alias, [])))
        {
            return None;
        }
    }
    Some(())
}

fn length_bounds(
    body: &Body<'_>,
    numbers: &[Property<'_>],
    receiver: Local,
    count: usize,
    iter: Local,
    writes: &StepWrites,
) -> Option<(FxHashSet<Local>, FxHashSet<Local>)> {
    let mut snapshots = FxHashSet::default();
    let mut bounds = FxHashSet::default();
    for fact in numbers {
        let [PropertyArg::Predicates(preds)] = fact.args() else {
            return None;
        };
        for pred in preds {
            let ContractExpr::Place(bound) = &pred.rhs else {
                return None;
            };
            let local = Local::from_usize(bound.local_base()?);
            if !bound.projections.is_empty()
                || writes.locals.contains(&local)
                || !body.local_decls[local].ty.is_usize()
            {
                return None;
            }
            let lhs = match (&pred.lhs, pred.op) {
                (lhs, RelOp::Le) => lhs,
                (
                    ContractExpr::Binary {
                        op: crate::contract::BinOp::Add,
                        lhs,
                        rhs,
                    },
                    RelOp::Eq,
                ) if matches!(&**rhs, ContractExpr::Len(arg, None)
                            if matches!(&**arg, ContractExpr::Place(p) if p.local_base() == Some(iter.as_usize()) && p.projections.is_empty())) =>
                {
                    &**lhs
                }
                _ => return None,
            };
            let ContractExpr::Place(field) = lhs else {
                return None;
            };
            let source = Local::from_usize(field.local_base()?);
            if field.projections.is_empty() && writes.snapshots.get(&source) == Some(&count) {
                snapshots.insert(source);
            } else if source != receiver || field.plain_field_path()? != [count] {
                return None;
            }
            bounds.insert(local);
        }
    }
    Some((bounds, snapshots))
}

pub(super) fn link_target<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<Ty<'tcx>> {
    let TyKind::Adt(option, args) = ty.kind() else {
        return None;
    };
    if !lang_api::matches(tcx, option.did(), LangItem::Option) {
        return None;
    }
    let ptr = args.type_at(0);
    type_ids::is_std_nonnull(ptr.ty_adt_def()?.did()).then_some(())?;
    mir_utils::pointee_ty(ptr)
}

// Only reuse a generic proof with the same parameter binding.
fn identity_call<'tcx>(tcx: TyCtxt<'tcx>, func: &Operand<'tcx>) -> Option<DefId> {
    let (id, args) = func.const_fn_def()?;
    (id.is_local()
        && tcx.is_mir_available(id)
        && args == rustc_middle::ty::GenericArgs::identity_for_item(tcx, id))
    .then_some(id)
}

/// The only live objects at the header are the result of a nullary
/// constructor and the input Vec's owning iterator. Track their origins
/// through moves and reject intervening writes, calls or alternative paths.
fn builder_init<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    path: &[usize],
    receiver: Local,
    iter: Local,
) -> Option<DefId> {
    use crate::util::fn_info::{FnKind, get_type};
    if body.arg_count != 1 {
        return None;
    }
    let mut source = Local::from_usize(1);
    let mut init = None;
    let mut converted = false;
    for edge in path.windows(2) {
        let block = &body.basic_blocks[BasicBlock::from_usize(edge[0])];
        for stmt in &block.statements {
            match &stmt.kind {
                StatementKind::StorageLive(l) | StatementKind::StorageDead(l)
                    if *l != source && !(init.is_some() && *l == receiver) => {}
                StatementKind::Nop => {}
                StatementKind::Assign(a) => {
                    let dst = a.0.as_local()?;
                    if dst == receiver || dst == source {
                        return None;
                    }
                    match &a.1 {
                        Rvalue::Use(Operand::Constant(_), ..)
                            if body.local_decls[dst].ty.is_bool() => {}
                        Rvalue::Use(Operand::Move(p), ..) if p.as_local() == Some(source) => {
                            source = dst
                        }
                        _ => return None,
                    }
                }
                _ => return None,
            }
        }
        match &block.rapx_terminator().kind {
            TerminatorKind::Goto { target, .. } if target.as_usize() == edge[1] => {}
            TerminatorKind::Call {
                func,
                args,
                destination,
                target: Some(next),
                ..
            } if next.as_usize() == edge[1] => {
                let dst = destination.as_local()?;
                if args.is_empty() && dst == receiver && init.is_none() {
                    let id = identity_call(tcx, func)?;
                    if get_type(tcx, id) != FnKind::Constructor
                        || tcx.optimized_mir(id).return_ty() != body.return_ty()
                    {
                        return None;
                    }
                    init = Some(id);
                } else if !converted
                    && dst != receiver
                    && owned_vec_iterator_call(tcx, body, func, args)
                        == Some(OwnedVecIteratorCall::IntoIter)
                    && args[0].node.place()?.as_local() == Some(source)
                {
                    source = dst;
                    converted = true;
                } else {
                    return None;
                }
            }
            _ => return None,
        }
    }
    (converted && source == iter).then_some(init?)
}

// Require an unambiguous Some edge, with only the yielded item passed to
// the receiver. All loop temporaries are single-assignment on this path.
fn builder_step<'a, 'tcx>(
    header: BasicBlock,
    body: &'a Body<'tcx>,
    path: &[usize],
) -> Option<(Local, Local, &'a Operand<'tcx>, StepWrites)> {
    let mut writes = FxHashSet::default();
    let mut snapshots = FxHashMap::default();
    let mut storage = FxHashSet::default();
    let mut borrows = FxHashMap::default();
    let mut next_result = None;
    let mut tag = None;
    let mut some = false;
    let mut item = None;
    let mut iterator = None;
    let mut call: Option<(Local, &Operand<'tcx>)> = None;
    for edge in path.windows(2) {
        let data = &body.basic_blocks[BasicBlock::from_usize(edge[0])];
        let next = BasicBlock::from_usize(edge[1]);
        if data.is_cleanup {
            return None;
        }
        for stmt in &data.statements {
            match stmt.kind {
                StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => {
                    storage.insert(l);
                    continue;
                }
                StatementKind::Nop => continue,
                _ => {}
            }
            let StatementKind::Assign(assign) = &stmt.kind else {
                return None;
            };
            let dst = assign.0.as_local()?;
            if !writes.insert(dst) {
                return None;
            }
            match &assign.1 {
                Rvalue::Ref(_, BorrowKind::Mut { .. }, place) => {
                    let borrowed = match &place.projection[..] {
                        [] => place.local,
                        [ProjectionElem::Deref] => *borrows.get(&place.local)?,
                        _ => return None,
                    };
                    borrows.insert(dst, borrowed);
                }
                Rvalue::Discriminant(place) if Some(place.as_local()?) == next_result => {
                    tag = Some(dst)
                }
                Rvalue::Use(Operand::Constant(_), ..) if body.local_decls[dst].ty.is_unit() => {}
                Rvalue::Use(op, ..) if call.is_some() && body.local_decls[dst].ty.is_usize() => {
                    // Only a copy made after the append can stand for the new count.
                    let p = op.place()?;
                    let field = match &p.projection[..] {
                        [ProjectionElem::Field(index, _)] if p.local == call?.0 => index.as_usize(),
                        [] => *snapshots.get(&p.local)?,
                        _ => return None,
                    };
                    snapshots.insert(dst, field);
                }
                Rvalue::Use(op, ..) if item.is_some() && op.place()?.as_local() == item => {
                    item = Some(dst)
                }
                Rvalue::Use(op, ..) if some => {
                    let p = op.place()?;
                    if Some(p.local) != next_result || !is_some_payload(&p) {
                        return None;
                    }
                    item = Some(dst);
                }
                _ => return None,
            }
        }
        match &data.rapx_terminator().kind {
            TerminatorKind::Goto { .. } => {}
            TerminatorKind::SwitchInt { discr, targets, .. }
                if Some(discr.place()?.as_local()?) == tag
                    && targets.target_for_value(1) == next
                    && targets.target_for_value(0) != next =>
            {
                some = true
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                target: Some(target),
                ..
            } if *target == next => {
                let dest = destination.as_local()?;
                if !writes.insert(dest) {
                    return None;
                }
                let root = *borrows.get(&args.first()?.node.place()?.as_local()?)?;
                if edge[0] == header.as_usize() {
                    iterator = Some(root);
                    next_result = Some(dest);
                } else if some
                    && args.len() == 2
                    && Some(args[1].node.place()?.as_local()?) == item
                    && body.local_decls[dest].ty.is_unit()
                    && call.is_none()
                {
                    call = Some((root, func));
                } else {
                    return None;
                }
            }
            _ => return None,
        }
    }
    snapshots.retain(|l, _| !storage.contains(l));
    writes.extend(storage);
    let (receiver, func) = call?;
    let iter = iterator?;
    if receiver.as_usize() <= body.arg_count
        || writes.contains(&receiver)
        || writes.contains(&iter)
        || borrows.values().any(|l| *l != iter && *l != receiver)
    {
        return None;
    }
    Some((
        iter,
        receiver,
        func,
        StepWrites {
            locals: writes,
            snapshots,
        },
    ))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Origin {
    Boxed,
    Leaked,
    Fresh,
    Link,
    Old,
    Borrow,
    Node,
    Tag,
    Increment,
    Checked,
    EmptyLink,
    Endpoint(usize),
    Other,
}

#[derive(Clone, Copy)]
pub(super) enum LinkRule {
    // Allocation order requires all new edges to point from old to fresh.
    Terminal(usize),
    Acyclic { root: usize, field: usize },
}

/// Check every return path and reject effects outside the covered paths.
pub(super) fn only_inserts<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    owner: Ty<'tcx>,
    endpoints: &FxHashMap<usize, Ty<'tcx>>,
    rule: LinkRule,
    raw: bool,
    limit: usize,
    budget: TargetTimeBudget,
) -> Option<()> {
    if body.arg_count != 2
        || body.local_decls[Local::from_usize(1)].ty.peel_refs() != owner
        || !matches!(
            body.local_decls[Local::from_usize(2)].ty.kind(),
            TyKind::Param(_)
        )
        || !body.return_ty().is_unit()
    {
        return None;
    }
    let writer = PathGraph::new(tcx, body.source.def_id());
    let mut created = false;
    let mut covered = FxHashSet::default();
    let mut remaining = limit;
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        if matches!(data.rapx_terminator().kind, TerminatorKind::Return) {
            let paths = entry_paths_to(&writer, bb.as_usize(), remaining, budget)?;
            remaining -= paths.len();
            for path in paths {
                append_effect(&writer, &path, endpoints, Some(rule), true)?;
                covered.extend(path);
                created = true;
            }
        }
    }
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        if covered.contains(&bb.as_usize()) {
            continue;
        }
        if !data.statements.is_empty() {
            return None;
        }
        match &data.rapx_terminator().kind {
            TerminatorKind::UnwindResume | TerminatorKind::Unreachable => {}
            // The null constructor before Box::new has an unwind edge
            // that drops the payload before the node is allocated.
            TerminatorKind::Drop { place, .. }
                if raw
                    && data.is_cleanup
                    && place.as_local().is_some()
                    && matches!(body.local_decls[place.local].ty.kind(), TyKind::Param(_)) => {}
            _ => return None,
        }
    }

    (created && !budget.expired()).then_some(())
}

// The only allowed indirect store outside the receiver installs a freshly
// allocated link through an endpoint selected on its Some branch.
pub(super) fn append_effect<'tcx>(
    graph: &PathGraph<'tcx>,
    path: &[usize],
    endpoints: &FxHashMap<usize, Ty<'tcx>>,
    rule: Option<LinkRule>,
    allow_wrapping_count: bool,
) -> Option<usize> {
    use Origin::*;
    let tcx = graph.tcx();
    let body = graph.cfg.body();
    let root = Local::from_usize(1);
    let mut locals = FxHashMap::default();
    locals.insert(Local::from_usize(2), Other);
    let mut tested = None;
    let mut present = None;
    let mut count = None;
    let mut increment = None;
    let mut allocated = false;
    let mut borrowed = false;
    let mut published = false;
    let mut protected_field = None;
    let raw = rule.is_some()
        && endpoints.keys().any(|&index| {
            mir_utils::projected_field_ty(tcx, body.local_decls[root].ty, &[index])
                .is_some_and(|ty| ty.is_raw_ptr())
        });
    let field = |p: &Place<'tcx>| deref_field(p).filter(|_| p.local == root);
    for (pos, &index) in path.iter().enumerate() {
        let data = &body.basic_blocks[BasicBlock::from_usize(index)];
        if data.is_cleanup {
            return None;
        }
        for stmt in &data.statements {
            if matches!(
                stmt.kind,
                StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop
            ) {
                continue;
            }
            let StatementKind::Assign(assign) = &stmt.kind else {
                return None;
            };
            let (dest, value) = &**assign;
            let dst_ty = dest.ty(&body.local_decls, tcx).ty;
            if dest.is_indirect() {
                if allow_wrapping_count
                    && count.is_none()
                    && dst_ty.is_usize()
                    && dest.local == root
                    && let Rvalue::BinaryOp(BinOp::Add, args) = value
                    && args.0.place()? == *dest
                    && let Operand::Constant(step) = &args.1
                    && mir_utils::eval_const_bits(tcx, graph.def_id(), step.const_) == Some(1)
                {
                    count = Some(field(dest)?);
                    continue;
                }
                let Rvalue::Use(op, ..) = value else {
                    return None;
                };
                let source = op.place()?;
                if locals.get(&source.local) == Some(&Checked)
                    && matches!(&source.projection[..], [ProjectionElem::Field(f,_)] if f.as_usize() == 0)
                    && Some(field(dest)?) == increment
                    && count.is_none()
                {
                    count = increment;
                } else if source.as_local().is_some()
                    && locals.get(&source.local) == Some(&Link)
                    && (link_target(tcx, dst_ty).is_some() || (raw && dst_ty.is_raw_ptr()))
                    && let Some(index) = deref_field(dest)
                    && (dest.local == root
                        || locals.get(&dest.local) == Some(&Node)
                        || (raw
                            && !published
                            && matches!(locals.get(&dest.local), Some(Endpoint(_)))))
                {
                    if dest.local == root {
                        published = true;
                        present = None;
                    } else if protected_field == Some(index) {
                        // A link back to the fresh prefix could close a cycle.
                        return None;
                    }
                } else {
                    return None;
                }
                continue;
            }
            let dst = dest.as_local()?;
            if dst == root || locals.contains_key(&dst) {
                return None;
            }
            let origin = match value {
                Rvalue::Use(Operand::Constant(_), ..) if dst_ty.is_unit() => Other,
                Rvalue::Use(op, ..) => {
                    let p = op.place()?;
                    if let Some(l) = p.as_local() {
                        *locals.get(&l)?
                    } else if let Some(index) = field(&p).filter(|i| endpoints.contains_key(i)) {
                        Endpoint(index)
                    } else if p.local == root
                        && (rule.is_none() || !published)
                        && matches!(&p.projection[..],
                        [ProjectionElem::Deref, ProjectionElem::Field(f,_), ProjectionElem::Downcast(_,v), ProjectionElem::Field(k,_)]
                        if Some(f.as_usize()) == present && v.as_usize() == 1 && k.as_usize() == 0)
                    {
                        Old
                    } else {
                        return None;
                    }
                }
                Rvalue::Aggregate(kind, ops) => {
                    let AggregateKind::Adt(id, variant, ..) = &**kind else {
                        return None;
                    };
                    if link_target(tcx, dst_ty).is_some() {
                        if variant.as_usize() == 1
                            && ops.len() == 1
                            && locals.get(&ops.iter().next()?.place()?.as_local()?) == Some(&Fresh)
                        {
                            Link
                        } else if variant.as_usize() == 0 && ops.is_empty() {
                            EmptyLink
                        } else {
                            return None;
                        }
                    } else if tcx.adt_def(*id).is_struct()
                        && ops.iter().all(|op| {
                            op.place().and_then(|p| p.as_local()).is_some_and(|l| {
                                matches!(locals.get(&l), Some(Other | EmptyLink | Endpoint(_)))
                            })
                        })
                    {
                        if let Some(rule) = rule {
                            let (field, allowed_root) = match rule {
                                LinkRule::Terminal(field) => (field, None),
                                LinkRule::Acyclic { field, root } => (field, Some(root)),
                            };
                            let edge = ops
                                .get(rustc_abi::FieldIdx::from_usize(field))?
                                .place()?
                                .as_local()?;
                            match locals.get(&edge)? {
                                EmptyLink => {}
                                // A fresh prefix may reuse the proven chain at its own
                                // root, provided no old traversal edge is rewritten.
                                Endpoint(i) if raw && Some(*i) == allowed_root => {
                                    protected_field = Some(field);
                                }
                                _ => return None,
                            }
                        }
                        Other
                    } else {
                        return None;
                    }
                }
                Rvalue::Ref(_, BorrowKind::Mut { .. }, p)
                    if !borrowed && locals.get(&p.as_local()?) == Some(&Old) =>
                {
                    borrowed = true;
                    Borrow
                }
                Rvalue::Discriminant(p) if tested.is_none() => {
                    tested = Some(field(p)?);
                    endpoints.get(&tested?)?;
                    Tag
                }
                Rvalue::BinaryOp(BinOp::AddWithOverflow, args)
                    if increment.is_none()
                        && args.0.ty(&body.local_decls, tcx).is_usize()
                        && let Operand::Constant(step) = &args.1
                        && mir_utils::eval_const_bits(tcx, graph.def_id(), step.const_)
                            == Some(1) =>
                {
                    increment = Some(field(&args.0.place()?)?);
                    Increment
                }
                _ => return None,
            };
            locals.insert(dst, origin);
        }
        let next = path.get(pos + 1).copied().map(BasicBlock::from_usize);
        match &data.rapx_terminator().kind {
            TerminatorKind::Goto { .. } => {}
            TerminatorKind::Return if next.is_none() && allocated => {
                return count;
            }
            TerminatorKind::SwitchInt { discr, targets, .. }
                if locals.get(&discr.place()?.as_local()?) == Some(&Tag) =>
            {
                if Some(targets.target_for_value(1)) == next
                    && Some(targets.target_for_value(0)) != next
                {
                    present = tested;
                }
            }
            TerminatorKind::Assert {
                cond,
                expected: false,
                target,
                ..
            } if Some(*target) == next => {
                let p = cond.place()?;
                if locals.get(&p.local) != Some(&Increment)
                    || !matches!(&p.projection[..], [ProjectionElem::Field(f,_)] if f.as_usize() == 1)
                {
                    return None;
                }
                locals.insert(p.local, Checked);
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                target: Some(target),
                ..
            } if raw
                && Some(*target) == next
                && args.is_empty()
                && diagnostic_api::is_ptr_null_mut(tcx, func.const_fn_def()?.0) =>
            {
                let dst = destination.as_local()?;
                if dst == root || locals.insert(dst, EmptyLink).is_some() {
                    return None;
                }
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                target: Some(target),
                ..
            } if Some(*target) == next && args.len() == 1 => {
                let callee = func.const_fn_def()?.0;
                let src = args[0].node.place()?.as_local()?;
                let dst = destination.as_local()?;
                if dst == root || locals.contains_key(&dst) {
                    return None;
                }
                let ty = body.local_decls[dst].ty;
                let origin = match *locals.get(&src)? {
                    Endpoint(_) if raw && diagnostic_api::is_ptr_is_null(tcx, callee) => Tag,
                    Boxed
                        if raw
                            && other_api::box_method(tcx, callee)
                                == Some(other_api::BoxMethod::IntoRaw) =>
                    {
                        Link
                    }
                    Other
                        if !allocated
                            && other_api::box_method(tcx, callee)
                                == Some(other_api::BoxMethod::New)
                            && endpoints.values().any(|t| *t == body.local_decls[src].ty) =>
                    {
                        allocated = true;
                        Boxed
                    }
                    Boxed
                        if other_api::box_method(tcx, callee)
                            == Some(other_api::BoxMethod::Leak) =>
                    {
                        Leaked
                    }
                    Leaked
                        if other_api::is_non_null_from(tcx, callee, ty)
                            && mir_utils::pointee_ty(ty)
                                == mir_utils::pointee_ty(body.local_decls[src].ty) =>
                    {
                        Fresh
                    }
                    Borrow
                        if other_api::non_null_method(tcx, callee)
                            == Some(other_api::NonNullMethod::AsMut) =>
                    {
                        Node
                    }
                    _ => return None,
                };
                locals.insert(dst, origin);
            }
            _ => return None,
        }
    }
    None
}

/// Transport the accumulator facts through the exhausted iterator's None edge.
/// An empty global Vec iterator drops no elements and frees only its buffer.
/// The accumulator is created independently of the iterator storage.
pub(crate) fn direct_return<'tcx>(
    graph: &PathGraph<'tcx>,
    invariants: &[Property<'tcx>],
    proof: BuilderReturn<'tcx>,
    prove_methods: impl FnOnce(DefId, DefId) -> bool,
) -> Option<BasicBlock> {
    let BuilderReturn {
        evidence,
        header,
        iter,
        receiver,
    } = proof;
    let body = graph.cfg.body();
    let TyKind::Adt(_, args) = body.local_decls[iter].ty.kind() else {
        return None;
    };
    if args.types().nth(1)?.ty_adt_def()?.did() != graph.tcx().lang_items().global_alloc_ty()? {
        return None;
    }
    // builder_step already checked the borrow, next call and Some backedge.
    let TerminatorKind::Call {
        target: Some(branch),
        destination,
        ..
    } = &body.basic_blocks[header].rapx_terminator().kind
    else {
        return None;
    };
    let switch = &body.basic_blocks[*branch];
    let TerminatorKind::SwitchInt { discr, targets, .. } = &switch.rapx_terminator().kind else {
        return None;
    };
    let tag = discr.place()?.as_local()?;
    if !switch.statements.iter().any(|stmt| {
        matches!(&stmt.kind,
        StatementKind::Assign(a) if a.0.as_local() == Some(tag)
            && matches!(&a.1, Rvalue::Discriminant(p) if p == destination))
    }) {
        return None;
    }
    let mut block = targets.target_for_value(0);
    if block == targets.target_for_value(1) {
        return None;
    }
    let mut previous = *branch;
    let mut dropped = false;
    let mut moved = false;
    let predecessors = body.basic_blocks.predecessors();
    if predecessors[*branch].as_slice() != [header] {
        return None;
    }
    // Reject return paths bypassing the header or joining from a break.
    for _ in 0..body.basic_blocks.len() {
        let data = &body.basic_blocks[block];
        if data.is_cleanup || predecessors[block].as_slice() != [previous] {
            return None;
        }
        for statement in &data.statements {
            match &statement.kind {
                StatementKind::StorageLive(l) | StatementKind::StorageDead(l)
                    if *l != rustc_middle::mir::RETURN_PLACE
                        && (*l != receiver || moved)
                        && (*l != iter || dropped) => {}
                StatementKind::Nop => {}
                StatementKind::Assign(a)
                    if matches!(a.1, Rvalue::Use(Operand::Constant(_), ..))
                        && body.local_decls[a.0.as_local()?].ty.is_unit() => {}
                StatementKind::Assign(a)
                    if dropped
                        && !moved
                        && a.0.as_local() == Some(rustc_middle::mir::RETURN_PLACE)
                        && matches!(&a.1, Rvalue::Use(Operand::Move(p), ..) if p.as_local() == Some(receiver)) =>
                {
                    moved = true
                }
                _ => return None,
            }
        }
        previous = block;
        match &data.rapx_terminator().kind {
            TerminatorKind::Goto { target, .. } => block = *target,
            TerminatorKind::Drop { place, target, .. }
                if !dropped && place.as_local() == Some(iter) =>
            {
                dropped = true;
                block = *target;
            }
            TerminatorKind::Return if moved => break,
            _ => return None,
        }
    }
    let mut returns = body
        .basic_blocks
        .iter_enumerated()
        .filter_map(|(bb, data)| {
            matches!(data.rapx_terminator().kind, TerminatorKind::Return).then_some(bb)
        });
    if !moved || previous != block || returns.next()? != block || returns.next().is_some() {
        return None;
    }

    let endpoints = match evidence {
        Evidence::Methods { init, step } => return prove_methods(init, step).then_some(block),
        Evidence::Endpoints(endpoints) => endpoints,
    };
    for property in invariants {
        let Property::Atom(mut expected) = property.clone() else {
            return None;
        };
        let PropertyArg::Expr(ContractExpr::Place(place)) = expected.args.first_mut()? else {
            return None;
        };
        if place.base != PlaceBase::Return {
            return None;
        }
        place.base = PlaceBase::Local(receiver.as_usize());
        check_link_goals(&[Property::Atom(expected)], receiver, &endpoints)?;
    }
    (!invariants.is_empty()).then_some(block)
}
