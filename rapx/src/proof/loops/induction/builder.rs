//! Induction for a private accumulator fed by an owning iterator.
//! A constructor and step can establish the full type invariant.
//! For endpoint induction, initially every optional link is absent. Each step may retain an endpoint
//! or replace it with a fresh allocation, and may install fresh links in old
//! nodes. No pointer from the input payload may become an endpoint.

use super::{LoopVerifier, entry_paths_to, pointer::link_payload_field, reentered_from_outside};
use crate::{
    analysis::{
        dataflow::mir_effects::{OwnedIteratorCall, owned_iterator_call},
        path::graph::PathGraph,
    },
    compat::{FxHashMap, FxHashSet, MirTerminatorExt as _},
    contract::{ContractExpr, PlaceBase, Property, PropertyArg, PropertyKind, RelOp},
    def_ids::other_api,
    proof::result::CheckResult,
    proof::segment::insert::append_effect,
    util::mir_utils,
    vm::{LoopProofTarget, SliceCursor, outcome::ExecutionStatus},
};
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{
        BasicBlock, Body, BorrowKind, Local, Operand, ProjectionElem, Rvalue, StatementKind,
        TerminatorKind,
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
        if !matches!(
            owned_iterator_call(tcx, body, func, args)?,
            OwnedIteratorCall::Next(_)
        ) || reentered_from_outside(self.graph, header)
        {
            return None;
        }
        let paths = self.iteration_paths(header, &[], None)?;
        // Every backedge must advance the same iterator and apply the same
        // method instance to the same accumulator. A snapshot must hold on
        // all paths, while a write on any path invalidates a stable bound.
        let mut steps = paths
            .iter()
            .map(|path| builder_step(tcx, header, body, path));
        let (iter, receiver, call, mut writes) = steps.next()??;
        for step in steps {
            let (source, dest, method, effects) = step?;
            if source != iter
                || dest != receiver
                || method.const_fn_def()? != call.const_fn_def()?
            {
                return None;
            }
            writes.locals.extend(effects.locals);
            writes
                .snapshots
                .retain(|local, field| effects.snapshots.get(local) == Some(field));
        }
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
            if let Some(node) = mir_utils::option_nonnull_target(tcx, field_ty) {
                // A link inside the node guarantees a nonzero allocation even
                // with an unknown generic payload. A Box of a ZST need not be fresh.
                let TyKind::Adt(def, params) = node.kind() else {
                    return None;
                };
                if !def.is_struct()
                    || !def.non_enum_variant().fields.iter().any(|f| {
                        mir_utils::option_nonnull_target(tcx, mir_utils::field_ty(tcx, f, params))
                            .is_some()
                    })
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
        check_link_goals(tcx, links, receiver, &endpoints)?;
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
    tcx: TyCtxt<'tcx>,
    links: &[Property<'tcx>],
    receiver: Local,
    endpoints: &FxHashMap<usize, Ty<'tcx>>,
) -> Option<()> {
    for fact in links {
        let [PropertyArg::Expr(ContractExpr::Place(place)), rest @ ..] = fact.args() else {
            return None;
        };
        let index = link_payload_field(tcx, place)?;
        let node = endpoints.get(&index)?;
        if place.local_base()? != receiver.as_usize()
            || !(super::pointer::is_link_fact(fact, *node)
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

// Only reuse a generic proof with the same parameter binding.
fn identity_call<'tcx>(tcx: TyCtxt<'tcx>, func: &Operand<'tcx>) -> Option<DefId> {
    let (id, args) = func.const_fn_def()?;
    (id.is_local()
        && tcx.is_mir_available(id)
        && args == rustc_middle::ty::GenericArgs::identity_for_item(tcx, id))
    .then_some(id)
}

/// The only live objects at the header are the result of a nullary
/// constructor and the input's owning iterator. Track their origins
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
                        Rvalue::Use(Operand::Move(p) | Operand::Copy(p), ..)
                            if p.as_local() == Some(source) =>
                        {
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
                    && owned_iterator_call(tcx, body, func, args)
                        == Some(OwnedIteratorCall::IntoIter)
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
    tcx: TyCtxt<'tcx>,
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
    let mut items = FxHashSet::default();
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
                Rvalue::Use(op, ..)
                    if op
                        .place()
                        .and_then(|p| p.as_local())
                        .is_some_and(|src| items.contains(&src)) =>
                {
                    items.insert(dst);
                }
                Rvalue::Use(op, ..) if some => {
                    let p = op.place()?;
                    if Some(p.local) != next_result
                        || !mir_utils::is_some_payload(tcx, &p.projection)
                    {
                        return None;
                    }
                    items.insert(dst);
                }
                _ => return None,
            }
        }
        match &data.rapx_terminator().kind {
            TerminatorKind::Goto { .. } => {}
            TerminatorKind::SwitchInt { discr, targets, .. }
                if Some(discr.place()?.as_local()?) == tag
                    && mir_utils::option_edges(tcx, targets)?.0 == next =>
            {
                some = true
            }
            // A branch on the yielded scalar does not change either object.
            TerminatorKind::SwitchInt { discr, .. }
                if some && items.contains(&discr.place()?.as_local()?) => {}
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
                    && items.contains(&args[1].node.place()?.as_local()?)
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

/// Transport the accumulator facts through the exhausted iterator's None edge.
/// The checked owning iterator has no remaining elements to drop.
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
    let (_, mut block) = mir_utils::option_edges(graph.tcx(), targets)?;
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
        check_link_goals(
            graph.tcx(),
            &[Property::Atom(expected)],
            receiver,
            &endpoints,
        )?;
    }
    (!invariants.is_empty()).then_some(block)
}
