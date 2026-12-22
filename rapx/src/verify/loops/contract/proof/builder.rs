//! Induction for a private accumulator fed by an owning iterator.
//! Initially every optional link is absent. Each step may retain an endpoint
//! or replace it with a fresh allocation, and may install fresh links in old
//! nodes. No pointer from the input payload may become an endpoint.

use super::{
    LoopVerifier, deref_field, entry_paths_to, is_some_payload, link_payload_field,
    reentered_from_outside,
};
use crate::{
    analysis::path::graph::PathGraph,
    compat::{FxHashMap, FxHashSet, MirTerminatorExt as _},
    contract::{
        ContractExpr, ContractProjection, PlaceBase, Property, PropertyArg, PropertyKind, RelOp,
        place::owned_list_field,
    },
    def_ids::{
        lang_api::{self, LangItem},
        other_api, type_ids,
    },
    proof::result::CheckResult,
    util::mir_utils,
    verify::{checkpoint::CheckpointLocation, report::PropertyCheckResult, target::FunctionTarget},
    vm::{LoopProofTarget, SliceCursor, outcome::ExecutionStatus},
};
use rustc_middle::{
    mir::{
        AggregateKind, BasicBlock, BinOp, Body, BorrowKind, Local, Operand, Place, ProjectionElem,
        Rvalue, StatementKind, TerminatorKind,
    },
    ty::{Ty, TyCtxt, TyKind},
};

pub(super) struct BuilderReturn<'tcx> {
    endpoints: FxHashMap<usize, Ty<'tcx>>,
    pub header: BasicBlock,
    iter: Local,
    receiver: Local,
    chain: Option<BuilderChain>,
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
        let TerminatorKind::Call { func, .. } = &body.basic_blocks[header].rapx_terminator().kind
        else {
            return None;
        };
        if !lang_api::matches(tcx, func.const_fn_def()?.0, LangItem::IteratorNext)
            || reentered_from_outside(self.graph, header)
        {
            return None;
        }
        let paths = self.iteration_paths(header, &[], None)?;
        let [path] = paths.as_slice() else {
            return None;
        };
        let (iter, receiver, call, writes) = builder_step(tcx, body, path)?;
        let ty = body.local_decls[receiver].ty;
        let TyKind::Adt(adt, args) = ty.kind() else {
            return None;
        };
        if !adt.is_struct() {
            return None;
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
        let (callee, _) = call.const_fn_def()?;
        if !callee.is_local() || !tcx.is_mir_available(callee) {
            return None;
        }
        let graph = PathGraph::new(tcx, callee);
        let chain = builder_chain(tcx, ty, links, receiver, &endpoints)?;
        let method = graph.cfg.body();
        if method.arg_count != 2 || method.local_decls[Local::from_usize(1)].ty.peel_refs() != ty {
            return None;
        }
        // Infer the direction from the stores, never from field names.
        // Each candidate must survive every normal return of the append method.
        let mut candidates = Vec::new();
        if chain.is_none() && endpoints.len() == 2 {
            for (&head, &node) in &endpoints {
                let Some((&tail, _)) = endpoints.iter().find(|&(&i, &t)| i != head && t == node)
                else {
                    continue;
                };
                let link = mir_utils::projected_field_ty(tcx, ty, &[head])?;
                for field in &node.ty_adt_def()?.non_enum_variant().fields {
                    if let Some(next) = owned_list_field(tcx, link, field.name.as_str()) {
                        candidates.push(BuilderChain {
                            head,
                            tail,
                            next,
                            prev: None,
                        });
                    }
                }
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
                candidates.retain(|&shape| {
                    append_effect(&graph, &path, &endpoints, Some(shape)).is_some()
                });
                let field = append_effect(&graph, &path, &endpoints, chain)?;
                if count.replace(field).is_some_and(|other| other != field) {
                    return None;
                }
            }
        }
        let count = count?;
        let chain = chain.or_else(|| match candidates.as_slice() {
            [shape] => Some(*shape),
            _ => None,
        });
        if links.is_empty() && chain.is_none() {
            return None;
        }
        check_link_goals(links, receiver, &endpoints)?;
        let (bounds, snapshots) = length_bounds(body, numbers, receiver, count, iter, &writes)?;
        let incoming = entry_paths_to(
            self.graph,
            header.as_usize(),
            self.path_limit,
            self.cache.budget,
        )?;
        let cursor = SliceCursor::new(tcx, target.def_id, iter, body.local_decls[iter].ty)?;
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
            chain,
            endpoints,
        })
    }
}

pub(super) fn check_link_goals<'tcx>(
    links: &[Property<'tcx>],
    receiver: Local,
    endpoints: &FxHashMap<usize, Ty<'tcx>>,
) -> Option<()> {
    for fact in links {
        if fact.kind() == Some(PropertyKind::OwnedList) {
            continue; // Checked with the chain's append effects.
        }
        let [PropertyArg::Expr(ContractExpr::Place(place)), rest @ ..] = fact.args() else {
            return None;
        };
        let index = link_payload_field(place)?;
        let node = endpoints.get(&index)?;
        if place.local_base()? != receiver.as_usize()
            || !match (fact.kind()?, rest) {
                (PropertyKind::Align | PropertyKind::Typed, [PropertyArg::Ty(t)]) => t == node,
                (
                    PropertyKind::Allocated,
                    [
                        PropertyArg::Ty(t),
                        PropertyArg::Expr(ContractExpr::Const(1)),
                    ],
                ) => t == node,
                (PropertyKind::Owning | PropertyKind::Alias, []) => true,
                _ => false,
            }
        {
            return None;
        }
    }
    Some(())
}

#[derive(Clone, Copy)]
pub(super) struct BuilderChain {
    pub(super) head: usize,
    pub(super) tail: usize,
    pub(super) next: usize,
    pub(super) prev: Option<usize>,
}

fn builder_chain<'tcx>(
    tcx: TyCtxt<'tcx>,
    receiver_ty: Ty<'tcx>,
    links: &[Property<'tcx>],
    receiver: Local,
    endpoints: &FxHashMap<usize, Ty<'tcx>>,
) -> Option<Option<BuilderChain>> {
    let mut goals = links
        .iter()
        .filter(|property| property.kind() == Some(PropertyKind::OwnedList));
    let Some(goal) = goals.next() else {
        return Some(None);
    };
    if goals.next().is_some() || endpoints.len() != 2 {
        return None;
    }
    let [
        PropertyArg::Expr(ContractExpr::Place(place)),
        PropertyArg::Ident(next),
    ] = goal.args()
    else {
        return None;
    };
    let [ContractProjection::Field { index: head }] = place.projections.as_slice() else {
        return None;
    };
    let head = *head;
    let node = endpoints.get(&head)?;
    let (&tail, _) = endpoints
        .iter()
        .find(|&(&index, ty)| index != head && ty == node)?;
    if place.local_base()? != receiver.as_usize() {
        return None;
    }
    let link = mir_utils::projected_field_ty(tcx, receiver_ty, &[head])?;
    Some(Some(BuilderChain {
        head,
        tail,
        next: owned_list_field(tcx, link, next)?,
        prev: None,
    }))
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
            // Entry checks count == 0. Every returning append increments
            // precisely this field once on the sole backedge.
            if let (ContractExpr::Place(field), RelOp::Eq, ContractExpr::LoopCount) =
                (&pred.lhs, pred.op, &pred.rhs)
            {
                if field.local_base()? != receiver.as_usize()
                    || field.plain_field_path()? != [count]
                {
                    return None;
                }
                continue;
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
            // The count starts at zero and each append consumes one item.
            // The equality above must refer to the same iterator on both sides.
            if let ContractExpr::ValueBeforeLoop(initial) = &pred.rhs {
                if !matches!((&pred.lhs, pred.op),
                    (ContractExpr::Binary { rhs, .. }, RelOp::Eq) if rhs == initial)
                {
                    return None;
                }
                continue;
            }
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

// Require an unambiguous Some edge, with only the yielded item passed to
// the receiver. All loop temporaries are single-assignment on this path.
fn builder_step<'a, 'tcx>(
    tcx: TyCtxt<'tcx>,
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
                if edge[0] == path[0]
                    && args.len() == 1
                    && lang_api::matches(tcx, func.const_fn_def()?.0, LangItem::IteratorNext)
                    && type_ids::is_std_vec_into_iter(body.local_decls[root].ty.ty_adt_def()?.did())
                {
                    iterator = Some(root);
                    next_result = Some(dest);
                } else if args.len() == 2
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
    TerminalNode,
    Endpoint(usize),
    Other,
}

#[derive(PartialEq, Eq)]
enum ChainWrite {
    Receiver(usize),
    Node(usize),
}

// The only allowed indirect store outside the receiver installs a freshly
// allocated link through an endpoint selected on its Some branch.
pub(super) fn append_effect<'tcx>(
    graph: &PathGraph<'tcx>,
    path: &[usize],
    endpoints: &FxHashMap<usize, Ty<'tcx>>,
    chain: Option<BuilderChain>,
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
    let mut tail_present = None;
    let mut chain_writes = Vec::new();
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
                    && link_target(tcx, dst_ty).is_some()
                    && let Some(index) = deref_field(dest)
                    && (dest.local == root || locals.get(&dest.local) == Some(&Node))
                {
                    if chain.is_some() {
                        chain_writes.push(if dest.local == root {
                            ChainWrite::Receiver(index)
                        } else {
                            ChainWrite::Node(index)
                        });
                    }
                    if dest.local == root {
                        present = None;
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
                    } else if let Some(i) = field(&p).filter(|i| endpoints.contains_key(i)) {
                        Endpoint(i)
                    } else if p.local == root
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
                        if chain.is_some_and(|shape| {
                            shape.prev.is_none_or(|prev| {
                                ops.get(rustc_abi::FieldIdx::from_usize(prev))
                                    .and_then(Operand::place)
                                    .and_then(|p| p.as_local())
                                    .is_some_and(|l| locals.get(&l) == Some(&Endpoint(shape.tail)))
                            }) && ops
                                .get(rustc_abi::FieldIdx::from_usize(shape.next))
                                .and_then(Operand::place)
                                .and_then(|place| place.as_local())
                                .is_some_and(|local| locals.get(&local) == Some(&EmptyLink))
                        }) {
                            TerminalNode
                        } else {
                            Other
                        }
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
                if let Some(shape) = chain {
                    let wanted = if tail_present? {
                        [
                            ChainWrite::Node(shape.next),
                            ChainWrite::Receiver(shape.tail),
                        ]
                    } else {
                        [
                            ChainWrite::Receiver(shape.head),
                            ChainWrite::Receiver(shape.tail),
                        ]
                    };
                    if chain_writes.as_slice() != wanted {
                        return None;
                    }
                }
                return count;
            }
            TerminatorKind::SwitchInt { discr, targets, .. }
                if locals.get(&discr.place()?.as_local()?) == Some(&Tag) =>
            {
                if let Some(shape) = chain {
                    if tested != Some(shape.tail)
                        || tail_present.is_some()
                        || targets.target_for_value(1) == targets.target_for_value(0)
                    {
                        return None;
                    }
                    tail_present = if next == Some(targets.target_for_value(1)) {
                        Some(true)
                    } else if next == Some(targets.target_for_value(0)) {
                        Some(false)
                    } else {
                        return None;
                    };
                }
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
            } if Some(*target) == next && args.len() == 1 => {
                let callee = func.const_fn_def()?.0;
                let src = args[0].node.place()?.as_local()?;
                let dst = destination.as_local()?;
                if dst == root || locals.contains_key(&dst) {
                    return None;
                }
                let ty = body.local_decls[dst].ty;
                let origin = match *locals.get(&src)? {
                    origin @ (Other | TerminalNode)
                        if !allocated
                            && other_api::is_box_method(tcx, callee, &["new"])
                            && (chain.is_none() || origin == TerminalNode)
                            && endpoints.values().any(|t| *t == body.local_decls[src].ty) =>
                    {
                        allocated = true;
                        Boxed
                    }
                    Boxed if other_api::is_box_method(tcx, callee, &["leak"]) => Leaked,
                    Leaked
                        if type_ids::is_std_nonnull(ty.ty_adt_def()?.did())
                            && tcx.crate_name(callee.krate).as_str() == "core"
                            && tcx.item_name(callee).as_str() == "from"
                            && mir_utils::pointee_ty(ty)
                                == mir_utils::pointee_ty(body.local_decls[src].ty) =>
                    {
                        Fresh
                    }
                    Borrow
                        if tcx.inherent_impl_of_assoc(callee).is_some_and(|id| {
                            tcx.type_of(id)
                                .instantiate_identity()
                                .skip_norm_wip()
                                .ty_adt_def()
                                .is_some_and(|adt| type_ids::is_std_nonnull(adt.did()))
                        }) && tcx.item_name(callee).as_str() == "as_mut" =>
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

/// Transport proved endpoint and list facts through the exhausted iterator's None edge.
/// An empty global Vec iterator drops no elements and frees only its buffer.
/// The builder proof establishes that every live endpoint is a separate Box.
pub(super) fn direct_return<'tcx>(
    graph: &PathGraph<'tcx>,
    target: &FunctionTarget<'tcx>,
    proof: BuilderReturn<'tcx>,
) -> Option<Vec<PropertyCheckResult<'tcx>>> {
    let BuilderReturn {
        endpoints,
        header,
        iter,
        receiver,
        chain,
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

    let return_result = |property, section| PropertyCheckResult {
        checkpoint: CheckpointLocation {
            caller: target.def_id,
            block,
        },
        checkpoint_index: block.as_usize(),
        callee_name: format!("{section}({block:?})"),
        path_desc: format!("loop {header:?} exhausted, accumulator moved to return"),
        property,
        result: CheckResult::ProvedByRule,
    };
    let checked: Option<Vec<_>> = target
        .invariants
        .iter()
        .map(|property| {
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
            if expected.kind == PropertyKind::OwnedList {
                return None;
            }
            check_link_goals(&[Property::Atom(expected)], receiver, &endpoints)?;
            Some(return_result(property.clone(), "invariants"))
        })
        .collect();
    let mut checked = checked?;
    if let Some(shape) = chain {
        let node = endpoints.get(&shape.head)?;
        let name = node.ty_adt_def()?.non_enum_variant().fields
            [rustc_abi::FieldIdx::from_usize(shape.next)]
        .name;
        let returned = crate::contract::AtomProperty {
            kind: PropertyKind::OwnedList,
            contract_kind: crate::contract::ContractKind::Postcond,
            origin: None,
            args: vec![
                PropertyArg::Expr(ContractExpr::Place(crate::contract::ContractPlace::local(
                    0,
                    vec![shape.head],
                ))),
                PropertyArg::Ident(name.to_string()),
            ],
        };
        checked.push(return_result(Property::Atom(returned), "postconditions"));
    }
    (!checked.is_empty()).then_some(checked)
}
