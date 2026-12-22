//! Strict allocation order for private pointer fields. A field that starts empty
//! and is only ever cleared or filled with a fresh allocation points forward in
//! allocation time. Releasing its source cannot invalidate any later target.

use super::super::{builder, entry_paths_to, field_bound, link_payload_field};
use super::*;
use crate::compat::FxHashMap;
use rustc_hir::def::DefKind;
use rustc_middle::mir::{AggregateKind, START_BLOCK};
use rustc_middle::ty::GenericArgKind;

fn mentions(ty: Ty<'_>, id: DefId) -> bool {
    ty.walk().any(|arg| {
        matches!(arg.kind(), GenericArgKind::Type(t)
        if t.ty_adt_def().is_some_and(|adt| adt.did() == id))
    })
}

fn strictly_newer<'tcx>(
    graph: &PathGraph<'tcx>,
    owner: Ty<'tcx>,
    object: Ty<'tcx>,
    field: usize,
    limit: usize,
    budget: TargetTimeBudget,
) -> Option<()> {
    let tcx = graph.tcx();
    let TyKind::Adt(container, args) = owner.kind() else {
        return None;
    };
    let TyKind::Adt(adt, object_args) = object.kind() else {
        return None;
    };
    for def in [owner.ty_adt_def()?, object.ty_adt_def()?] {
        if !def.is_struct()
            || !def.did().is_local()
            || tcx.visibility(def.did()).is_public()
            || def
                .non_enum_variant()
                .fields
                .iter()
                .any(|f| f.vis.is_public())
        {
            return None;
        }
    }
    if adt.has_dtor(tcx)
        || adt.non_enum_variant().fields.iter().any(|f| {
            let ty = mir_utils::field_ty(tcx, f, object_args);
            !matches!(ty.kind(), TyKind::Param(_)) && builder::link_target(tcx, ty) != Some(object)
        })
        || !other_api::uses_default_global_allocator(tcx)
    {
        return None;
    }
    let endpoints: FxHashMap<_, _> = container
        .non_enum_variant()
        .fields
        .iter()
        .enumerate()
        .filter_map(|(i, f)| {
            (builder::link_target(tcx, mir_utils::field_ty(tcx, f, args)) == Some(object))
                .then_some((i, object))
        })
        .collect();
    let mut created = false;
    for local in tcx.mir_keys(()) {
        let did = local.to_def_id();
        if budget.expired() {
            return None;
        }
        if did == graph.def_id() {
            continue;
        }
        if !matches!(
            tcx.def_kind(did),
            DefKind::Fn | DefKind::AssocFn | DefKind::Closure
        ) {
            if matches!(
                tcx.def_kind(did),
                DefKind::Const | DefKind::AssocConst | DefKind::Static { .. }
            ) {
                let t = tcx.type_of(did).instantiate_identity().skip_norm_wip();
                if mentions(t, adt.did()) || mentions(t, container.did()) {
                    return None;
                }
            }
            continue;
        }
        let body = tcx.optimized_mir(did);
        let relevant = |t| mentions(t, adt.did()) || mentions(t, container.did());
        if !body.local_decls.iter().any(|decl| relevant(decl.ty)) {
            continue;
        }
        // No unchecked external constructors, helper calls or escaping pointers.
        if !matches!(tcx.def_kind(did), DefKind::AssocFn)
            || tcx
                .type_of(tcx.inherent_impl_of_assoc(did)?)
                .instantiate_identity()
                .skip_norm_wip()
                != owner
            || mentions(body.return_ty(), adt.did())
            || body
                .args_iter()
                .any(|l| mentions(body.local_decls[l].ty, adt.did()))
        {
            return None;
        }
        let allocates = body.basic_blocks.iter().any(|bb| {
            matches!(&bb.rapx_terminator().kind, TerminatorKind::Call { func, .. }
                if func.const_fn_def().is_some_and(|(id, _)| other_api::is_box_method(tcx, id, &["new"])))
        });
        if !allocates {
            if !only_clears(tcx, body, owner, object) {
                return None;
            }
            continue;
        }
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
        let writer = PathGraph::new(tcx, did);
        let mut covered = FxHashSet::default();
        let mut remaining = limit;
        for (bb, data) in body.basic_blocks.iter_enumerated() {
            if matches!(data.rapx_terminator().kind, TerminatorKind::Return) {
                let paths = entry_paths_to(&writer, bb.as_usize(), remaining, budget)?;
                remaining -= paths.len();
                for path in paths {
                    builder::append_effect(&writer, &path, &endpoints, Some(field))?;
                    covered.extend(path);
                    created = true;
                }
            }
        }
        if body.basic_blocks.iter_enumerated().any(|(bb, data)| {
            !covered.contains(&bb.as_usize())
                && !(data.statements.is_empty()
                    && matches!(
                        data.rapx_terminator().kind,
                        TerminatorKind::UnwindResume | TerminatorKind::Unreachable
                    ))
        }) {
            return None;
        }
    }
    (created && !budget.expired()).then_some(())
}

// Reject untracked writes, including through a borrowed field or opaque call.
fn only_clears<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    owner: Ty<'tcx>,
    object: Ty<'tcx>,
) -> bool {
    let did = body.source.def_id();
    let mut empty = FxHashSet::default();
    let mut other = FxHashSet::default();
    for data in body.basic_blocks.iter() {
        for stmt in &data.statements {
            match &stmt.kind {
                StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::Nop => (),
                StatementKind::Assign(a) => {
                    let (dst, rv) = &**a;
                    let ty = dst.ty(&body.local_decls, tcx).ty;
                    if ty == object
                        || matches!(rv, Rvalue::Ref(_, _, p) | Rvalue::RawPtr(_, p)
                        if builder::link_target(tcx, p.ty(&body.local_decls,tcx).ty).is_some())
                    {
                        return false;
                    }
                    if dst.is_indirect() {
                        continue;
                    }
                    if builder::link_target(tcx, ty).is_some() {
                        match rv {
                            Rvalue::Aggregate(kind, ops)
                                if dst.as_local().is_some()
                                    && ops.is_empty()
                                    && matches!(&**kind, AggregateKind::Adt(_, v, ..) if v.as_usize() == 0) =>
                            {
                                empty.insert(dst.local);
                                continue;
                            }
                            Rvalue::Use(..) => (),
                            _ => return false,
                        }
                    }
                    other.insert(dst.local);
                }
                _ => return false,
            }
        }
        match &data.rapx_terminator().kind {
            TerminatorKind::Call {
                func,
                destination,
                args,
                ..
            } => {
                if destination.as_local().is_none() {
                    return false;
                }
                other.insert(destination.local);
                let Some((callee, _)) = func.const_fn_def() else {
                    return false;
                };
                if lang_api::matches(tcx, callee, LangItem::IteratorNext)
                    && args.first().is_some_and(|arg| {
                        arg.node
                            .ty(&body.local_decls, tcx)
                            .peel_refs()
                            .ty_adt_def()
                            .is_some_and(|adt| type_ids::is_std_vec_into_iter(adt.did()))
                    })
                {
                    continue;
                }
                if tcx.inherent_impl_of_assoc(callee).is_some_and(|id| {
                    tcx.type_of(id).instantiate_identity().skip_norm_wip() == owner
                }) || other_api::is_box_method(tcx, callee, &["from_raw"])
                    || diagnostic_api::is_drop(tcx, callee)
                    || call_preserves_storage_on_return(tcx, did, func)
                    || crate::analysis::dataflow::mir_effects::call_reborrows_without_writing(
                        tcx, did, func, args, false,
                    )
                    || field_bound::global_box_deallocation(tcx, body, func, args)
                {
                    continue;
                }
                return false;
            }
            TerminatorKind::InlineAsm { .. } => return false,
            _ => (),
        }
    }
    for stmt in body.basic_blocks.iter().flat_map(|bb| &bb.statements) {
        let StatementKind::Assign(a) = &stmt.kind else {
            continue;
        };
        let (dest, value) = &**a;
        if !dest.is_indirect() {
            continue;
        }
        if deref_field(dest).is_none() {
            return false;
        }
        let base = body.local_decls[dest.local].ty.peel_refs();
        if base == owner {
            continue;
        }
        let Rvalue::Use(op, ..) = value else {
            return false;
        };
        let Some(src) = op.place().and_then(|p| p.as_local()) else {
            return false;
        };
        if base != object || !empty.contains(&src) || other.contains(&src) {
            return false;
        }
    }
    true
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Source {
    Current,
    View,
    Field(usize),
    Raw,
    Boxed,
}

impl<'tcx> LoopVerifier<'_, 'tcx> {
    /// Prove loop-head facts separately from the MIR effects of one iteration.
    pub(in super::super) fn prove_cursor_induction(
        &mut self,
        target: &LoopProofTarget,
        invariants: &[Property<'tcx>],
    ) -> Option<(Vec<BasicBlock>, BasicBlock)> {
        let header = target.header;
        let graph = self.graph;
        let tcx = graph.tcx();
        let body = graph.cfg.body();
        let goals = self.link_candidates(header)?;
        if goals.len() != 4
            || !invariants.iter().all(|invariant| {
                goals
                    .iter()
                    .any(|goal| invariant.kind() == goal.kind() && invariant.args() == goal.args())
            })
        {
            return None;
        }
        let cursor = goals.first()?.target_place()?.base.to_local();
        let object = builder::link_target(tcx, body.local_decls[cursor].ty)?;
        let owner = body.local_decls[Local::from_usize(1)].ty;
        let entry = &body.basic_blocks[START_BLOCK];
        if body.arg_count != 1
            || !matches!(owner.kind(), TyKind::Ref(_, _, Mutability::Mut))
            || !matches!(entry.rapx_terminator().kind, TerminatorKind::Goto { target, .. } if target == header)
            || reentered_from_outside(graph, header)
        {
            return None;
        }
        let mut initial = None;
        for stmt in &entry.statements {
            match &stmt.kind {
                StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::Nop => (),
                StatementKind::Assign(a) if a.0.as_local() == Some(cursor) && initial.is_none() => {
                    let Rvalue::Use(op @ Operand::Copy(src), ..) = &a.1 else {
                        return None;
                    };
                    if src.local.as_usize() != 1 || deref_field(src).is_none() {
                        return None;
                    }
                    initial = Some(op);
                }
                _ => return None,
            }
        }
        let paths = self.iteration_paths(header, &[], None)?;
        let [path] = paths.as_slice() else {
            return None;
        };
        // Blocks outside this iteration cannot introduce additional stores.
        if body.basic_blocks.iter_enumerated().any(|(bb, data)| {
            bb != START_BLOCK
                && !path.contains(&bb.as_usize())
                && (!matches!(
                    data.rapx_terminator().kind,
                    TerminatorKind::Return | TerminatorKind::UnwindResume
                ) || data.statements.iter().any(|s| !match &s.kind {
                    StatementKind::StorageLive(_)
                    | StatementKind::StorageDead(_)
                    | StatementKind::Nop => true,
                    StatementKind::Assign(a) => {
                        a.0.as_local().is_some()
                            && matches!(a.1, Rvalue::Use(Operand::Constant(_), ..))
                    }
                    _ => false,
                }))
        }) {
            return None;
        }
        // Follow the Some branch and track the current node, box, and successor.
        let slot = cursor_view_slot(graph, path, cursor, &FxHashSet::default())?;
        let read = BasicBlock::from_usize(path[1]);
        let (_, _, view) = box_operation(
            tcx,
            graph.def_id(),
            body,
            &body.basic_blocks[read].rapx_terminator().kind,
        )?;
        let mut values = FxHashMap::from_iter([(slot, Source::Current), (view, Source::View)]);
        let mut checks = vec![read];
        let mut released = false;
        let mut field = None;
        for edge in path[2..].windows(2) {
            let bb = BasicBlock::from_usize(edge[0]);
            let data = &body.basic_blocks[bb];
            if data.is_cleanup {
                return None;
            }
            for stmt in &data.statements {
                match &stmt.kind {
                    StatementKind::StorageLive(l) | StatementKind::StorageDead(l)
                        if *l != cursor =>
                    {
                        values.remove(l);
                    }
                    StatementKind::Nop => (),
                    StatementKind::Assign(a) => {
                        let dst = a.0.as_local()?;
                        if dst.as_usize() <= body.arg_count {
                            return None;
                        }
                        let Rvalue::Use(op, ..) = &a.1 else {
                            return None;
                        };
                        if matches!(op, Operand::Constant(_)) && body.local_decls[dst].ty.is_unit()
                        {
                            continue;
                        }
                        if released {
                            return None;
                        }
                        let src = op.place()?;
                        let origin = if let Some(local) = src.as_local() {
                            *values.get(&local)?
                        } else if matches!(op, Operand::Copy(_))
                            && values.get(&src.local) == Some(&Source::View)
                            && field.is_none()
                        {
                            let index = deref_field(&src)?;
                            field = Some(index);
                            Source::Field(index)
                        } else {
                            return None;
                        };
                        values.insert(dst, origin);
                    }
                    _ => return None,
                }
            }
            let term = &data.rapx_terminator().kind;
            match term {
                TerminatorKind::Goto { .. } => (),
                TerminatorKind::Drop { place, target, .. }
                    if !released
                        && target.as_usize() == edge[1]
                        && values.get(&place.as_local()?) == Some(&Source::Boxed) =>
                {
                    released = true;
                }
                TerminatorKind::Call {
                    target: Some(next), ..
                } if !released && next.as_usize() == edge[1] => {
                    let (op, src, dst) = box_operation(tcx, graph.def_id(), body, term)?;
                    let origin = *values.get(&src.place()?.as_local()?)?;
                    match (op, origin) {
                        (BoxOperation::PointerView, Source::Current) => {
                            values.insert(dst, Source::Raw);
                        }
                        (BoxOperation::FromRaw, Source::Raw) if checks.len() == 1 => {
                            checks.push(bb);
                            values.insert(dst, Source::Boxed);
                        }
                        (BoxOperation::Drop, Source::Boxed) => {
                            released = true;
                        }
                        _ => return None,
                    }
                }
                _ => return None,
            }
        }
        let field = field?;
        if !released || values.get(&cursor) != Some(&Source::Field(field)) {
            return None;
        }
        // Establish the head facts from the input field at entry and from
        // the successor's field invariants on the backedge.
        let initial = initial?;
        let facts = instantiated_invariants(tcx, graph.def_id(), object);
        for kind in [
            PropertyKind::Align,
            PropertyKind::Typed,
            PropertyKind::Allocated,
            PropertyKind::Owning,
        ] {
            let goal = goals.iter().find(|p| p.kind() == Some(kind))?;
            let place = goal.target_place()?;
            let source = copied_place_source(body, initial, place)?;
            let args = goal.args().get(1..)?;
            let valid_extent = match (kind, args) {
                (PropertyKind::Align | PropertyKind::Typed, [PropertyArg::Ty(ty)]) => *ty == object,
                (
                    PropertyKind::Allocated,
                    [
                        PropertyArg::Ty(ty),
                        PropertyArg::Expr(ContractExpr::Const(1)),
                    ],
                ) => *ty == object,
                (PropertyKind::Owning, []) => true,
                _ => false,
            };
            let same = |p: &Property<'tcx>| {
                p.contract_kind() == ContractKind::Precond
                    && p.kind() == Some(kind)
                    && p.args().get(1..) == Some(args)
            };
            if !valid_extent
                || !self.function_requires.iter().any(|p| {
                    same(p)
                        && p.target_place().is_some_and(|place| {
                            place.base.to_local() == source.base.to_local()
                                && place.projections == source.projections
                        })
                })
                || !facts.iter().any(|p| {
                    same(p) && p.target_place().and_then(link_payload_field) == Some(field)
                })
            {
                return None;
            }
        }
        strictly_newer(
            graph,
            owner.peel_refs(),
            object,
            field,
            self.path_limit,
            self.cache.budget,
        )?;
        for invariant in invariants {
            for (phase, path) in [
                ("first entry", "copied input field"),
                (
                    "backedge",
                    "successor allocation is newer than the released allocation",
                ),
            ] {
                self.record(
                    target,
                    phase,
                    path.into(),
                    invariant,
                    CheckResult::ProvedByRule,
                );
            }
        }
        Some((checks, BasicBlock::from_usize(path[path.len() - 2])))
    }
}
