//! A saved successor must survive the current release. A traversal invariant
//! can establish this directly. For private fields, a strict allocation order
//! inferred from all writes is another sufficient condition.

mod raw;

use super::*;
use crate::analysis::dataflow::mir_effects::{OwnedVecIteratorCall, owned_vec_iterator_call};
use crate::compat::FxHashMap;
use crate::{analysis::dataflow::mir_effects::global_box_deallocation, proof::segment::insert};
use rustc_hir::def::DefKind;
use rustc_middle::mir::{AggregateKind, START_BLOCK};
use rustc_middle::ty::GenericArgKind;

fn mentions(ty: Ty<'_>, id: DefId) -> bool {
    ty.walk().any(|arg| {
        matches!(arg.kind(), GenericArgKind::Type(t)
        if t.ty_adt_def().is_some_and(|adt| adt.did() == id))
    })
}

fn successor_survives_release<'tcx>(
    graph: &PathGraph<'tcx>,
    owner: Ty<'tcx>,
    object: Ty<'tcx>,
    field: usize,
    acyclic: bool,
    limit: usize,
    budget: TargetTimeBudget,
) -> Option<()> {
    let tcx = graph.tcx();
    let TyKind::Adt(container, args) = owner.kind() else {
        return None;
    };
    let TyKind::Adt(adt, _) = object.kind() else {
        return None;
    };
    let raw = mir_utils::projected_field_ty(tcx, object, &[field])?.is_raw_ptr();
    let link = |ty: Ty<'tcx>| {
        if raw {
            matches!(&ty.kind(), TyKind::RawPtr(t, Mutability::Mut) if *t == object)
        } else {
            mir_utils::option_nonnull_target(tcx, ty) == Some(object)
        }
    };
    if !container.is_struct()
        || !adt.is_struct()
        || budget.expired()
        // Drop glue can mutate the saved suffix through a field's destructor
        // even when the node itself has no Drop impl.
        || !drop_preserves_other_storage(tcx, typing_env_post_analysis(tcx, graph.def_id()), object)
        || !other_api::uses_default_global_allocator(tcx)
    {
        return None;
    }
    // A proved traversal excludes revisiting a released allocation even
    // when the list was built in an order unrelated to allocation time.
    if raw && acyclic {
        return Some(());
    }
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
    let endpoints: FxHashMap<_, _> = container
        .non_enum_variant()
        .fields
        .iter()
        .enumerate()
        .filter_map(|(i, f)| link(mir_utils::field_ty(tcx, f, args)).then_some((i, object)))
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
        // Read-only queries cannot install links or export node addresses.
        if raw
            && matches!(tcx.def_kind(did), DefKind::Fn | DefKind::AssocFn)
            && (crate::vm::traversal::pointer_query(tcx, did)
                || crate::vm::traversal::infer_visited(tcx, tcx.parent(did))
                    .is_some_and(|query| query.helper == Some(did)))
        {
            continue;
        }
        let is_destructor = raw && container.destructor(tcx).is_some_and(|d| d.did == did);
        // No unchecked external constructors, helper calls or escaping pointers.
        if !matches!(tcx.def_kind(did), DefKind::AssocFn)
            || !is_destructor
                && tcx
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
                if func.const_fn_def().is_some_and(|(id, _)| other_api::box_method(tcx, id) == Some(other_api::BoxMethod::New)))
        });
        if !allocates {
            if !only_clears(tcx, body, owner, object, raw) {
                return None;
            }
            continue;
        }
        insert::only_inserts(
            tcx,
            body,
            owner,
            &endpoints,
            insert::LinkRule::Terminal(field),
            raw,
            limit,
            budget,
        )?;
        created = true;
    }
    (created && !budget.expired()).then_some(())
}

// Reject untracked writes, including through a borrowed field or opaque call.
fn only_clears<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    owner: Ty<'tcx>,
    object: Ty<'tcx>,
    raw: bool,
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
                        if mir_utils::option_nonnull_target(tcx, p.ty(&body.local_decls,tcx).ty).is_some()
                        || (raw && p.ty(&body.local_decls,tcx).ty.is_raw_ptr()))
                    {
                        return false;
                    }
                    if dst.is_indirect() {
                        continue;
                    }
                    if mir_utils::option_nonnull_target(tcx, ty).is_some() {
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

                let Some((callee, _)) = func.const_fn_def() else {
                    return false;
                };
                if raw && diagnostic_api::is_ptr_null_mut(tcx, callee) {
                    empty.insert(destination.local);
                    continue;
                }
                other.insert(destination.local);
                if raw
                    && (diagnostic_api::is_ptr_is_null(tcx, callee)
                        || diagnostic_api::is_ptr_read(tcx, callee))
                {
                    continue;
                }
                if owned_vec_iterator_call(tcx, body, func, args)
                    == Some(OwnedVecIteratorCall::Next)
                {
                    continue;
                }
                if tcx.inherent_impl_of_assoc(callee).is_some_and(|id| {
                    tcx.type_of(id).instantiate_identity().skip_norm_wip() == owner
                }) || other_api::box_method(tcx, callee) == Some(other_api::BoxMethod::FromRaw)
                    || diagnostic_api::is_drop(tcx, callee)
                    || call_preserves_storage_on_return(tcx, did, func)
                    || crate::analysis::dataflow::mir_effects::call_reborrows_without_writing(
                        tcx, did, func, args, false,
                    )
                    || global_box_deallocation(tcx, body, func, args)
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
        let node = if raw {
            matches!(&base.kind(), TyKind::RawPtr(t, Mutability::Mut) if *t == object)
        } else {
            base == object
        };
        if !node || !empty.contains(&src) || other.contains(&src) {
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
        if body.arg_count != 1 {
            return None;
        }
        let owner = body.local_decls[Local::from_usize(1)].ty;
        let entry = &body.basic_blocks[START_BLOCK];
        if !matches!(owner.kind(), TyKind::Ref(_, _, Mutability::Mut))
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
                StatementKind::Assign(a) if initial.is_none() => {
                    let Rvalue::Use(op @ Operand::Copy(src), ..) = &a.1 else {
                        return None;
                    };
                    if src.local.as_usize() != 1 || deref_field(src).is_none() {
                        return None;
                    }
                    initial = Some((a.0.as_local()?, op));
                }
                _ => return None,
            }
        }
        let (cursor, initial) = initial?;
        if cursor.as_usize() <= body.arg_count {
            return None;
        }
        let ty = body.local_decls[cursor].ty;
        let raw = ty.is_raw_ptr();
        let object = if raw {
            mir_utils::pointee_ty(ty)?
        } else {
            mir_utils::option_nonnull_target(tcx, ty)?
        };
        let paths = self.iteration_paths(header, &[], None)?;
        let [path] = paths.as_slice() else {
            return None;
        };
        // Blocks outside this iteration cannot introduce additional stores.
        if raw {
            // A clear method can reset the receiver on the null exit.
            if !only_clears(tcx, body, owner.peel_refs(), object, true) {
                return None;
            }
        } else if body.basic_blocks.iter_enumerated().any(|(bb, data)| {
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
        let (mut values, mut read) = if raw {
            raw::check_guard(tcx, body, path, cursor)?;
            (FxHashMap::from_iter([(cursor, Source::Raw)]), None)
        } else {
            let slot = cursor_view_slot(graph, path, cursor, &FxHashSet::default())?;
            let read = BasicBlock::from_usize(path[1]);
            let (_, _, view) = box_operation(
                tcx,
                graph.def_id(),
                body,
                &body.basic_blocks[read].rapx_terminator().kind,
            )?;
            (
                FxHashMap::from_iter([(slot, Source::Current), (view, Source::View)]),
                Some(read),
            )
        };
        let view = if raw { Source::Raw } else { Source::View };
        let mut from_raw = None;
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
                        let src = op.place()?;
                        let origin = if let Some(local) = src.as_local() {
                            *values.get(&local)?
                        } else if matches!(op, Operand::Copy(_))
                            && !released
                            && values.get(&src.local) == Some(&view)
                            && field.is_none()
                        {
                            let index = deref_field(&src)?;
                            if raw {
                                read = Some(bb);
                            }
                            field = Some(index);
                            Source::Field(index)
                        } else {
                            return None;
                        };
                        // After release only the saved successor may be copied.
                        if released && !(raw && matches!(origin, Source::Field(_))) {
                            return None;
                        }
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
                        (BoxOperation::FromRaw, Source::Raw)
                            if read.is_some() && from_raw.is_none() =>
                        {
                            from_raw = Some(bb);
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
        let (read, from_raw, field) = (read?, from_raw?, field?);
        if !released || values.get(&cursor) != Some(&Source::Field(field)) {
            return None;
        }
        // Establish the head facts from the input field at entry and from
        // the successor's field invariants on the backedge.
        let mut inferred = Vec::new();
        let mut acyclic = false;
        if raw {
            let source = copied_place_source(
                body,
                initial,
                &ContractPlace::local(cursor.as_usize(), vec![]),
            )?;
            let access = self.cursor_invariant(&source, cursor, object, field)?;
            // We checked that the only backedge saves exactly this field,
            // frees the old cursor and never writes to any remaining node.
            // Thus the new traversal is a suffix of the distinct entry chain.
            let (segment_proves_acyclic, traversals) =
                self.cursor_traversals(&source, cursor, field);
            acyclic = segment_proves_acyclic || !traversals.is_empty();
            let matches = |goal: &Property<'tcx>, fact: &Property<'tcx>| {
                goal.kind() == fact.kind() && goal.args() == fact.args()
            };
            for goal in invariants {
                if !raw::implies(&access, goal) && !traversals.iter().any(|p| matches(goal, p)) {
                    return None;
                }
            }
            if !invariants.iter().any(|goal| raw::implies(&access, goal)) {
                inferred.push(access);
            }
            inferred.extend(
                traversals
                    .into_iter()
                    .filter(|p| !invariants.iter().any(|goal| matches(goal, p))),
            );
        } else {
            self.check_optional_links(cursor, initial, object, field, from_raw, invariants)?;
        }
        successor_survives_release(
            graph,
            owner.peel_refs(),
            object,
            field,
            acyclic,
            self.path_limit,
            self.cache.budget,
        )?;
        for (goals, phases) in [
            (invariants, ["first entry", "backedge"]),
            (
                inferred.as_slice(),
                ["inferred first entry", "inferred backedge"],
            ),
        ] {
            for invariant in goals {
                for phase in phases {
                    self.record(
                        target,
                        "",
                        phase.into(),
                        invariant,
                        CheckResult::ProvedByRule,
                    );
                }
            }
        }
        Some((
            vec![read, from_raw],
            BasicBlock::from_usize(path[path.len() - 2]),
        ))
    }

    fn check_optional_links(
        &self,
        cursor: Local,
        initial: &Operand<'tcx>,
        object: Ty<'tcx>,
        field: usize,
        from_raw: BasicBlock,
        invariants: &[Property<'tcx>],
    ) -> Option<()> {
        let graph = self.graph;
        let tcx = graph.tcx();
        let body = graph.cfg.body();
        // Entry and the checked cursor update identify the two fields directly.
        // Repeated facts must not affect coverage of the required properties.
        let source = initial.place()?;
        let root = deref_field(&source)?;
        let owner = body.local_decls[source.local].ty.peel_refs();
        let entry = instantiated_invariants(tcx, graph.def_id(), owner);
        let node = instantiated_invariants(tcx, graph.def_id(), object);
        // Transfer the preconditions of the actual Box::from_raw call.
        // Hazards such as Alias must still be checked at the use site.
        let TerminatorKind::Call { func, .. } = &body.basic_blocks[from_raw].rapx_terminator().kind
        else {
            return None;
        };
        let (callee, args) = func.const_fn_def()?;
        let mut required = FxHashSet::default();
        for mut fact in crate::contract::registry::query_json_contracts(tcx, callee) {
            if fact.contract_kind() != ContractKind::Precond {
                continue;
            }
            crate::contract::place::instantiate_call_property(tcx, graph.def_id(), args, &mut fact);
            if !is_link_fact(&fact, object) {
                return None;
            }
            required.insert(fact.kind()?);
        }
        // Missing contract metadata cannot justify releasing a node.
        if !required.contains(&PropertyKind::Owning) {
            return None;
        }
        for goal in invariants {
            let place = goal.target_place()?;
            if !is_link_fact(goal, object)
                || place.base.to_local() != cursor
                || !some_payload(tcx, &place.projections)
            {
                return None;
            }
            required.insert(goal.kind()?);
        }
        for kind in required {
            let covers = |fact: &Property<'tcx>, index| {
                fact.contract_kind() == ContractKind::Precond
                    && fact.kind() == Some(kind)
                    && is_link_fact(fact, object)
                    && fact.target_place().and_then(|p| link_payload_field(tcx, p)) == Some(index)
            };
            if !entry.iter().any(|p| covers(p, root))
                || !self.function_requires.iter().any(|p| {
                    covers(p, root)
                        && p.target_place()
                            .is_some_and(|place| place.base.to_local() == source.local)
                })
                || !node.iter().any(|p| covers(p, field))
            {
                return None;
            }
        }
        Some(())
    }
}
