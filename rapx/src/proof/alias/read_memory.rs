//! Track ownership uses after reading from `ManuallyDrop`.

use crate::compat::{FxHashMap, FxHashSet, MirTerminatorExt as _};
use crate::def_ids::{
    diagnostic_api,
    lang_api::{self, LangItem},
    other_api, type_ids,
};
use crate::util::mir_utils;
use rustc_middle::{
    mir::{
        Body, BorrowKind, CastKind, Local, Location, Operand, Place, ProjectionElem, Rvalue,
        StatementKind, TerminatorKind,
        visit::{MutatingUseContext, NonMutatingUseContext, PlaceContext, Visitor},
    },
    ty::{Ty, TyCtxt, TyKind},
};

use crate::vm::query_context::QueryContext;

/// Detect two drops of the same nonempty Box allocation along one normal continuation.
/// Stop at operations that could replace an owner or require following another path.
pub(super) fn both_copies_are_dropped<'tcx>(
    tcx: TyCtxt<'tcx>,
    query: &QueryContext<'tcx>,
    source: Local,
) -> bool {
    let body = tcx.optimized_mir(query.caller);
    let Some(result) = query.destination.filter(|&result| result != source) else {
        return false;
    };
    let wrapper = body.local_decls[source].ty;
    let TyKind::Adt(wrapper_def, wrapper_args) = wrapper.kind() else {
        return false;
    };
    if !lang_api::matches(tcx, wrapper_def.did(), LangItem::ManuallyDrop) {
        return false;
    }
    let owner = wrapper_args.type_at(0);
    let result_ty = body.local_decls[result].ty;
    let TyKind::Adt(box_adt, box_args) = owner.kind() else {
        return false;
    };
    if (result_ty != owner && result_ty != wrapper) || !type_ids::is_std_box(box_adt.did()) {
        return false;
    }
    let pointee = box_args.type_at(0);
    let env = crate::compat::typing_env_post_analysis(tcx, query.caller);
    if box_args.type_at(1).ty_adt_def().map(|adt| adt.did()) != tcx.lang_items().global_alloc_ty()
        || pointee.needs_drop(tcx, env)
        || !mir_utils::type_layout(tcx, query.caller, pointee).is_some_and(|(_, size)| size > 0)
    {
        return false;
    }

    let call = &body.basic_blocks[query.block];
    let TerminatorKind::Call {
        target: Some(mut block),
        destination,
        ..
    } = call.rapx_terminator().kind
    else {
        return false;
    };
    if query.stmt_index != call.statements.len() || destination.as_local() != Some(result) {
        return false;
    }
    let mut seen = FxHashSet::default();
    let mut borrows = FxHashMap::default();
    let mut copies = [source, result];
    let mut dropped = FxHashSet::default();
    while block != query.block && seen.insert(block) {
        let data = &body.basic_blocks[block];
        for statement in &data.statements {
            match &statement.kind {
                StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                    if copies.contains(local) && !dropped.contains(local) {
                        return false;
                    }
                    borrows.remove(local);
                }
                StatementKind::Nop => {}
                StatementKind::Assign(assign) => {
                    let (place, value) = &**assign;
                    let Some(local) = place.as_local() else {
                        return false;
                    };
                    if copies.contains(&local) || borrows.contains_key(&local) {
                        return false;
                    }
                    match value {
                        Rvalue::Ref(_, BorrowKind::Mut { .. }, place) => {
                            let Some(borrowed) = place.as_local().filter(|l| copies.contains(l))
                            else {
                                return false;
                            };
                            borrows.insert(local, borrowed);
                        }
                        Rvalue::Use(Operand::Move(place), ..) => {
                            let Some(copy) = copies.iter_mut().find(|copy| {
                                place.as_local() == Some(**copy) && !dropped.contains(*copy)
                            }) else {
                                return false;
                            };
                            borrows.retain(|_, borrowed| borrowed != copy);
                            *copy = local;
                        }
                        Rvalue::Use(Operand::Constant(_), ..) => {}
                        _ => return false,
                    }
                }
                _ => return false,
            }
        }

        match &data.rapx_terminator().kind {
            TerminatorKind::Goto { target, .. } => block = *target,
            TerminatorKind::Drop { place, target, .. }
                if place.as_local().is_some_and(|local| {
                    copies.contains(&local) && body.local_decls[local].ty == owner
                }) =>
            {
                dropped.insert(place.local);
                block = *target;
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                target: Some(target),
                ..
            } => {
                let Some(dest) = destination
                    .as_local()
                    .filter(|l| !copies.contains(l) && !borrows.contains_key(l))
                else {
                    return false;
                };
                let [argument] = args.as_ref() else {
                    return false;
                };
                let Some((callee, argument)) = mir_utils::dep_callee_def_id(func).zip(
                    mir_utils::operand_mir_place(&argument.node).and_then(|place| place.as_local()),
                ) else {
                    return false;
                };
                if other_api::is_manually_drop_into_inner(tcx, callee)
                    && !dropped.contains(&argument)
                {
                    let Some(copy) = copies.iter_mut().find(|copy| **copy == argument) else {
                        return false;
                    };
                    borrows.retain(|_, borrowed| borrowed != copy);
                    *copy = dest;
                } else if other_api::is_manually_drop(tcx, callee) {
                    let Some(copy) = borrows.get(&argument).copied() else {
                        return false;
                    };
                    dropped.insert(copy);
                } else if diagnostic_api::is_drop(tcx, callee)
                    && copies.contains(&argument)
                    && body.local_decls[argument].ty == owner
                {
                    dropped.insert(argument);
                } else {
                    return false;
                }
                block = *target;
            }
            _ => return false,
        }
        if copies.iter().all(|copy| dropped.contains(copy)) {
            return true;
        }
    }
    false
}

/// Follow only exact projections of a local `ManuallyDrop`. Every use of the
/// local and of its derived pointers must be accounted for, including uses
/// before the read that could allow an alias to escape.
pub(super) fn source_is_abandoned<'tcx>(
    tcx: TyCtxt<'tcx>,
    query: &QueryContext<'tcx>,
    root: Local,
    source: Place<'tcx>,
) -> bool {
    let body = tcx.optimized_mir(query.caller);
    if root.as_usize() <= body.arg_count || !source.projection.is_empty() {
        return false;
    }
    let TyKind::Adt(wrapper, args) = body.local_decls[root].ty.kind() else {
        return false;
    };
    if !lang_api::matches(tcx, wrapper.did(), LangItem::ManuallyDrop) {
        return false;
    }

    // Follow both the normal and unwind successors of the read.
    let mut after_read = FxHashSet::default();
    let mut pending: Vec<_> = body.basic_blocks[query.block]
        .rapx_terminator()
        .successors()
        .collect();
    while let Some(block) = pending.pop() {
        if after_read.insert(block) {
            pending.extend(body.basic_blocks[block].rapx_terminator().successors());
        }
    }
    if after_read.contains(&query.block) {
        return false;
    }

    let read = Location {
        block: query.block,
        statement_index: body.basic_blocks[query.block].statements.len(),
    };
    if query.stmt_index != read.statement_index {
        return false;
    }

    let mut proof = SourceUses {
        root,
        pointers: FxHashMap::default(),
        allowed: FxHashMap::default(),
        source_fields: Vec::new(),
        initialization: None,
        clean: true,
        sibling_loads: Vec::new(),
    };
    let mut transfers = Vec::new();
    for (block, data) in body.basic_blocks.iter_enumerated() {
        for (statement_index, statement) in data.statements.iter().enumerate() {
            let StatementKind::Assign(assign) = &statement.kind else {
                continue;
            };
            let (dest, value) = &**assign;
            let Some(src) = mir_utils::rvalue_source_place(value) else {
                continue;
            };
            let kind = match value {
                Rvalue::Ref(_, kind, _) => Transfer::Reference(*kind),
                Rvalue::RawPtr(_, _) => Transfer::RawAddress,
                Rvalue::Use(..) | Rvalue::CopyForDeref(_) => Transfer::Pointer,
                Rvalue::Cast(CastKind::PtrToPtr, _, ty)
                    if mir_utils::pointee_ty(src.ty(body, tcx).ty)
                        == mir_utils::pointee_ty(*ty) =>
                {
                    Transfer::Pointer
                }
                _ => continue,
            };
            transfers.push((
                Location {
                    block,
                    statement_index,
                },
                *dest,
                *src,
                kind,
            ));
        }
        let TerminatorKind::Call {
            func,
            args,
            destination,
            ..
        } = &data.rapx_terminator().kind
        else {
            continue;
        };
        if let [arg] = &args[..]
            && let Some(source) = mir_utils::operand_mir_place(&arg.node)
            && is_manually_drop_deref(tcx, func)
        {
            transfers.push((
                Location {
                    block,
                    statement_index: data.statements.len(),
                },
                *destination,
                *source,
                Transfer::Deref,
            ));
        }
    }

    let mut derived = FxHashMap::default();
    loop {
        let previous = proof.pointers.len();
        for &(location, dest, src, kind) in &transfers {
            if dest.local.as_usize() <= body.arg_count
                || dest.local == root
                || !dest.projection.is_empty()
                || proof.pointers.contains_key(&dest.local)
            {
                continue;
            }
            let fields = match kind {
                Transfer::Reference(_) | Transfer::RawAddress => proof.place_fields(src),
                Transfer::Pointer if src.projection.is_empty() => {
                    proof.pointers.get(&src.local).cloned()
                }
                Transfer::Deref if src.projection.is_empty() => proof
                    .pointers
                    .get(&src.local)
                    .filter(|fields| fields.is_empty())
                    .map(|_| vec![0]),
                _ => None,
            };
            if let Some(fields) = fields {
                proof.pointers.insert(dest.local, fields);
                proof.allowed.insert(location, [dest, src]);
                derived.insert(dest.local, (location, src.local, kind));
            }
        }
        if proof.pointers.len() == previous {
            break;
        }
    }

    let Some(fields) = proof.pointers.get(&source.local).cloned() else {
        return false;
    };
    let inner_is_struct = args
        .types()
        .next()
        .and_then(Ty::ty_adt_def)
        .is_some_and(|adt| adt.is_struct());
    if !fields.is_empty() && !(inner_is_struct && matches!(fields.as_slice(), [0, _])) {
        return false;
    }

    proof.source_fields = fields;
    proof.allowed.insert(read, [source, source]);
    proof.visit_body(body);
    if !proof.clean
        || !proof
            .initialization
            .is_some_and(|location| !after_read.contains(&location.block))
    {
        return false;
    }

    // A shared view of a containing place may only serve to project a
    // sibling field while the read result is still untouched.
    let mut used_for_sibling = FxHashSet::default();
    for &(mut local, _) in &proof.sibling_loads {
        while used_for_sibling.insert(local)
            && let Some(&(_, parent, _)) = derived.get(&local)
        {
            local = parent;
        }
    }

    let mut ancestor_borrows = FxHashSet::default();
    for (&local, &(location, _, kind)) in &derived {
        if !after_read.contains(&location.block)
            || !matches!(kind, Transfer::Reference(_) | Transfer::Deref)
        {
            continue;
        }
        let fields = &proof.pointers[&local];
        if fields.starts_with(&proof.source_fields) {
            return false;
        }
        if proof.source_fields.starts_with(fields) {
            if !matches!(
                kind,
                Transfer::Reference(BorrowKind::Shared) | Transfer::Deref
            ) || !used_for_sibling.contains(&local)
            {
                return false;
            }
            ancestor_borrows.insert(location);
        }
    }
    if ancestor_borrows.is_empty() {
        return true;
    }
    ancestor_borrows.extend(
        proof
            .sibling_loads
            .into_iter()
            .map(|(_, location)| location)
            .filter(|location| after_read.contains(&location.block)),
    );
    query.destination.is_some_and(|result| {
        ancestor_borrows_precede_result_use(body, read, result, ancestor_borrows)
    })
}

fn ancestor_borrows_precede_result_use(
    body: &Body<'_>,
    read: Location,
    result: Local,
    mut borrows: FxHashSet<Location>,
) -> bool {
    let mut block = read.block;
    let mut result = ReadResult {
        local: result,
        used: false,
    };
    let mut seen = FxHashSet::default();
    while seen.insert(block) {
        let data = &body.basic_blocks[block];
        let successors: Vec<_> = data.rapx_terminator().successors().collect();
        // Only the straight-line staging of the read result and sibling
        // fields is modeled. A split or cleanup path needs a separate proof.
        let [next] = successors.as_slice() else {
            return false;
        };
        block = *next;
        let data = &body.basic_blocks[block];
        for statement_index in 0..=data.statements.len() {
            let location = Location {
                block,
                statement_index,
            };
            if let Some(statement) = data.statements.get(statement_index) {
                if let StatementKind::Assign(assign) = &statement.kind
                    && let (dest, Rvalue::Use(Operand::Move(src), ..)) = &**assign
                    && src.as_local() == Some(result.local)
                    && let Some(local) = dest.as_local()
                    && local.as_usize() > body.arg_count
                {
                    result.local = local;
                } else {
                    result.visit_statement(statement, location);
                }
            } else {
                result.visit_terminator(data.rapx_terminator(), location);
            }
            if result.used {
                return false;
            }
            borrows.remove(&location);
            if borrows.is_empty() {
                return true;
            }
        }
    }
    false
}

struct ReadResult {
    local: Local,
    used: bool,
}

impl<'tcx> Visitor<'tcx> for ReadResult {
    fn visit_place(&mut self, place: &Place<'tcx>, context: PlaceContext, _: Location) {
        self.used |= place.local == self.local && !matches!(context, PlaceContext::NonUse(_));
    }
}

#[derive(Clone, Copy)]
enum Transfer {
    Reference(BorrowKind),
    RawAddress,
    Pointer,
    Deref,
}

fn is_manually_drop_deref<'tcx>(
    tcx: TyCtxt<'tcx>,
    func: &rustc_middle::mir::Operand<'tcx>,
) -> bool {
    mir_utils::dep_callee_def_id(func)
        .and_then(|did| tcx.opt_associated_item(did))
        .and_then(|item| item.trait_container(tcx))
        .is_some_and(|id| lang_api::matches(tcx, id, LangItem::Deref))
        && mir_utils::fn_def_first_type_arg(func)
            .and_then(Ty::ty_adt_def)
            .is_some_and(|adt| lang_api::matches(tcx, adt.did(), LangItem::ManuallyDrop))
}

struct SourceUses<'tcx> {
    root: Local,
    pointers: FxHashMap<Local, Vec<usize>>,
    allowed: FxHashMap<Location, [Place<'tcx>; 2]>,
    source_fields: Vec<usize>,
    initialization: Option<Location>,
    clean: bool,
    sibling_loads: Vec<(Local, Location)>,
}

impl<'tcx> SourceUses<'tcx> {
    fn place_fields(&self, place: Place<'tcx>) -> Option<Vec<usize>> {
        let (mut fields, projection) = if place.local == self.root {
            (Vec::new(), &place.projection[..])
        } else {
            let [ProjectionElem::Deref, tail @ ..] = &place.projection[..] else {
                return None;
            };
            (self.pointers.get(&place.local)?.clone(), tail)
        };
        for projection in projection {
            let ProjectionElem::Field(field, _) = projection else {
                return None;
            };
            fields.push(field.as_usize());
        }
        Some(fields)
    }
}

impl<'tcx> Visitor<'tcx> for SourceUses<'tcx> {
    fn visit_place(&mut self, place: &Place<'tcx>, context: PlaceContext, location: Location) {
        if matches!(context, PlaceContext::NonUse(_)) {
            return;
        }
        if (place.local != self.root && !self.pointers.contains_key(&place.local))
            || self
                .allowed
                .get(&location)
                .is_some_and(|places| places.contains(place))
        {
            return;
        }
        if place.local == self.root
            && place.projection.is_empty()
            && matches!(
                context,
                PlaceContext::MutatingUse(MutatingUseContext::Store | MutatingUseContext::Call)
            )
            && self.initialization.is_none()
        {
            self.initialization = Some(location);
            return;
        }

        // A load of another top-level field of the wrapped struct cannot use
        // the original value. Passing a pointer to a field to a call can.
        if matches!(
            context,
            PlaceContext::NonMutatingUse(NonMutatingUseContext::Copy)
        ) && self.place_fields(*place).is_some_and(|fields| {
            matches!((self.source_fields.as_slice(), fields.as_slice()),
                    ([0, source], [0, field]) if field != source)
        }) {
            self.sibling_loads.push((place.local, location));
        } else {
            self.clean = false;
        }
    }
}
