//! Track both owners after a read or a whole-value copy.

use crate::compat::{FxHashMap, FxHashSet, MirTerminatorExt as _};
use crate::def_ids::{
    diagnostic_api,
    lang_api::{self, LangItem},
    other_api, type_ids,
};
use crate::util::mir_utils;
use rustc_middle::{
    mir::{
        BasicBlock, BorrowKind, CastKind, Local, Location, Operand, Place, ProjectionElem, Rvalue,
        StatementKind, TerminatorKind,
        visit::{MutatingUseContext, NonMutatingUseContext, PlaceContext, Visitor},
    },
    ty::{Ty, TyCtxt, TyKind},
};

use crate::analysis::dataflow::{escape, liveness, pointer_copy};
use crate::vm::{VmExecutor, query_context::QueryContext, state::VmValue};
use safety_tags::spec::AccessEvent;
use z3::ast::Bool;

pub(super) type Paths = Vec<(Bool, Vec<AccessEvent<Bool>>)>;

/// A copy must cover the whole local, including its exact element type.
fn copy_slot<'tcx>(vm: &VmExecutor<'tcx>, value: &VmValue<'tcx>) -> Option<Local> {
    let (id, offset) = vm.storage_location(
        value.provenance_alloc_id()?,
        &value.provenance.as_ref()?.offset,
    );
    let (local, _) = vm.local_allocations().find(|&(_, root)| root == id)?;
    let ty = mir_utils::pointee_ty(value.ty)?;
    (offset.as_u64() == Some(0) && ty == vm.frame_body().local_decls[local].ty).then_some(local)
}

pub(super) fn explore<'tcx>(
    vm: &VmExecutor<'tcx>,
    query: &QueryContext<'tcx>,
    arg: &Operand<'tcx>,
    value: &VmValue<'tcx>,
    copy: bool,
    suffixes: &[Vec<BasicBlock>],
    paths: &mut Paths,
) {
    if copy {
        if let Some(dst) = query.args.get(1)
            && let Some(source) = copy_slot(vm, value)
            && let Some(result) = copy_slot(vm, &vm.value_of_operand(dst))
        {
            explore_drops(vm, query, source, result, suffixes, paths);
        }
        return;
    }
    let tcx = vm.tcx;
    if query
        .callee
        .is_some_and(|id| diagnostic_api::is_ptr_read(tcx, id))
        && let Some(id) = value.provenance_alloc_id()
        && let root = vm.root_alloc(id)
        && let Some(adt) = vm
            .alloc(root)
            .element_ty
            .as_ty()
            .and_then(|ty| ty.ty_adt_def())
        && (lang_api::matches(tcx, adt.did(), LangItem::ManuallyDrop)
            || type_ids::is_std_box(adt.did()))
    {
        if let Some((local, _)) = vm.local_allocations().find(|&(_, id)| id == root) {
            if let Some(p) = &value.provenance
                && vm.storage_location(id, &p.offset).1.as_u64() == Some(0)
                && let Some(result) = query.destination
            {
                explore_drops(vm, query, local, result, suffixes, paths);
            }
            if let Some(&source) = mir_utils::operand_mir_place(arg)
                && source_is_abandoned(tcx, query, local, source, suffixes)
            {
                for (_, events) in paths {
                    events.push(AccessEvent::SourceAbandoned);
                }
            }
        }
        return;
    }
    paths[0].1.push(
        if escape::destination_flows_to_return(tcx, query.caller, query.destination) {
            AccessEvent::ResultReturned
        } else {
            AccessEvent::ResultLocal
        },
    );
}

/// Keep the two handles and their drops together on each normal continuation.
fn explore_drops<'tcx>(
    vm: &VmExecutor<'tcx>,
    query: &QueryContext<'tcx>,
    source: Local,
    result: Local,
    suffixes: &[Vec<BasicBlock>],
    paths: &mut Paths,
) {
    let tcx = vm.tcx;
    let body = tcx.optimized_mir(query.caller);
    let wrapper = body.local_decls[source].ty;
    let Some(owner) = pointer_copy::box_owner(tcx, wrapper) else {
        return;
    };
    if result == source || pointer_copy::box_owner(tcx, body.local_decls[result].ty) != Some(owner)
    {
        return;
    }
    let TyKind::Adt(_, box_args) = owner.kind() else {
        return;
    };
    let pointee = box_args.type_at(0);
    let env = crate::compat::typing_env_post_analysis(tcx, query.caller);
    if !type_ids::is_global_allocator(tcx, box_args.type_at(1))
        || pointee.needs_drop(tcx, env)
        || !mir_utils::type_layout(tcx, query.caller, pointee).is_some_and(|(_, size)| size > 0)
    {
        return;
    }

    let call = &body.basic_blocks[query.block];
    if query.stmt_index != call.statements.len()
        || !matches!(&call.rapx_terminator().kind,
        TerminatorKind::Call{destination,..} if destination.as_local()==query.destination)
    {
        return;
    }
    let bindings = std::cell::LazyCell::new(|| mir_utils::LocalBindings::collect(body));
    if suffixes.is_empty() {
        return;
    }
    // Only a completed continuation proves that the result stayed local.
    // Keep observed drops even if a later operation is unsupported.
    let stays_local = |suffix: &[BasicBlock],
                       guard: &mut Bool,
                       events: &mut Vec<AccessEvent<Bool>>|
     -> Option<()> {
        let mut copies = [source, result];
        let mut dropped = FxHashSet::default();
        let mut expected = *suffix.first()?;
        for (index, &block) in suffix.iter().enumerate() {
            if block != expected || block == query.block || crate::limit::verify_budget_expired() {
                return None;
            }
            let data = &body.basic_blocks[block];
            let transfer = |copies: &mut [Local; 2], src: Local, dst: Local| {
                if dst.as_usize() == 0 || dropped.contains(&src) {
                    return None;
                }
                *copies.iter_mut().find(|l| **l == src)? = dst;
                Some(())
            };
            for statement in &data.statements {
                match &statement.kind {
                    StatementKind::StorageLive(l) if copies.contains(l) => return None,
                    StatementKind::StorageDead(l)
                        if copies.contains(l)
                            && body.local_decls[*l].ty == owner
                            && !dropped.contains(l) =>
                    {
                        return None;
                    }
                    StatementKind::StorageLive(_)
                    | StatementKind::StorageDead(_)
                    | StatementKind::Nop => {}
                    StatementKind::Assign(assign) => {
                        let (place, value) = &**assign;
                        let local = place.as_local().filter(|l| !copies.contains(l))?;
                        match value {
                            Rvalue::Ref(_, BorrowKind::Mut { .. }, _) if local.as_usize() != 0 => {}
                            Rvalue::Use(Operand::Copy(_), ..)
                                if body.local_decls[local].ty.is_bool() => {}
                            Rvalue::Use(Operand::Move(p), ..) => {
                                transfer(&mut copies, p.as_local()?, local)?
                            }
                            Rvalue::Use(Operand::Constant(_), ..) => {}
                            _ => return None,
                        }
                    }
                    _ => return None,
                }
            }
            let released = match &data.rapx_terminator().kind {
                TerminatorKind::SwitchInt { discr, targets } => {
                    let input =
                        liveness::stable_input(body, &bindings, discr.place()?.as_local()?)?;
                    if !body.local_decls[input].ty.is_bool() {
                        return None;
                    }
                    expected = *suffix.get(index + 1)?;
                    let yes = targets.target_for_value(1) == expected;
                    let no = targets.target_for_value(0) == expected;
                    if !yes && !no {
                        return None;
                    }
                    if yes != no {
                        *guard = Bool::and(&[
                            guard.clone(),
                            vm.local_value(input)?.z3_term.eq(i64::from(yes)),
                        ]);
                    }
                    continue;
                }
                TerminatorKind::Return => {
                    return copies
                        .iter()
                        .all(|l| dropped.contains(l) || body.local_decls[*l].ty != owner)
                        .then_some(());
                }
                TerminatorKind::Goto { target, .. } => {
                    expected = *target;
                    continue;
                }
                TerminatorKind::Drop { place, target, .. }
                    if body.local_decls[place.local].ty == owner =>
                {
                    expected = *target;
                    place.as_local()?
                }
                TerminatorKind::Call {
                    func,
                    args,
                    destination,
                    target: Some(target),
                    ..
                } => {
                    let [arg] = args.as_ref() else { return None };
                    let dest = destination.as_local().filter(|l| !copies.contains(l))?;
                    let callee = mir_utils::dep_callee_def_id(func)?;
                    let arg = arg.node.place()?.as_local()?;
                    expected = *target;
                    if other_api::is_manually_drop_into_inner(tcx, callee) {
                        transfer(&mut copies, arg, dest)?;
                        continue;
                    } else if other_api::is_manually_drop(tcx, callee) {
                        liveness::borrowed_slot(body, arg, suffix[..=index].iter().copied())?
                    } else if diagnostic_api::is_drop(tcx, callee)
                        && body.local_decls[arg].ty == owner
                    {
                        arg
                    } else {
                        return None;
                    }
                }
                _ => return None,
            };
            if !copies.contains(&released) {
                return None;
            }
            events.push(if released == copies[0] {
                AccessEvent::SourceDropped
            } else {
                AccessEvent::ResultDropped
            });
            dropped.insert(released);
        }
        None
    };
    paths.resize_with(suffixes.len().max(1), || {
        (Bool::from_bool(true), Vec::new())
    });
    for (suffix, (guard, events)) in suffixes.iter().zip(paths) {
        if stays_local(suffix, guard, events).is_some() {
            events.push(AccessEvent::ResultLocal);
        }
    }
}

/// Follow only exact projections of a local `ManuallyDrop`. Every use of the
/// local and of its derived pointers must be accounted for, including uses
/// before the read that could allow an alias to escape.
fn source_is_abandoned<'tcx>(
    tcx: TyCtxt<'tcx>,
    query: &QueryContext<'tcx>,
    root: Local,
    source: Place<'tcx>,
    suffixes: &[Vec<BasicBlock>],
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
    let after_read = mir_utils::reachable_from(
        body,
        body.basic_blocks[query.block]
            .rapx_terminator()
            .successors()
            .collect(),
    );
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
    let Some(local) = query.destination else {
        return false;
    };
    let mut covered = FxHashSet::default();
    for suffix in suffixes {
        let mut result = ReadResult { local, used: false };
        for &block in suffix {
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
                if ancestor_borrows.contains(&location) {
                    if result.used {
                        return false;
                    }
                    covered.insert(location);
                }
            }
        }
    }
    // A borrow on an unrepresented path (including unwind) needs more evidence.
    covered == ancestor_borrows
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
