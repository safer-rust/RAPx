//! Initialized prefixes of private local arrays written by a range loop.

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::{Mutability, Ty, TyCtxt};
use rustc_span::sym;
use z3::ast::Ast as _;

use crate::{
    analysis::dataflow::mir_effects::call_reborrows_without_writing,
    analysis::path::graph::ExactRange,
    contract::{ContractPlace, loop_annotations::local_init_array},
    def_ids::{intrinsic_api, type_ids},
    limit::{SCC_MAX_DEPTH, SCC_MAX_PATH_LEN},
};

use super::{
    super::super::LocalArrayExit,
    super::{TargetTimeBudget, cursors::checked_exit_havoc, enumerate},
    *,
};

pub(super) struct ArrayInitProof<'tcx> {
    pub(super) checkpoint: BasicBlock,
    pub(super) property: Property<'tcx>,
    pub(super) summary: Option<LocalArrayExit>,
    pub(super) exact_range: Option<ExactRange>,
    pub(super) write: BasicBlock,
    pub(super) paths: Vec<Vec<usize>>,
    pub(super) private_locations: FxHashSet<Location>,
}

/// A candidate for induction, never an entry assumption. Only the existing
/// write and escape checks in `prove` can certify the initialized prefix.
pub(super) fn returned_prefix<'tcx>(
    graph: &PathGraph<'tcx>,
    iterator: Local,
) -> Option<Property<'tcx>> {
    let body = graph.cfg.body();
    let TyKind::Array(element, len) = body.return_ty().kind_ref() else {
        return None;
    };
    if !element.is_ref() || !matches!(len.kind(), ConstKind::Param(_)) {
        return None;
    }
    let array = body
        .basic_blocks
        .indices()
        .filter_map(|block| {
            let (id, _, dest, _) = call(body, block)?;
            (graph.tcx().is_diagnostic_item(sym::maybe_uninit_uninit, id)
                && local_init_array(body.local_decls[dest].ty) == Some((*element, *len)))
            .then_some(dest)
        })
        .exactly_one()
        .ok()?;
    let place = |local: Local, fields| {
        PropertyArg::Expr(ContractExpr::Place(ContractPlace::local(
            local.as_usize(),
            fields,
        )))
    };
    Some(Property::new_atom(
        PropertyKind::Init,
        vec![
            place(array, vec![]),
            PropertyArg::Ty(*element),
            place(iterator, vec![0]),
        ],
    ))
}

pub(super) fn prove<'tcx>(
    graph: &PathGraph<'tcx>,
    header: BasicBlock,
    iterator: Local,
    state: &VmExecutor<'tcx>,
    start: &Int,
    end: &Int,
    init: &Property<'tcx>,
    limit: usize,
    budget: TargetTimeBudget,
    export_exit: bool,
) -> Option<ArrayInitProof<'tcx>> {
    let [
        PropertyArg::Expr(ContractExpr::Place(array)),
        PropertyArg::Ty(element),
        PropertyArg::Expr(ContractExpr::Place(prefix)),
    ] = init.args()
    else {
        return None;
    };
    if init.kind() != Some(PropertyKind::Init)
        || !array.projections.is_empty()
        || prefix.base.to_local() != iterator
        || prefix.plain_field_path().as_deref() != Some(&[0])
    {
        return None;
    }

    let body = graph.cfg.body();
    let tcx = graph.tcx();
    let target = array;
    let array = array.base.to_local();
    let (stored_element, capacity) = local_init_array(body.local_decls[array].ty)?;
    let capacity_term = state.const_len_term(&capacity);
    if start.simplify().as_u64() != Some(0) || !state.path_implies(&end.eq(&capacity_term)) {
        return None;
    }
    let count = if let Some(length) = capacity.try_to_target_usize(tcx) {
        ContractExpr::Const(length.into())
    } else if let ConstKind::Param(param) = capacity.kind() {
        ContractExpr::ConstParam {
            index: param.index,
            name: param.name.to_string(),
        }
    } else {
        return None;
    };
    let exit = Property::new_atom(
        PropertyKind::Init,
        vec![
            PropertyArg::Expr(ContractExpr::Place(target.clone())),
            PropertyArg::Ty(*element),
            PropertyArg::Expr(count),
        ],
    );

    let (_, _, item, dispatch) = call(body, header)?;
    let TyKind::Adt(option, _) = body.local_decls[item].ty.kind() else {
        return None;
    };
    if !tcx.is_diagnostic_item(sym::Option, option.did()) {
        return None;
    }
    let dispatch_data = &body.basic_blocks[dispatch];
    let TerminatorKind::SwitchInt { discr, targets } = &dispatch_data.rapx_terminator().kind else {
        return None;
    };
    let discr = discr.place()?.as_local()?;
    let (discr_loc, Rvalue::Discriminant(source)) = assignment(body, discr)? else {
        return None;
    };
    if discr_loc.block != dispatch || source.as_local() != Some(item) {
        return None;
    }
    let none = targets.target_for_value(0);
    let some = targets.target_for_value(1);
    let region = LoopRegion::new(graph, header)?;
    if none == some
        || region.blocks.contains(&none.as_usize())
        || !region.blocks.contains(&some.as_usize())
        || !region.blocks.iter().all(|&block| {
            graph.cfg_block(block).next.iter().all(|next| {
                let successor = &body.basic_blocks[BasicBlock::from_usize(*next)];
                region.blocks.contains(next)
                    || successor.is_cleanup
                    || (block == dispatch.as_usize()
                        && (*next == none.as_usize()
                            || matches!(
                                successor.rapx_terminator().kind,
                                TerminatorKind::Unreachable
                            )))
            })
        })
    {
        return None;
    }

    let mut uses = PrivateIterator::default();
    uses.locals.insert(array);
    uses.read_only.extend([item, discr]);
    uses.locations.extend([terminator(body, header), discr_loc]);
    let (construct, _) = defining_call(body, array)?;
    if !tcx.is_diagnostic_item(sym::maybe_uninit_uninit, call(body, construct)?.0) {
        return None;
    }
    uses.locations.insert(terminator(body, construct));

    let (write, access) = region
        .blocks
        .iter()
        .filter_map(|&block| {
            let block = BasicBlock::from_usize(block);
            let (id, args, _, _) = call(body, block)?;
            let [access, value] = args else { return None };
            let access = access.node.place()?.as_local()?;
            let access_ty = body.local_decls[access].ty;
            (raw_method(tcx, id, "write")
                && is_pointer_to(tcx, access_ty, stored_element)
                && tcx.erase_and_anonymize_regions(value.node.ty(body, tcx))
                    == tcx.erase_and_anonymize_regions(stored_element))
            .then_some((block, access))
        })
        .filter_map(|(write, access)| {
            let mut uses = PrivateIterator {
                locals: uses.locals.clone(),
                locations: uses.locations.clone(),
                read_only: uses.read_only.clone(),
                ..PrivateIterator::default()
            };
            uses.locations.insert(terminator(body, write));
            trace_write(
                tcx,
                body,
                &mut uses,
                write,
                access,
                array,
                item,
                stored_element,
                construct,
            )?;
            Some((write, uses))
        })
        .exactly_one()
        .ok()?;
    uses = access;
    let paths = enumerate(
        graph,
        some.as_usize(),
        limit,
        budget,
        |path| path.last() == Some(&header.as_usize()),
        &region.blocks,
    )?;
    if paths.is_empty() || paths.iter().any(|path| !path.contains(&write.as_usize())) {
        return None;
    }

    // Only the linked, dominated by-value argument may use the array afterwards.
    let (checkpoint, moved, arg) = body
        .basic_blocks
        .indices()
        .filter_map(|block| {
            let (id, args, _, _) = call(body, block)?;
            let [arg] = args else { return None };
            let arg = arg.node.place()?.as_local()?;
            let (loc, Rvalue::Use(Operand::Move(source) | Operand::Copy(source), ..)) =
                assignment(body, arg)?
            else {
                return None;
            };
            (maybe_uninit_method(tcx, id, "assume_init")
                && source.as_local() == Some(array)
                && dominates(body, terminator(body, dispatch), loc)
                && body.basic_blocks.dominators().dominates(none, loc.block)
                && dominates(body, loc, terminator(body, block)))
            .then_some((block, loc, arg))
        })
        .exactly_one()
        .ok()?;
    uses.locals.insert(arg);
    uses.locations.extend([moved, terminator(body, checkpoint)]);
    uses.visit_body(body);
    if uses.escapes {
        return None;
    }
    // Concrete replay retains the array's exact element values and provenance.
    let summary = (export_exit && matches!(capacity.kind(), ConstKind::Param(_)))
        .then(|| {
            let mut writes = FxHashSet::default();
            writes.insert(iterator);
            for &block in &region.blocks {
                let block = BasicBlock::from_usize(block);
                let data = &body.basic_blocks[block];
                for statement in &data.statements {
                    match &statement.kind {
                        StatementKind::Assign(assign) => {
                            writes.insert(assign.0.as_local()?);
                        }
                        StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                            writes.insert(*local);
                        }
                        StatementKind::Nop => {}
                        #[cfg(rapx_mir_storage_alloc)]
                        StatementKind::StorageAlloc(local) => {
                            writes.insert(*local);
                        }
                        _ => return None,
                    }
                }
                match &data.rapx_terminator().kind {
                    TerminatorKind::Goto { .. }
                    | TerminatorKind::SwitchInt { .. }
                    | TerminatorKind::Assert { .. } => {}
                    TerminatorKind::Call {
                        func,
                        args,
                        destination,
                        target: Some(_),
                        ..
                    } => {
                        // The audited iterator and pointer trace touch only their
                        // private storage. Every other call needs a MIR effect proof.
                        if !uses.locations.contains(&terminator(body, block))
                            && !call_reborrows_without_writing(
                                tcx,
                                graph.def_id(),
                                func,
                                args,
                                false,
                            )
                        {
                            return None;
                        }
                        writes.insert(destination.as_local()?);
                    }
                    _ => return None,
                }
            }
            if writes.contains(&array) {
                return None;
            }
            let havoc = checked_exit_havoc(body, &region.blocks, writes, &|ty| {
                crate::util::mir_utils::trivial_drop(tcx, graph.def_id(), ty)
            })?;
            Some(LocalArrayExit {
                block: none,
                array,
                iterator,
                havoc,
            })
        })
        .flatten();
    let iteration_blocks = paths.iter().map(Vec::len).max()?.checked_add(1)?;
    let exact_range = capacity
        .try_to_target_usize(tcx)
        .and_then(|length| usize::try_from(length).ok())
        .filter(|&iterations| {
            let budget = SCC_MAX_DEPTH.min(SCC_MAX_PATH_LEN - 1);
            iterations <= (budget - 1) / iteration_blocks
        })
        .map(|iterations| ExactRange {
            dispatch: dispatch.as_usize(),
            some: some.as_usize(),
            none: none.as_usize(),
            iterations,
        });
    Some(ArrayInitProof {
        checkpoint,
        property: exit,
        summary,
        exact_range,
        write,
        paths,
        private_locations: uses.locations,
    })
}

fn trace_write<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    uses: &mut PrivateIterator,
    write: BasicBlock,
    access: Local,
    array: Local,
    item: Local,
    element: Ty<'tcx>,
    construct: BasicBlock,
) -> Option<()> {
    use rustc_middle::mir::{BinOp, CastKind};
    let write_at = terminator(body, write);
    let (base, index, offset_at) =
        if let Some((loc, Rvalue::BinaryOp(BinOp::Offset, operands))) = assignment(body, access) {
            if !dominates(body, loc, write_at)
                || operands.0.ty(body, tcx) != body.local_decls[access].ty
            {
                return None;
            }
            (&operands.0, &operands.1, loc)
        } else {
            let (add, args) = defining_call(body, access)?;
            let [base, index] = args else { return None };
            if !address_operation(tcx, call(body, add)?.0, AddressOperation::Offset, 4)
                || !returns_before(body, add, write_at)
            {
                return None;
            }
            (&base.node, &index.node, terminator(body, add))
        };
    uses.locals.insert(access);
    uses.locations.insert(offset_at);

    let mut index = index.place()?.as_local()?;
    let mut use_at = offset_at;
    loop {
        let (loc, value) = assignment(body, index)?;
        let source = match value {
            Rvalue::Use(operand, ..) => operand.place()?,
            Rvalue::Cast(CastKind::IntToInt, operand, ty)
                if operand.ty(body, tcx).is_usize() && *ty == tcx.types.isize =>
            {
                operand.place()?
            }
            _ => return None,
        };
        if !dominates(body, loc, use_at) || !uses.read_only.insert(index) {
            return None;
        }
        uses.locations.insert(loc);
        match &source.projection[..] {
            [] => {
                index = source.local;
                use_at = loc;
            }
            [
                ProjectionElem::Downcast(_, variant),
                ProjectionElem::Field(field, _),
            ] if source.local == item && variant.as_usize() == 1 && field.as_usize() == 0 => break,
            _ => return None,
        }
    }

    let (base, use_at) = trace_copies(body, uses, base.place()?.as_local()?, offset_at)?;
    if !is_pointer_to(tcx, body.local_decls[base].ty, element) {
        return None;
    }
    let cast = match assignment(body, base) {
        Some((loc, Rvalue::Cast(CastKind::PtrToPtr, source, _)))
            if source.ty(body, tcx).is_raw_ptr() && dominates(body, loc, use_at) =>
        {
            Some((source, loc))
        }
        _ => defining_call(body, base).and_then(|(block, args)| {
            let [source] = args else { return None };
            (address_operation(tcx, call(body, block)?.0, AddressOperation::Cast, 4)
                && returns_before(body, block, use_at))
            .then_some((&source.node, terminator(body, block)))
        }),
    };
    let (pointer, use_at) = if let Some((source, loc)) = cast {
        uses.locals.insert(base);
        uses.locations.insert(loc);
        trace_copies(body, uses, source.place()?.as_local()?, loc)?
    } else {
        (base, use_at)
    };

    if let Some((loc, Rvalue::RawPtr(rustc_middle::mir::RawPtrKind::Mut, source))) =
        assignment(body, pointer)
        && source.as_local() == Some(array)
        && returns_before(body, construct, loc)
        && dominates(body, loc, use_at)
    {
        uses.locals.insert(pointer);
        uses.locations.insert(loc);
        return Some(());
    }

    let (as_mut_ptr, args) = defining_call(body, pointer)?;
    let [borrow] = args else { return None };
    if !address_operation(tcx, call(body, as_mut_ptr)?.0, AddressOperation::Storage, 4)
        || !returns_before(body, as_mut_ptr, use_at)
    {
        return None;
    }
    uses.locals.insert(pointer);
    uses.locations.insert(terminator(body, as_mut_ptr));
    let mut borrow = borrow.node.place()?.as_local()?;
    let mut use_at = terminator(body, as_mut_ptr);
    loop {
        let (loc, Rvalue::Ref(_, BorrowKind::Mut { .. }, source)) = assignment(body, borrow)?
        else {
            return None;
        };
        if !dominates(body, loc, use_at) || !uses.locals.insert(borrow) {
            return None;
        }
        uses.locations.insert(loc);
        if source.as_local() == Some(array) {
            return returns_before(body, construct, loc).then_some(());
        }
        if !matches!(&source.projection[..], [ProjectionElem::Deref]) {
            return None;
        }
        borrow = source.local;
        use_at = loc;
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum AddressOperation {
    Offset,
    Cast,
    Storage,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum AddressValue {
    Base,
    Count,
    Offset,
}

/// Prove that a straight-line helper implements an address operation. Calls
/// must themselves implement a known address operation, with matching stride.
fn address_operation(tcx: TyCtxt<'_>, callee: DefId, op: AddressOperation, depth: usize) -> bool {
    if op == AddressOperation::Offset
        && intrinsic_api::intrinsic_name(tcx, Some(callee))
            .is_some_and(|name| name.as_str() == "offset")
    {
        return true;
    }
    if depth == 0
        || !tcx.is_mir_available(callee)
        || tcx
            .opt_associated_item(callee)
            .is_some_and(|item| item.trait_container(tcx).is_some())
    {
        return false;
    }
    let body = tcx.optimized_mir(callee);
    let Some(base) = body.args_iter().next() else {
        return false;
    };
    let base_ty = body.local_decls[base].ty;
    let count = Local::from_usize(2);
    let signature_matches = match op {
        AddressOperation::Offset => {
            body.arg_count == 2
                && base_ty.is_raw_ptr()
                && base_ty == body.return_ty()
                && body.local_decls[count].ty.is_usize()
        }
        AddressOperation::Cast => body.arg_count == 1 && base_ty.is_raw_ptr(),
        AddressOperation::Storage => {
            body.arg_count == 1 && matches!(base_ty.kind_ref(), TyKind::Ref(_, _, Mutability::Mut))
        }
    };
    if !signature_matches || !body.return_ty().is_raw_ptr() {
        return false;
    }
    use crate::compat::FxHashMap;
    use rustc_middle::mir::{BinOp, CastKind, RETURN_PLACE, START_BLOCK};
    let mut values = FxHashMap::default();
    values.insert(base, AddressValue::Base);
    if op == AddressOperation::Offset {
        values.insert(count, AddressValue::Count);
    }
    let operand = |values: &FxHashMap<Local, AddressValue>, op: &Operand<'_>| {
        values.get(&op.place()?.as_local()?).copied()
    };
    let mut block = START_BLOCK;
    let mut seen = FxHashSet::default();
    while seen.insert(block) {
        let data = &body.basic_blocks[block];
        for statement in &data.statements {
            match &statement.kind {
                StatementKind::Assign(assign) => {
                    let Some(dest) = assign.0.as_local() else {
                        return false;
                    };
                    let value = match &assign.1 {
                        Rvalue::Use(source, ..) => operand(&values, source),
                        Rvalue::Cast(CastKind::PtrToPtr, source, ty)
                            if source.ty(body, tcx).is_raw_ptr() && ty.is_raw_ptr() =>
                        {
                            operand(&values, source)
                        }
                        Rvalue::Cast(CastKind::IntToInt, source, ty)
                            if source.ty(body, tcx).is_usize()
                                && *ty == tcx.types.isize
                                && operand(&values, source) == Some(AddressValue::Count) =>
                        {
                            Some(AddressValue::Count)
                        }
                        Rvalue::RawPtr(rustc_middle::mir::RawPtrKind::Mut, place)
                            if op == AddressOperation::Storage
                                && matches!(&place.projection[..], [ProjectionElem::Deref])
                                && values.get(&place.local) == Some(&AddressValue::Base)
                                && body.local_decls[place.local].ty.is_ref() =>
                        {
                            Some(AddressValue::Base)
                        }
                        Rvalue::BinaryOp(BinOp::Offset, operands)
                            if op == AddressOperation::Offset
                                && operands.0.ty(body, tcx) == base_ty
                                && operand(&values, &operands.0) == Some(AddressValue::Base)
                                && operand(&values, &operands.1) == Some(AddressValue::Count) =>
                        {
                            Some(AddressValue::Offset)
                        }
                        _ => None,
                    };
                    let Some(value) = value else { return false };
                    values.insert(dest, value);
                }
                StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                    values.remove(local);
                }
                StatementKind::Nop => {}
                #[cfg(rapx_mir_storage_alloc)]
                StatementKind::StorageAlloc(local) => {
                    values.remove(local);
                }
                _ => return false,
            }
        }
        match &data.rapx_terminator().kind {
            TerminatorKind::Return => {
                let expected = if op == AddressOperation::Offset {
                    AddressValue::Offset
                } else {
                    AddressValue::Base
                };
                return values.get(&RETURN_PLACE) == Some(&expected);
            }
            TerminatorKind::Goto { target, .. } => block = *target,
            TerminatorKind::Call {
                func,
                args,
                destination,
                target: Some(next),
                unwind,
                ..
            } if !matches!(unwind, rustc_middle::mir::UnwindAction::Cleanup(_)) => {
                let (Some((callee, _)), Some(dest)) = (func.const_fn_def(), destination.as_local())
                else {
                    return false;
                };
                let result = match &args[..] {
                    [source, count]
                        if op == AddressOperation::Offset
                            && source.node.ty(body, tcx) == base_ty
                            && count.node.ty(body, tcx).is_usize()
                            && operand(&values, &source.node) == Some(AddressValue::Base)
                            && operand(&values, &count.node) == Some(AddressValue::Count)
                            && address_operation(
                                tcx,
                                callee,
                                AddressOperation::Offset,
                                depth - 1,
                            ) =>
                    {
                        Some(AddressValue::Offset)
                    }
                    [source] => {
                        let nested = if source.node.ty(body, tcx).is_ref() {
                            AddressOperation::Storage
                        } else {
                            AddressOperation::Cast
                        };
                        address_operation(tcx, callee, nested, depth - 1)
                            .then(|| operand(&values, &source.node))
                            .flatten()
                    }
                    _ => None,
                };
                let Some(result) = result else { return false };
                values.insert(dest, result);
                block = *next;
            }
            _ => return false,
        }
    }
    false
}

pub(super) fn trace_copies(
    body: &Body<'_>,
    uses: &mut PrivateIterator,
    mut local: Local,
    mut use_at: Location,
) -> Option<(Local, Location)> {
    while let Some((loc, Rvalue::Use(Operand::Copy(source) | Operand::Move(source), ..))) =
        assignment(body, local)
    {
        if !dominates(body, loc, use_at) || !uses.locals.insert(local) {
            return None;
        }
        local = source.as_local()?;
        use_at = loc;
        uses.locations.insert(loc);
    }
    Some((local, use_at))
}

type Args<'a, 'tcx> = &'a [crate::compat::Spanned<Operand<'tcx>>];

pub(super) fn call<'a, 'tcx>(
    body: &'a Body<'tcx>,
    block: BasicBlock,
) -> Option<(DefId, Args<'a, 'tcx>, Local, BasicBlock)> {
    let TerminatorKind::Call {
        func,
        args,
        destination,
        target: Some(target),
        ..
    } = &body.basic_blocks[block].rapx_terminator().kind
    else {
        return None;
    };
    Some((
        func.const_fn_def()?.0,
        args,
        destination.as_local()?,
        *target,
    ))
}

pub(super) fn defining_call<'a, 'tcx>(
    body: &'a Body<'tcx>,
    local: Local,
) -> Option<(BasicBlock, Args<'a, 'tcx>)> {
    body.basic_blocks
        .indices()
        .filter_map(|block| {
            let (_, args, dest, _) = call(body, block)?;
            (dest == local).then_some((block, args))
        })
        .exactly_one()
        .ok()
}

pub(super) fn terminator(body: &Body<'_>, block: BasicBlock) -> Location {
    Location {
        block,
        statement_index: body.basic_blocks[block].statements.len(),
    }
}

pub(super) fn dominates(body: &Body<'_>, before: Location, after: Location) -> bool {
    if before.block == after.block {
        before.statement_index < after.statement_index
    } else {
        body.basic_blocks
            .dominators()
            .dominates(before.block, after.block)
    }
}

pub(super) fn returns_before(body: &Body<'_>, block: BasicBlock, after: Location) -> bool {
    call(body, block).is_some_and(|(_, _, _, normal)| {
        dominates(body, terminator(body, block), after)
            && body
                .basic_blocks
                .dominators()
                .dominates(normal, after.block)
    })
}

fn is_pointer_to<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, element: Ty<'tcx>) -> bool {
    matches!(ty.kind_ref(), TyKind::RawPtr(inner, Mutability::Mut)
        if tcx.erase_and_anonymize_regions(*inner) == tcx.erase_and_anonymize_regions(element))
}

pub(super) fn raw_method(tcx: TyCtxt<'_>, id: DefId, name: &str) -> bool {
    tcx.crate_name(id.krate) == sym::core
        && tcx.item_name(id).as_str() == name
        && tcx.inherent_impl_of_assoc(id).is_some_and(|owner| {
            matches!(
                tcx.type_of(owner)
                    .instantiate_identity()
                    .skip_norm_wip()
                    .kind(),
                TyKind::RawPtr(..)
            )
        })
}

fn maybe_uninit_method(tcx: TyCtxt<'_>, id: DefId, name: &str) -> bool {
    tcx.crate_name(id.krate) == sym::core
        && tcx.item_name(id).as_str() == name
        && tcx.inherent_impl_of_assoc(id).is_some_and(|owner| {
            tcx.type_of(owner)
                .instantiate_identity()
                .skip_norm_wip()
                .ty_adt_def()
                .is_some_and(|adt| type_ids::is_maybe_uninit_type(adt.did()))
        })
}
