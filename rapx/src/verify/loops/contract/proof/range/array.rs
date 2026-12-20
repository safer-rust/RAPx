//! Initialized prefixes of private local arrays written by a range loop.

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::{Mutability, Ty, TyCtxt};
use rustc_span::sym;
use z3::ast::Ast as _;

use crate::{contract::loop_annotations::local_init_array, def_ids::type_ids};

use super::{
    super::{TargetTimeBudget, enumerate},
    *,
};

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
) -> Option<(BasicBlock, Property<'tcx>)> {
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

    // Only the linked, dominated by-value consumption may use the array afterwards.
    let (checkpoint, moved, arg) = body
        .basic_blocks
        .indices()
        .filter_map(|block| {
            let (id, args, _, _) = call(body, block)?;
            let [arg] = args else { return None };
            let arg = arg.node.place()?.as_local()?;
            let (loc, Rvalue::Use(Operand::Move(source), ..)) = assignment(body, arg)? else {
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
    (!uses.escapes).then_some((checkpoint, exit))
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
    let (add, add_args) = defining_call(body, access)?;
    let [base, index] = add_args else { return None };
    if !raw_method(tcx, call(body, add)?.0, "add")
        || !returns_before(body, add, terminator(body, write))
    {
        return None;
    }
    uses.locals.insert(access);
    uses.locations.insert(terminator(body, add));

    let mut index = index.node.place()?.as_local()?;
    let mut use_at = terminator(body, add);
    loop {
        let (loc, Rvalue::Use(Operand::Copy(source) | Operand::Move(source), ..)) =
            assignment(body, index)?
        else {
            return None;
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

    let (base, use_at) = trace_copies(
        body,
        uses,
        base.node.place()?.as_local()?,
        terminator(body, add),
    )?;
    let (cast, cast_args) = defining_call(body, base)?;
    let [pointer] = cast_args else { return None };
    if !raw_method(tcx, call(body, cast)?.0, "cast")
        || !is_pointer_to(tcx, body.local_decls[base].ty, element)
        || !returns_before(body, cast, use_at)
    {
        return None;
    }
    uses.locals.insert(base);
    uses.locations.insert(terminator(body, cast));
    let (pointer, use_at) = trace_copies(
        body,
        uses,
        pointer.node.place()?.as_local()?,
        terminator(body, cast),
    )?;

    let (as_mut_ptr, args) = defining_call(body, pointer)?;
    let [borrow] = args else { return None };
    if !maybe_uninit_method(tcx, call(body, as_mut_ptr)?.0, "as_mut_ptr")
        || !returns_before(body, as_mut_ptr, use_at)
    {
        return None;
    }
    uses.locals.insert(pointer);
    uses.locations.insert(terminator(body, as_mut_ptr));
    let borrow = borrow.node.place()?.as_local()?;
    let (loc, Rvalue::Ref(_, BorrowKind::Mut { .. }, source)) = assignment(body, borrow)? else {
        return None;
    };
    if source.as_local() != Some(array)
        || !returns_before(body, construct, loc)
        || !dominates(body, loc, terminator(body, as_mut_ptr))
    {
        return None;
    }
    uses.locals.insert(borrow);
    uses.locations.insert(loc);
    Some(())
}

fn trace_copies(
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

fn defining_call<'a, 'tcx>(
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

fn terminator(body: &Body<'_>, block: BasicBlock) -> Location {
    Location {
        block,
        statement_index: body.basic_blocks[block].statements.len(),
    }
}

fn dominates(body: &Body<'_>, before: Location, after: Location) -> bool {
    if before.block == after.block {
        before.statement_index < after.statement_index
    } else {
        body.basic_blocks
            .dominators()
            .dominates(before.block, after.block)
    }
}

fn returns_before(body: &Body<'_>, block: BasicBlock, after: Location) -> bool {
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
