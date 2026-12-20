//! Prove a range exchange from the order of loads and stores in the callee MIR.

use rustc_hir::def::DefKind;
use rustc_middle::mir::UnwindAction;
use rustc_span::sym;

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::{
    compat::FxHashMap,
    contract::{ContractKind, loop_annotations::local_init_array},
    verify::loops::contract::stable_buffer_bindings,
    vm::{LoopRangeExchange, is_byte_exchange_body},
};

use super::{array, *};

pub(in crate::verify::loops::contract::proof) fn recognize_exchange<'tcx>(
    graph: &PathGraph<'tcx>,
    header: BasicBlock,
    goal: &Property<'tcx>,
) -> Result<(BasicBlock, LoopRangeExchange), &'static str> {
    let range =
        RangeIterator::recognize(graph, header).ok_or("Swapped needs a private range iterator")?;
    let body = graph.cfg.body();
    let tcx = graph.tcx();
    let env = crate::compat::typing_env_post_analysis(tcx, graph.def_id());
    let zero = matches!(range.start, Operand::Constant(value)
        if value.const_.try_eval_bits(tcx, env) == Some(0));
    let [left, right, count] = goal.args() else {
        return Err("expected Swapped(left, right, count)");
    };
    let (Some(a), Some(b)) = (argument(body, left), argument(body, right)) else {
        return Err("Swapped currently requires two stable pointer parameters");
    };
    let TyKind::RawPtr(chunk, _) = body.local_decls[a].ty.kind_ref() else {
        return Err("expected a chunk pointer");
    };
    let Some(count) = plain_local(count).filter(|local| range.end_locals.contains(local)) else {
        return Err("Swapped count must be the range's upper bound");
    };
    if !zero || !stable_buffer_bindings(body, &[a, b]) {
        return Err("Swapped needs stable pointers and the full zero-based range");
    }
    if *chunk != tcx.types.u8
        && !local_init_array(*chunk).is_some_and(|(element, _)| element == tcx.types.u8)
    {
        return Err("Swapped currently supports u8 and MaybeUninit byte chunks");
    }
    let exit = iteration(graph, header, &range, [a, b])
        .ok_or("MIR does not exchange the corresponding chunks on every iteration")?;
    // Each iteration extends the exchanged prefix by one, provided the
    // two complete ranges are disjoint at entry.
    Ok((
        exit,
        LoopRangeExchange {
            left: a,
            right: b,
            count,
        },
    ))
}

pub(in crate::verify::loops::contract::proof) fn exchange_has_entry_fact<'tcx>(
    graph: &PathGraph<'tcx>,
    exchange: &LoopRangeExchange,
    requires: &[Property<'tcx>],
) -> bool {
    let body = graph.cfg.body();
    let tcx = graph.tcx();
    let LoopRangeExchange {
        left: a,
        right: b,
        count,
    } = *exchange;
    let TyKind::RawPtr(chunk, _) = body.local_decls[a].ty.kind_ref() else {
        return false;
    };
    count.as_usize() <= body.arg_count && requires.iter().any(|fact| {
        fact.contract_kind() == ContractKind::Precond
            && fact.kind() == Some(PropertyKind::NonOverlap)
            && matches!(fact.args(), [x, y, PropertyArg::Ty(ty), n]
                if matches!((argument(body, x), argument(body, y)),
                    (Some(x), Some(y)) if (x == a && y == b) || (x == b && y == a))
                    && tcx.erase_and_anonymize_regions(*ty) == tcx.erase_and_anonymize_regions(*chunk)
                    && argument(body, n) == Some(count))
    })
}

fn argument(body: &Body<'_>, arg: &PropertyArg<'_>) -> Option<Local> {
    plain_local(arg).filter(|local| (1..=body.arg_count).contains(&local.as_usize()))
}

fn plain_local(arg: &PropertyArg<'_>) -> Option<Local> {
    let PropertyArg::Expr(ContractExpr::Place(place)) = arg else {
        return None;
    };
    place.projections.is_empty().then(|| place.base.to_local())
}

#[derive(Clone, Copy, PartialEq)]
enum Value {
    Index,
    Base(Local),
    Chunk(Local),
    Unit,
}

fn iteration(
    graph: &PathGraph<'_>,
    header: BasicBlock,
    range: &RangeIterator<'_, '_>,
    pointers: [Local; 2],
) -> Option<BasicBlock> {
    let body = graph.cfg.body();
    let tcx = graph.tcx();
    let (_, _, option, dispatch) = array::call(body, header)?;
    if !body.local_decls[option]
        .ty
        .ty_adt_def()
        .is_some_and(|def| tcx.is_diagnostic_item(sym::Option, def.did()))
    {
        return None;
    }
    let TerminatorKind::SwitchInt { discr, targets } =
        &body.basic_blocks[dispatch].rapx_terminator().kind
    else {
        return None;
    };
    let disc = discr.place()?.as_local()?;
    let (disc_at, Rvalue::Discriminant(source)) = assignment(body, disc)? else {
        return None;
    };
    if disc_at.block != dispatch || source.as_local() != Some(option) {
        return None;
    }
    let none = targets.target_for_value(0);
    let some = targets.target_for_value(1);
    let region = LoopRegion::new(graph, header)?;
    if none == some
        || region.blocks.contains(&none.as_usize())
        || !matches!(
            body.basic_blocks[targets.otherwise()]
                .rapx_terminator()
                .kind,
            TerminatorKind::Unreachable
        )
    {
        return None;
    }
    let mut private = PrivateIterator::default();
    private.locals.extend([option, disc]);
    for block in [header, dispatch] {
        let data = &body.basic_blocks[block];
        for (index, statement) in data.statements.iter().enumerate() {
            let at = Location {
                block,
                statement_index: index,
            };
            match &statement.kind {
                StatementKind::Assign(assign)
                    if range.private.locations.contains(&at) || at == disc_at =>
                {
                    private.locals.insert(assign.0.as_local()?);
                }
                StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::Nop => {}
                _ => return None,
            }
            private.locations.insert(at);
        }
        private.locations.insert(Location {
            block,
            statement_index: data.statements.len(),
        });
    }

    let mut values = FxHashMap::default();
    for pointer in pointers {
        values.insert(pointer, Value::Base(pointer));
    }
    let mut block = some;
    let mut seen = FxHashSet::default();
    let mut exchanged = false;
    while block != header {
        if !region.blocks.contains(&block.as_usize()) || !seen.insert(block) {
            return None;
        }
        let data = &body.basic_blocks[block];
        let get = |op: &Operand<'_>, locals: &FxHashMap<Local, Value>| {
            if matches!(op, Operand::Constant(value) if value.const_.ty().is_unit()) {
                return Some(Value::Unit);
            }
            let place = op.place()?;
            match &place.projection[..] {
                [] => locals.get(&place.local).copied(),
                [
                    ProjectionElem::Downcast(_, variant),
                    ProjectionElem::Field(field, _),
                ] if place.local == option && variant.as_usize() == 1 && field.as_usize() == 0 => {
                    Some(Value::Index)
                }
                _ => None,
            }
        };
        for (index, statement) in data.statements.iter().enumerate() {
            private.locations.insert(Location {
                block,
                statement_index: index,
            });
            match &statement.kind {
                StatementKind::Assign(assign) => {
                    let local = assign.0.as_local()?;
                    let value = match &assign.1 {
                        Rvalue::Use(op, ..) => get(op, &values)?,
                        Rvalue::Ref(_, BorrowKind::Mut { .. }, referent)
                            if matches!(&referent.projection[..], [ProjectionElem::Deref]) =>
                        {
                            match values.get(&referent.local)? {
                                Value::Chunk(base) => Value::Chunk(*base),
                                _ => return None,
                            }
                        }
                        _ => return None,
                    };
                    if local.as_usize() <= body.arg_count || values.insert(local, value).is_some() {
                        return None;
                    }
                    private.locals.insert(local);
                }
                StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                    if local.as_usize() <= body.arg_count {
                        return None;
                    }
                    values.remove(local);
                    private.locals.insert(*local);
                }
                StatementKind::Nop => {}
                _ => return None,
            }
        }
        private.locations.insert(Location {
            block,
            statement_index: data.statements.len(),
        });
        match &data.rapx_terminator().kind {
            TerminatorKind::Goto { target, .. } => block = *target,
            TerminatorKind::Call { unwind, .. } if !matches!(unwind, UnwindAction::Cleanup(_)) => {
                let (id, args, dest, next) = array::call(body, block)?;
                let [left, right] = args else { return None };
                let left = get(&left.node, &values)?;
                let right = get(&right.node, &values)?;
                let value = match (left, right) {
                    (Value::Base(base), Value::Index) if array::raw_method(tcx, id, "add") => {
                        Value::Chunk(base)
                    }
                    (Value::Chunk(a), Value::Chunk(b))
                        if !exchanged
                            && a != b
                            && pointers.contains(&a)
                            && pointers.contains(&b)
                            && tcx.def_kind(id) == DefKind::Fn
                            && tcx.is_mir_available(id)
                            && is_byte_exchange_body(tcx.optimized_mir(id)) =>
                    {
                        exchanged = true;
                        Value::Unit
                    }
                    _ => return None,
                };
                if dest.as_usize() <= body.arg_count || values.insert(dest, value).is_some() {
                    return None;
                }
                private.locals.insert(dest);
                block = next;
            }
            _ => return None,
        }
    }
    private.visit_body(body);
    (exchanged && !private.escapes).then_some(none)
}
