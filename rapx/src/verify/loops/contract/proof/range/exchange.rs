//! Bind range equalities and replay one iteration over symbolic VM memory.

use rustc_hir::def::DefKind;
use rustc_middle::mir::UnwindAction;

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::{
    compat::FxHashMap,
    contract::{ContractKind, loop_annotations::local_init_array},
    verify::loops::contract::stable_buffer_bindings,
    vm::{
        LoopRangeExchange,
        memory::range::{Bound, Equality, RangeStep},
        transfer_chunks,
    },
};

use super::{array, *};
use crate::def_ids::other_api;

pub(in crate::verify::loops::contract::proof) fn prove_memory<'tcx>(
    graph: &PathGraph<'tcx>,
    header: BasicBlock,
    goals: &[&Property<'tcx>],
) -> Result<(BasicBlock, LoopRangeExchange, bool), &'static str> {
    let range =
        RangeIterator::recognize(graph, header).ok_or("mem needs a private range iterator")?;
    let body = graph.cfg.body();
    let tcx = graph.tcx();
    let env = crate::compat::typing_env_post_analysis(tcx, graph.def_id());
    let zero = matches!(range.start, Operand::Constant(value)
        if value.const_.try_eval_bits(tcx, env) == Some(0));
    let mut pointers = Vec::new();
    let mut pointer = |arg: &PropertyArg<'_>| {
        let id = argument(body, arg).ok_or("mem needs stable pointer parameters")?;
        if let Some(index) = pointers.iter().position(|&p| p == id) {
            return Ok(index);
        }
        pointers.push(id);
        Ok::<_, &'static str>(pointers.len() - 1)
    };
    let mut count = None;
    let mut bound = |arg: &PropertyArg<'_>| match arg {
        PropertyArg::Expr(ContractExpr::Const(0)) => Ok::<_, &'static str>(Bound::Zero),
        PropertyArg::Expr(ContractExpr::Place(place))
            if place.base.to_local() == range.local
                && place.plain_field_path().as_deref() == Some(&[0]) =>
        {
            Ok(Bound::Cursor)
        }
        _ => {
            let end = plain_local(arg)
                .filter(|id| range.end_locals.contains(id))
                .ok_or("mem bounds must be zero, the cursor or the range end")?;
            count = Some(end);
            Ok(Bound::End)
        }
    };
    let mut facts = Vec::new();
    for goal in goals {
        let [dst, src, lo, hi] = goal.args() else {
            return Err("expected a mem range equality");
        };
        facts.push(Equality {
            dst: pointer(dst)?,
            src: pointer(src)?,
            lo: bound(lo)?,
            hi: bound(hi)?,
        });
    }
    let [a, b] = pointers[..] else {
        return Err("mem induction needs two pointer parameters");
    };
    let count = count
        .or_else(|| {
            range
                .end_locals
                .iter()
                .copied()
                .find(|id| id.as_usize() <= body.arg_count)
        })
        .ok_or("mem needs a stable range end")?;
    if body.local_decls[a].ty != body.local_decls[b].ty {
        return Err("mem needs matching pointer types");
    }
    let TyKind::RawPtr(chunk, _) = body.local_decls[a].ty.kind_ref() else {
        return Err("expected a chunk pointer");
    };
    if !zero || !stable_buffer_bindings(body, &[a, b]) {
        return Err("mem needs stable pointers and the full zero-based range");
    }
    if *chunk != tcx.types.u8
        && !local_init_array(*chunk).is_some_and(|(element, _)| element == tcx.types.u8)
    {
        return Err("mem currently supports u8 and MaybeUninit byte chunks");
    }
    let mut step = RangeStep::new();
    let exit = iteration(graph, header, &range, [a, b], &mut step)
        .ok_or("unsupported memory effect in range loop")?;
    let exchanged = step.prove(&facts)?;
    Ok((
        exit,
        LoopRangeExchange::Chunks {
            left: a,
            right: b,
            count,
        },
        exchanged,
    ))
}

pub(in crate::verify::loops::contract::proof) fn exchange_has_entry_fact<'tcx>(
    graph: &PathGraph<'tcx>,
    exchange: &LoopRangeExchange,
    requires: &[Property<'tcx>],
) -> bool {
    let body = graph.cfg.body();
    let tcx = graph.tcx();
    let LoopRangeExchange::Chunks {
        left: a,
        right: b,
        count,
    } = *exchange
    else {
        return false;
    };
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

#[derive(Clone)]
enum Value {
    Index,
    Base(usize),
    Chunk(usize),
    Loaded(Int),
    Unit,
}

fn iteration(
    graph: &PathGraph<'_>,
    header: BasicBlock,
    range: &RangeIterator<'_, '_>,
    pointers: [Local; 2],
    step: &mut RangeStep,
) -> Option<BasicBlock> {
    let body = graph.cfg.body();
    let tcx = graph.tcx();
    let (_, _, option, dispatch) = array::call(body, header)?;
    if !body.local_decls[option]
        .ty
        .ty_adt_def()
        .is_some_and(|def| crate::def_ids::diagnostic_api::is_option(tcx, def.did()))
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
    for (index, pointer) in pointers.into_iter().enumerate() {
        values.insert(pointer, Value::Base(index));
    }
    let mut block = some;
    let mut seen = FxHashSet::default();

    while block != header {
        if !region.blocks.contains(&block.as_usize()) || !seen.insert(block) {
            return None;
        }
        let data = &body.basic_blocks[block];
        let get = |step: &RangeStep, op: &Operand<'_>, locals: &FxHashMap<Local, Value>| {
            if matches!(op, Operand::Constant(value) if value.const_.ty().is_unit()) {
                return Some(Value::Unit);
            }
            let place = op.place()?;
            match &place.projection[..] {
                [] => locals.get(&place.local).cloned(),
                [ProjectionElem::Deref] => {
                    let Value::Chunk(base) = locals.get(&place.local)? else {
                        return None;
                    };
                    Some(Value::Loaded(step.read(*base)))
                }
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
                    let value = match &assign.1 {
                        Rvalue::Use(op, ..) => get(step, op, &values)?,
                        Rvalue::BinaryOp(rustc_middle::mir::BinOp::Offset, operands) => {
                            let Value::Base(base) = get(step, &operands.0, &values)? else {
                                return None;
                            };
                            if !matches!(get(step, &operands.1, &values)?, Value::Index) {
                                return None;
                            }
                            Value::Chunk(base)
                        }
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
                    if matches!(&assign.0.projection[..], [ProjectionElem::Deref]) {
                        let Value::Chunk(base) = values.get(&assign.0.local)? else {
                            return None;
                        };
                        let Value::Loaded(term) = value else {
                            return None;
                        };
                        step.write(*base, &term);
                        continue;
                    }
                    let local = assign.0.as_local()?;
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
                let left = get(step, &left.node, &values)?;
                let right = get(step, &right.node, &values)?;
                let value = match (left, right) {
                    (Value::Base(base), Value::Index)
                        if other_api::raw_pointer_method(tcx, id)
                            == Some(other_api::RawPointerMethod::Add) =>
                    {
                        Value::Chunk(base)
                    }
                    (Value::Chunk(a), Value::Chunk(b))
                        if a != b
                            && tcx.def_kind(id) == DefKind::Fn
                            && tcx.is_mir_available(id) =>
                    {
                        let [x, y] =
                            transfer_chunks(tcx.optimized_mir(id), [step.read(a), step.read(b)])?;
                        step.write(a, &x);
                        step.write(b, &y);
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
    (!private.escapes).then_some(none)
}
