//! Replay structural changes. Reject writes through unknown pointers.
use super::{
    binding::Segment,
    heap::{Fields, Heap, NULL},
};
use crate::{
    analysis::dataflow::mir_effects::{global_box_deallocation, only_deallocates_box},
    compat::{FxHashMap, MirTerminatorExt as _},
    def_ids::{
        diagnostic_api,
        other_api::{self, BoxMethod},
    },
    limit::{PATH_LIMIT, TargetTimeBudget},
    util::mir_utils::deref_field,
};
use rustc_middle::{
    mir::{
        Body, BorrowKind, CastKind, Local, Operand, Rvalue, START_BLOCK, StatementKind,
        TerminatorKind,
    },
    ty::{Ty, TyCtxt},
};

#[derive(Clone)]
enum Value {
    Ptr(usize),
    Node(Fields),
    Boxed(usize),
    Borrow(usize),
    Test(bool),
    Other,
}

pub(super) fn replay<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    node: Ty<'tcx>,
    shape: &Segment,
    heap: &mut Heap,
    budget: TargetTimeBudget,
) -> Option<()> {
    use Value::*;
    let receiver = Local::from_usize(1);
    let mut locals = FxHashMap::<Local, Value>::default();
    let mut bb = START_BLOCK;

    for _ in 0..PATH_LIMIT {
        if budget.expired() {
            return None;
        }
        let block = &body.basic_blocks[bb];
        for s in &block.statements {
            let pair = match &s.kind {
                StatementKind::Assign(pair) => pair,
                StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => {
                    locals.remove(l);
                    continue;
                }
                StatementKind::Nop => continue,
                _ => return None,
            };
            let dst = pair.0;
            let val = match &pair.1 {
                Rvalue::Use(op, ..) => match op.place() {
                    None => Other,
                    Some(p) if p.as_local().is_some() => {
                        locals.get(&p.local).cloned().unwrap_or(Other)
                    }
                    Some(p) if p.local == receiver => {
                        let i = deref_field(&p)?;
                        Ptr(*heap.owner.get(&i)?)
                    }
                    Some(p) => {
                        let Ptr(i) = *locals.get(&p.local)? else {
                            return None;
                        };
                        let f = deref_field(&p)?;
                        heap.live(i)?;
                        if let Some(&relation) = shape.fields.get(&f) {
                            Ptr(*heap.edge(i, f, relation)?)
                        } else {
                            Other
                        }
                    }
                },
                Rvalue::Aggregate(_, ops) if dst.ty(body, tcx).ty == node => {
                    let read = |f| {
                        let op: &Operand<'tcx> = ops.iter().nth(f)?;
                        let Ptr(i) = *locals.get(&op.place()?.as_local()?)? else {
                            return None;
                        };
                        Some(i)
                    };
                    Node(
                        shape
                            .fields
                            .keys()
                            .map(|&f| Some((f, read(f)?)))
                            .collect::<Option<_>>()?,
                    )
                }
                Rvalue::Cast(CastKind::BoxDerefTransmute, op, _) => {
                    let Boxed(i) = *locals.get(&op.place()?.local)? else {
                        return None;
                    };
                    Ptr(i)
                }
                Rvalue::Ref(_, BorrowKind::Mut { .. }, p) => {
                    let Boxed(i) = *locals.get(&p.as_local()?)? else {
                        return None;
                    };
                    Borrow(i)
                }
                Rvalue::Aggregate(..)
                | Rvalue::BinaryOp(..)
                | Rvalue::Cast(CastKind::Transmute, ..) => Other,
                _ => return None,
            };
            if let Some(l) = dst.as_local() {
                if l == receiver {
                    return None;
                }
                locals.insert(l, val);
            } else {
                let f = deref_field(&dst)?;
                if dst.local == receiver {
                    if let Some(slot) = heap.owner.get_mut(&f) {
                        let Ptr(i) = val else { return None };
                        *slot = i;
                    } else if !dst.ty(body, tcx).ty.is_usize() && !matches!(val, Ptr(NULL)) {
                        return None;
                    }
                } else {
                    let Ptr(i) = *locals.get(&dst.local)? else {
                        return None;
                    };
                    let Ptr(j) = val else { return None };
                    if let Some(&relation) = shape.fields.get(&f) {
                        *heap.edge(i, f, relation)? = j;
                    } else {
                        // Clearing an unrelated raw link on a known live node
                        // cannot change the traversal's read footprint.
                        heap.live(i)?;
                        if j != NULL {
                            return None;
                        }
                    }
                }
            }
        }
        bb = match &block.rapx_terminator().kind {
            TerminatorKind::Return => return heap.valid(shape).then_some(()),
            TerminatorKind::Goto { target, .. } => *target,
            TerminatorKind::Drop { place, target, .. } => {
                let Boxed(i) = locals.remove(&place.as_local()?)? else {
                    return None;
                };
                let env = crate::compat::typing_env_post_analysis(tcx, body.source.def_id());
                if !only_deallocates_box(tcx, env, place.ty(body, tcx).ty) {
                    return None;
                }
                heap.release(i)?;
                *target
            }
            TerminatorKind::SwitchInt { discr, targets } => {
                let Test(b) = *locals.get(&discr.place()?.as_local()?)? else {
                    return None;
                };
                targets.target_for_value(b as u128)
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                target: Some(target),
                ..
            } => {
                let id = func.const_fn_def()?.0;
                let dest = destination.as_local()?;
                if dest == receiver {
                    return None;
                }
                let arg = args
                    .first()
                    .and_then(|a| locals.get(&a.node.place()?.as_local()?).cloned());
                let val = if diagnostic_api::is_ptr_null_mut(tcx, id) {
                    Ptr(NULL)
                } else if diagnostic_api::is_ptr_is_null(tcx, id) {
                    let Ptr(i) = arg? else { return None };
                    Test(i == NULL)
                } else {
                    match (other_api::box_method(tcx, id), arg?) {
                        (Some(BoxMethod::New), Node(fields)) => Boxed(heap.allocate(fields)),
                        (Some(BoxMethod::IntoRaw), Boxed(i)) => Ptr(i),
                        (Some(BoxMethod::FromRaw), Ptr(i)) => {
                            heap.live(i)?;
                            Boxed(i)
                        }
                        (_, Borrow(i)) if global_box_deallocation(tcx, body, func, args) => {
                            heap.release(i)?;
                            Other
                        }
                        _ => return None,
                    }
                };
                locals.insert(dest, val);
                *target
            }
            _ => return None,
        };
    }
    None
}
