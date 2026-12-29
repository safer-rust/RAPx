//! Unfold at most two nodes at each end of a bidirectional chain. A longer
//! middle is framed out: neither of the links into it may be inspected or
//! overwritten, and neither boundary node may be released.
use super::{deref_field, field_bound};
use crate::{
    analysis::recursive::traversal::links::{self, Links},
    compat::{FxHashMap, MirTerminatorExt as _},
    contract::{self, Property},
    def_ids::{
        diagnostic_api,
        other_api::{self, BoxMethod},
    },
    limit::{PATH_LIMIT, TargetTimeBudget},
    util::mir_utils,
};
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{
        Body, BorrowKind, CastKind, Local, Operand, Rvalue, START_BLOCK, StatementKind,
        TerminatorKind,
    },
    ty::{Mutability, Ty, TyCtxt, TyKind},
};

pub(crate) fn query_binding<'a, 'tcx>(
    tcx: TyCtxt<'tcx>,
    property: &'a Property<'tcx>,
) -> Option<(DefId, Vec<&'a contract::ContractPlace>)> {
    let args = safety_tags::spec::ValidNumArgs::from_property(property)?;
    let [condition] = args.condition else {
        return None;
    };
    let contract::ContractExpr::MethodCall {
        method,
        receiver,
        args,
    } = &condition.lhs
    else {
        return None;
    };
    if condition.op != contract::RelOp::Eq
        || !matches!(condition.rhs, contract::ContractExpr::Const(1))
        || !crate::vm::inline::pointer_query(tcx, *method)
    {
        return None;
    }
    let places = std::iter::once(receiver.as_ref())
        .chain(args)
        .map(|arg| match arg {
            contract::ContractExpr::Place(place) if place.base == contract::PlaceBase::Local(1) => {
                Some(place)
            }
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    Some((*method, places))
}

/// Map the predicate's MIR endpoints to the caller's fields in argument order.
pub(crate) fn bound_links(
    tcx: TyCtxt<'_>,
    method: DefId,
    places: &[&contract::ContractPlace],
) -> Option<links::Links<usize>> {
    let shape = links::infer(tcx, method)?;
    let [head, tail] = shape.ends.map(|p| {
        if let [receiver] = places
            && receiver.projections.is_empty()
        {
            return links::field(p);
        }
        let arg = p.as_local()?.as_usize().checked_sub(1)?;
        match places.get(arg)?.projections.as_slice() {
            [contract::ContractProjection::Field { index }] => Some(*index),
            _ => None,
        }
    });
    Some(links::Links {
        ends: [head?, tail?],
        edges: shape.edges,
    })
}

const NULL: usize = 0;
const FRESH: usize = 5;

#[derive(Clone, Copy)]
enum Value {
    Ptr(usize),
    Node([usize; 2]),
    Boxed(usize),
    Borrow(usize),
    Test(bool),
    Other,
}

struct Chain {
    ends: [usize; 2],
    edges: [Option<[usize; 2]>; FRESH + 1],
    segment: bool,
}

impl Chain {
    fn new(n: usize) -> Self {
        let mut edges = [None; FRESH + 1];
        for i in 1..=n {
            edges[i] = Some([i - 1, if i == n { NULL } else { i + 1 }]);
        }
        Self {
            ends: [usize::from(n != 0), n],
            edges,
            segment: n == 4,
        }
    }

    fn edge(&mut self, i: usize, side: usize) -> Option<&mut usize> {
        if self.segment && matches!((i, side), (2, 1) | (3, 0)) {
            return None;
        }
        Some(&mut self.edges[i].as_mut()?[side])
    }

    // Only this check can cross the opaque segment. Its saved boundary
    // links let us contract it to a single edge in either direction.
    fn valid(&self) -> bool {
        let mut current = self.ends[0];
        let mut previous = NULL;
        for _ in 0..=FRESH {
            if current == NULL {
                return previous == self.ends[1];
            }
            let Some([back, next]) = self.edges[current] else {
                return false;
            };
            if back != previous {
                return false;
            }
            previous = current;
            current = next;
        }
        false
    }
}

pub(crate) fn preserves_links<'tcx>(
    tcx: TyCtxt<'tcx>,
    target: DefId,
    links: Links<usize>,
    budget: TargetTimeBudget,
) -> bool {
    let body = tcx.optimized_mir(target);
    let receiver = body.local_decls[Local::from_usize(1)].ty;
    let TyKind::Ref(_, _, Mutability::Mut) = receiver.kind() else {
        return false;
    };
    let owner = receiver.peel_refs();
    let [head, tail] = links.ends;
    if head == tail {
        return false;
    };
    let Some(ptr) = mir_utils::projected_field_ty(tcx, owner, &[head]) else {
        return false;
    };
    let Some(node) = mir_utils::pointee_ty(ptr) else {
        return false;
    };
    if !ptr.is_raw_ptr()
        || !owner.ty_adt_def().is_some_and(|a| a.is_struct())
        || !node
            .ty_adt_def()
            .is_some_and(|a| a.is_struct() && !a.has_dtor(tcx))
        || mir_utils::projected_field_ty(tcx, owner, &[tail]) != Some(ptr)
        || links
            .edges
            .iter()
            .any(|i| mir_utils::projected_field_ty(tcx, node, &[*i]) != Some(ptr))
        || !other_api::uses_default_global_allocator(tcx)
    {
        return false;
    }
    (0..=4).all(|n| {
        replay(
            tcx,
            body,
            node,
            [head, tail],
            links.edges,
            Chain::new(n),
            budget,
        )
        .is_some()
    })
}

fn replay<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    node: Ty<'tcx>,
    ends: [usize; 2],
    edges: [usize; 2],
    mut chain: Chain,
    budget: TargetTimeBudget,
) -> Option<()> {
    use Value::*;
    let receiver = Local::from_usize(1);
    let mut locals = FxHashMap::default();
    let mut bb = START_BLOCK;
    let mut allocated = false;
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
                    Some(p) if p.as_local().is_some() => *locals.get(&p.local).unwrap_or(&Other),
                    Some(p) if p.local == receiver => {
                        let i = deref_field(&p)?;
                        Ptr(chain.ends[ends.iter().position(|&e| e == i)?])
                    }
                    Some(p) => {
                        let Ptr(i) = *locals.get(&p.local)? else {
                            return None;
                        };
                        let f = deref_field(&p)?;
                        chain.edges[i]?;
                        if let Some(side) = edges.iter().position(|&e| e == f) {
                            Ptr(*chain.edge(i, side)?)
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
                    Node([read(edges[0])?, read(edges[1])?])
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
                    if let Some(side) = ends.iter().position(|&e| e == f) {
                        let Ptr(i) = val else { return None };
                        chain.ends[side] = i;
                    } else if !dst.ty(body, tcx).ty.is_usize() {
                        return None;
                    }
                } else {
                    let Ptr(i) = *locals.get(&dst.local)? else {
                        return None;
                    };
                    let Ptr(j) = val else { return None };
                    *chain.edge(i, edges.iter().position(|&e| e == f)?)? = j;
                }
            }
        }
        bb = match &block.rapx_terminator().kind {
            TerminatorKind::Return => return chain.valid().then_some(()),
            TerminatorKind::Goto { target, .. } => *target,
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
                    .and_then(|a| locals.get(&a.node.place()?.as_local()?).copied());
                let val = if diagnostic_api::is_ptr_null_mut(tcx, id) {
                    Ptr(NULL)
                } else if diagnostic_api::is_ptr_is_null(tcx, id) {
                    let Ptr(i) = arg? else { return None };
                    Test(i == NULL)
                } else {
                    match (other_api::box_method(tcx, id), arg?) {
                        (Some(BoxMethod::New), Node(pair)) if !allocated => {
                            allocated = true;
                            chain.edges[FRESH] = Some(pair);
                            Boxed(FRESH)
                        }
                        (Some(BoxMethod::IntoRaw), Boxed(i)) => Ptr(i),
                        (Some(BoxMethod::FromRaw), Ptr(i)) => {
                            chain.edges[i]?;
                            Boxed(i)
                        }
                        (_, Borrow(i))
                            if field_bound::global_box_deallocation(tcx, body, func, args) =>
                        {
                            if chain.segment && matches!(i, 2 | 3) {
                                return None;
                            }
                            chain.edges[i].take()?;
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
