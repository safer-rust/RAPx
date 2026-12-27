//! Trace a value into the return place, including aggregate fields.

use crate::analysis::dataflow::liveness::terminator_uses_any_local;
use crate::compat::MirTerminatorExt as _;
use crate::util::mir_utils::operand_mir_place;
use rustc_abi::{FIRST_VARIANT, FieldIdx, VariantIdx};
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    AggregateKind, Local, Place, ProjectionElem, Rvalue, StatementKind, TerminatorKind,
};
use rustc_middle::ty::TyCtxt;

pub(crate) fn destination_flows_to_return(
    tcx: TyCtxt<'_>,
    caller: DefId,
    destination: Option<Local>,
) -> bool {
    destination_return_path(tcx, caller, destination).is_some()
}

/// A field path through tuples, arrays and ADTs. The variant of a field is 0
/// unless its type is an enum, and element `i` of an array is field `i`.
pub(crate) type VariantFieldPath = Vec<(VariantIdx, FieldIdx)>;

/// Where `destination` is stored in the return place: `[]` when it is returned
/// as a whole, otherwise the fields that lead to it, such as element `i` of a
/// tuple or the payload of `Some`. `None` when it does not flow to the return
/// place.
pub(crate) fn destination_return_path(
    tcx: TyCtxt<'_>,
    caller: DefId,
    destination: Option<Local>,
) -> Option<VariantFieldPath> {
    let destination = destination?;
    if destination.as_usize() == 0 {
        return Some(Vec::new());
    }
    let body = tcx.optimized_mir(caller);
    // A temporary may have the return type but only control a branch.
    // Follow value flow to _0, including copies across out-of-order blocks.
    // Each entry is a local that holds the view and where it is stored in it.
    let mut views = vec![(destination, Vec::new())];
    let mut next = 0;
    while let Some((local, path)) = views.get(next).cloned() {
        next += 1;
        for block in body.basic_blocks.iter() {
            let term = &block.rapx_terminator().kind;
            let flows = block.statements.iter().filter_map(|statement| {
                let StatementKind::Assign(assign) = &statement.kind else {
                    return None;
                };
                let (target, rvalue) = assign.as_ref();
                let mut target_path = field_path(target);
                target_path.extend(view_path_in_rvalue(rvalue, local, &path)?);
                Some((target.local, target_path))
            });
            // Conservatively allow calls to forward views through pointers
            // and aggregates. A scalar observation cannot carry the borrow.
            let call = match term {
                TerminatorKind::Call {
                    destination: out, ..
                } if terminator_uses_any_local(term, |used| used == local)
                    && !out.ty(&body.local_decls, tcx).ty.is_primitive() =>
                {
                    Some((out.local, field_path(out)))
                }
                _ => None,
            };
            for view in flows.chain(call) {
                if view.0 == rustc_middle::mir::RETURN_PLACE {
                    return Some(view.1);
                }
                if !views.contains(&view) {
                    views.push(view);
                }
            }
        }
    }
    None
}

/// The fields a place selects, up to its first dereference.
fn field_path(place: &Place<'_>) -> VariantFieldPath {
    let mut path = Vec::new();
    let mut variant = FIRST_VARIANT;
    for projection in place.projection {
        match projection {
            ProjectionElem::Downcast(_, index) => variant = index,
            ProjectionElem::Field(field, _) => {
                path.push((std::mem::replace(&mut variant, FIRST_VARIANT), field));
            }
            ProjectionElem::Deref => break,
            _ => {}
        }
    }
    path
}

/// Where a view stored at `path` of `local` is stored in the value of `rvalue`.
/// `None` when `rvalue` does not carry the view.
fn view_path_in_rvalue(
    rvalue: &Rvalue<'_>,
    local: Local,
    path: &[(VariantIdx, FieldIdx)],
) -> Option<VariantFieldPath> {
    // The part of `path` left below the fields `place` selects. A path may end
    // early, at the result of a call.
    let below = |place: &Place<'_>| {
        let selected = field_path(place);
        let common = selected.len().min(path.len());
        (place.local == local && selected[..common] == path[..common])
            .then(|| path[common..].to_vec())
    };
    // Loading the pointee by value does not copy the reference that was
    // dereferenced.
    let loaded = |place: &Place<'_>| below(place).filter(|_| !place.is_indirect());
    match rvalue {
        // Borrowing through a projection keeps the view.
        Rvalue::Ref(_, _, place) | Rvalue::RawPtr(_, place) => below(place).map(|_| Vec::new()),
        Rvalue::Aggregate(kind, operands) => {
            operands.iter_enumerated().find_map(|(field, operand)| {
                let stored = loaded(operand_mir_place(operand)?)?;
                let mut path = match **kind {
                    // The data pointer and the pointer made from it.
                    AggregateKind::RawPtr(..) => Vec::new(),
                    AggregateKind::Adt(_, variant, _, _, union_field) => {
                        vec![(variant, union_field.unwrap_or(field))]
                    }
                    _ => vec![(FIRST_VARIANT, field)],
                };
                path.extend(stored);
                Some(path)
            })
        }
        // A cast yields a pointer, or other fields after a transmute.
        Rvalue::Cast(_, operand, _) => loaded(operand_mir_place(operand)?).map(|_| Vec::new()),
        Rvalue::Use(operand, ..) => loaded(operand_mir_place(operand)?),
        Rvalue::CopyForDeref(place) => loaded(place),
        _ => None,
    }
}
