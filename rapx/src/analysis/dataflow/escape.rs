//! Trace a value into the return place, including aggregate fields.

use crate::analysis::dataflow::{
    call_read, liveness::terminator_uses_any_local, pointer_view::view_derived_locals,
};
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
    !destination_return_paths(tcx, caller, destination).is_empty()
}

/// A field path through tuples, arrays and ADTs. The variant of a field is 0
/// unless its type is an enum, and element `i` of an array is field `i`.
pub(crate) type VariantFieldPath = Vec<(VariantIdx, FieldIdx)>;

/// Where `destination` is stored in the return place: `[]` when it is returned
/// as a whole, otherwise the fields that lead to it, such as element `i` of a
/// tuple or the payload of `Some`. A view can occur in multiple fields.
pub(crate) fn destination_return_paths(
    tcx: TyCtxt<'_>,
    caller: DefId,
    destination: Option<Local>,
) -> Vec<VariantFieldPath> {
    let Some(destination) = destination else {
        return Vec::new();
    };
    let mut returns = Vec::new();
    let body = tcx.optimized_mir(caller);
    let addresses =
        std::cell::LazyCell::new(|| view_derived_locals(tcx, caller, body, destination));
    // A temporary may have the return type but only control a branch.
    // Follow value flow to _0, including copies across out-of-order blocks.
    // Each entry is a local that holds the view and where it is stored in it.
    let mut views = vec![(destination, Vec::new())];
    let mut next = 0;
    while let Some((local, path)) = views.get(next).cloned() {
        next += 1;
        if local == rustc_middle::mir::RETURN_PLACE {
            returns.push(path);
            continue;
        }
        let mut enqueue = |view| {
            if !views.contains(&view) {
                views.push(view);
            }
        };
        for block in body.basic_blocks.iter() {
            let term = &block.rapx_terminator().kind;
            for statement in &block.statements {
                let StatementKind::Assign(assign) = &statement.kind else {
                    continue;
                };
                let (target, rvalue) = assign.as_ref();
                for stored in view_paths_in_rvalue(rvalue, local, &path) {
                    let mut target_path = field_path(target);
                    target_path.extend(stored);
                    enqueue((target.local, target_path));
                }
            }
            // Conservatively allow calls to forward views through pointers
            // and aggregates. A scalar observation cannot carry the borrow.
            if let TerminatorKind::Call {
                destination: out,
                func,
                args,
                ..
            } = term
                && terminator_uses_any_local(term, |used| used == local)
                && !out.ty(&body.local_decls, tcx).ty.is_primitive()
            {
                // A load through a derived address returns the pointee, not
                // this borrow. Reading a slot containing the borrow can still
                // forward it, so require an actual address derivation.
                if let Some(source) = crate::util::mir_utils::dep_callee_def_id(func)
                    .and_then(|id| call_read::read_source_arg(tcx, id))
                    && args
                        .get(source)
                        .and_then(|arg| operand_mir_place(&arg.node))
                        .and_then(|p| p.as_local())
                        == Some(local)
                    && addresses.contains(&local)
                {
                    continue;
                }
                enqueue((out.local, field_path(out)));
            }
        }
    }
    returns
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
/// Collect every occurrence, including repeated operands of a tuple.
fn view_paths_in_rvalue(
    rvalue: &Rvalue<'_>,
    local: Local,
    path: &[(VariantIdx, FieldIdx)],
) -> Vec<VariantFieldPath> {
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
            return operands
                .iter_enumerated()
                .filter_map(|(field, operand)| {
                    let stored = operand_mir_place(operand).and_then(loaded)?;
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
                .collect();
        }
        // A cast yields a pointer, or other fields after a transmute.
        Rvalue::Cast(_, operand, _) => operand_mir_place(operand)
            .and_then(loaded)
            .map(|_| Vec::new()),
        Rvalue::Use(operand, ..) => operand_mir_place(operand).and_then(loaded),
        Rvalue::CopyForDeref(place) => loaded(place),
        _ => None,
    }
    .into_iter()
    .collect()
}
