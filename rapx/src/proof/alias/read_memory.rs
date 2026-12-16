//! Prove that the source of a pointer read is abandoned after the read.

use crate::compat::{FxHashMap, FxHashSet, MirTerminatorExt as _};
use crate::def_ids::lang_api::{self, LangItem};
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
