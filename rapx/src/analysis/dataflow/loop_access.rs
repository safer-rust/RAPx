//! Compute scalar and buffer accesses over a selected set of MIR blocks.
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::{
    analysis::dataflow::mir_effects::returns_slice_metadata,
    compat::{FxHashSet, MirTerminatorExt as _},
    def_ids::{other_api, type_ids},
};
use rustc_middle::{
    mir::{
        BasicBlock, Body, BorrowKind, Local, Location, Operand, Place, ProjectionElem, RawPtrKind,
        Rvalue, Statement, StatementKind, TerminatorKind, UnOp, UnwindAction,
        visit::{PlaceContext, Visitor},
    },
    ty::{Mutability, Ty, TyCtxt, TyKind},
};
pub(crate) fn maybe_uninit_scalar(ty: Ty<'_>) -> Option<Ty<'_>> {
    let TyKind::Adt(def, args) = ty.kind() else {
        return None;
    };
    if !type_ids::is_maybe_uninit_type(def.did()) {
        return None;
    }
    args.first()
        .and_then(|arg| arg.as_type())
        .filter(|ty| ty.is_integral() || ty.is_bool())
}

pub(crate) fn buffer_element<'tcx>(body: &Body<'tcx>, local: Local) -> Option<Ty<'tcx>> {
    if !(1..=body.arg_count).contains(&local.as_usize()) {
        return None;
    }
    let TyKind::Ref(_, inner, Mutability::Mut) = body.local_decls[local].ty.kind() else {
        return None;
    };
    let (TyKind::Array(elem, _) | TyKind::Slice(elem)) = inner.kind_ref() else {
        return None;
    };
    maybe_uninit_scalar(*elem)
}

pub(crate) fn scalar_value(ty: Ty<'_>) -> bool {
    ty.is_integral()
        || ty.is_bool()
        || matches!(ty.kind(), TyKind::Tuple(fields) if fields.iter().all(scalar_value))
}

/// Every iteration can observe a reference created on another path.
/// Restrict the projection to direct tuple fields. A raw address or a
/// borrow of the entire scalar still requires ordinary memory replay.
pub(crate) fn exposed_scalar_fields<'tcx>(body: &Body<'tcx>) -> Option<Vec<Place<'tcx>>> {
    let mut fields = Vec::new();
    for data in body.basic_blocks.iter() {
        for statement in &data.statements {
            let StatementKind::Assign(assign) = &statement.kind else {
                continue;
            };
            let (Rvalue::Ref(_, _, place) | Rvalue::RawPtr(_, place)) = &assign.1 else {
                continue;
            };
            if !scalar_value(body.local_decls[place.local].ty) {
                continue;
            }
            if matches!(&assign.1, Rvalue::RawPtr(..))
                || place.projection.is_empty()
                || !scalar_place(body, place)
            {
                return None;
            }
            if !fields.contains(place) {
                fields.push(*place);
            }
        }
    }
    Some(fields)
}

/// Track direct writes only. No storage in the footprint may be addressed,
/// even outside the loop, because the VM must replace every observable value.
pub(crate) fn footprint_with_reads<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    blocks: &FxHashSet<usize>,
    memory: bool,
    reads: &FxHashSet<Location>,
    ignored: &FxHashSet<Location>,
) -> Option<(Vec<Local>, Vec<Local>)> {
    let access = scalar_access(
        tcx,
        body,
        blocks.iter().copied(),
        None,
        memory,
        &[],
        reads,
        ignored,
    )?;
    let writes = access.writes;
    let scratch: FxHashSet<_> = writes
        .iter()
        .copied()
        .filter(|&local| !scalar_value(body.local_decls[local].ty))
        .collect();
    // Wrapper temporaries may carry arbitrary payloads. Only omit them
    // from havoc when they never occur outside the summarized loop.
    if !scratch.is_empty() {
        let mut uses = LocalUse {
            locals: &scratch,
            found: false,
        };
        for (block, data) in body.basic_blocks.iter_enumerated() {
            if !blocks.contains(&block.as_usize()) {
                uses.visit_basic_block_data(block, data);
            }
        }
        if uses.found {
            return None;
        }
    }
    for block in body.basic_blocks.iter() {
        for statement in &block.statements {
            if let StatementKind::Assign(assign) = &statement.kind
                && let Rvalue::Ref(_, _, place) | Rvalue::RawPtr(_, place) = &assign.1
                && writes.contains(&place.local)
            {
                return None;
            }
        }
    }
    let mut writes: Vec<_> = writes
        .into_iter()
        .filter(|local| !scratch.contains(local))
        .collect();
    let mut buffers: Vec<_> = access.buffers.into_iter().collect();
    writes.sort();
    buffers.sort();
    Some((writes, buffers))
}

pub(crate) struct LocalUse<'a> {
    pub(crate) locals: &'a FxHashSet<Local>,
    pub(crate) found: bool,
}

impl<'tcx> Visitor<'tcx> for LocalUse<'_> {
    fn visit_local(&mut self, local: Local, _: PlaceContext, _: Location) {
        self.found |= self.locals.contains(&local);
    }
}

pub(crate) fn checkpoint_operands<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    args: &[Operand<'tcx>],
    buffers: &[Local],
    borrows: &FxHashSet<Local>,
) -> bool {
    args.iter().all(|arg| match arg {
        Operand::Copy(place) | Operand::Move(place) => {
            scalar_place(body, place)
                || place
                    .as_local()
                    .is_some_and(|local| buffers.contains(&local) || borrows.contains(&local))
        }
        Operand::Constant(_) => scalar_value(arg.ty(&body.local_decls, tcx)),
        _ => false,
    })
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn scalar_access<'a, 'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &'a Body<'tcx>,
    blocks: impl IntoIterator<Item = usize>,
    stop_before: Option<(BasicBlock, usize)>,
    memory: bool,
    entry_buffers: &[Local],
    modeled_reads: &FxHashSet<Location>,
    ignored: &FxHashSet<Location>,
) -> Option<ScalarAccess<'a, 'tcx>> {
    let mut access = ScalarAccess {
        body,
        writes: FxHashSet::default(),
        buffers: FxHashSet::default(),
        metadata_temps: FxHashSet::default(),
        borrows: FxHashSet::default(),
        proof_read_temps: FxHashSet::default(),
        memory,
        unsupported: false,
    };
    for &location in modeled_reads {
        let data = &body.basic_blocks[location.block];
        if let Some(statement) = data.statements.get(location.statement_index) {
            if let StatementKind::Assign(assign) = &statement.kind
                && let Some(local) = assign.0.as_local()
                && body.local_decls[local].ty.is_ref()
            {
                access.proof_read_temps.insert(local);
            }
        } else if let TerminatorKind::Call { destination, .. } = &data.rapx_terminator().kind
            && let Some(local) = destination.as_local()
        {
            access.proof_read_temps.insert(local);
        }
    }
    for block in blocks {
        let block = BasicBlock::from(block);
        let data = &body.basic_blocks[block];
        if data.is_cleanup {
            return None;
        }
        let stop = stop_before.filter(|&(target, _)| block == target);
        let statement_end = stop.map_or(data.statements.len(), |(_, index)| index);
        let mut statements = data
            .statements
            .get(..statement_end)?
            .iter()
            .enumerate()
            .peekable();
        while let Some((index, statement)) = statements.next() {
            if ignored.contains(&Location {
                block,
                statement_index: index,
            }) {
                continue;
            }
            if memory
                && let Some((_, next)) = statements.peek()
                && let Some((_, pointer, length)) = slice_metadata_read(body, statement, next)
            {
                access.writes.extend([pointer, length]);
                access.metadata_temps.insert(pointer);
                statements.next();
                continue;
            }
            match &statement.kind {
                StatementKind::Assign(assign) => {
                    let location = Location {
                        block,
                        statement_index: index,
                    };
                    let place = &assign.0;
                    if modeled_reads.contains(&location) {
                        access.writes.insert(place.local);
                        continue;
                    }
                    // A shared borrow formed in the checkpoint block is
                    // definite on every path to this call.
                    if (stop.is_some() || stop_before.is_none())
                        && let Some(local) = place.as_local()
                        && let Rvalue::Ref(_, BorrowKind::Shared, referent) = &assign.1
                        && entry_buffers.contains(&referent.local)
                        && matches!(
                            &referent.projection[..],
                            [ProjectionElem::Deref]
                                | [
                                    ProjectionElem::Deref,
                                    ProjectionElem::Index(_) | ProjectionElem::ConstantIndex { .. }
                                ]
                        )
                        && (stop.is_some() || referent.projection.len() == 1)
                    {
                        access.borrows.insert(local);
                    } else if memory
                        && matches!(
                            &place.projection[..],
                            [
                                ProjectionElem::Deref,
                                ProjectionElem::Index(_) | ProjectionElem::ConstantIndex { .. }
                            ]
                        )
                        && buffer_element(body, place.local).is_some()
                    {
                        // Indexed writes stay within the referenced buffer on
                        // normal paths. Keep its entire backing storage in the footprint.
                        access.buffers.insert(place.local);
                        access.visit_rvalue(&assign.1, location);
                    } else {
                        access.writes.insert(place.local);
                        access.visit_statement(statement, location);
                    }
                }
                StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                    // A reference-valued call result may have storage reserved
                    // before its call. The checkpoint never reads that result.
                    if access.proof_read_temps.contains(local)
                        || entry_buffers.is_empty()
                        || !body.local_decls[*local].ty.is_ref()
                    {
                        access.writes.insert(*local);
                    }
                }
                StatementKind::Nop => {}
                _ => return None,
            }
        }
        if stop.is_some() {
            continue;
        }
        let terminator = data.rapx_terminator();
        if ignored.contains(&Location {
            block,
            statement_index: data.statements.len(),
        }) {
            continue;
        }
        if modeled_reads.contains(&Location {
            block,
            statement_index: data.statements.len(),
        }) {
            if let TerminatorKind::Call { destination, .. } = &terminator.kind {
                access.writes.insert(destination.local);
            }
            continue;
        }
        match &terminator.kind {
            TerminatorKind::Goto { .. } | TerminatorKind::SwitchInt { .. } => {}
            TerminatorKind::Assert { unwind, .. }
                if !matches!(unwind, UnwindAction::Cleanup(_)) => {}
            TerminatorKind::Call {
                func,
                args,
                destination,
                target: Some(_),
                unwind,
                ..
            } if stop_before.is_none()
                && !entry_buffers.is_empty()
                && !matches!(unwind, UnwindAction::Cleanup(_))
                && matches!(&args[..], [arg] if arg.node.place()
                        .and_then(|place| place.as_local())
                        .is_some_and(|local| entry_buffers.contains(&local) || access.borrows.contains(&local)))
                && func
                    .const_fn_def()
                    .is_some_and(|(id, _)| returns_slice_metadata(tcx, id)) =>
            {
                access.writes.insert(destination.local);
                continue;
            }
            TerminatorKind::Call {
                func,
                destination,
                target: Some(_),
                unwind,
                ..
            } if !matches!(unwind, UnwindAction::Cleanup(_))
                && func.const_fn_def().is_some_and(|(id, _)| {
                    (id.is_local()
                        && tcx.is_mir_available(id)
                        && is_empty_unit_body(tcx.optimized_mir(id)))
                        || (memory && other_api::is_maybe_uninit_constructor(tcx, id))
                }) =>
            {
                access.writes.insert(destination.local);
            }
            _ => return None,
        }
        access.visit_terminator(
            terminator,
            Location {
                block,
                statement_index: data.statements.len(),
            },
        );
    }
    if access.unsupported
        || access
            .writes
            .iter()
            .any(|&local| !access.supports_local(local))
    {
        return None;
    }
    Some(access)
}

/// MIR obtains a slice's length by taking a fake raw borrow and immediately
/// extracting its metadata. This pair neither reads nor writes the elements.
pub(crate) fn slice_metadata_read<'tcx>(
    body: &Body<'tcx>,
    borrow: &Statement<'tcx>,
    metadata: &Statement<'tcx>,
) -> Option<(Local, Local, Local)> {
    let StatementKind::Assign(borrow) = &borrow.kind else {
        return None;
    };
    let Rvalue::RawPtr(RawPtrKind::FakeForPtrMetadata, buffer) = &borrow.1 else {
        return None;
    };
    if !matches!(&buffer.projection[..], [ProjectionElem::Deref])
        || buffer_element(body, buffer.local).is_none()
    {
        return None;
    }
    let pointer = borrow.0.as_local()?;
    let StatementKind::Assign(metadata) = &metadata.kind else {
        return None;
    };
    let Rvalue::UnaryOp(UnOp::PtrMetadata, Operand::Move(source) | Operand::Copy(source)) =
        &metadata.1
    else {
        return None;
    };
    let length = metadata.0.as_local()?;
    (source.as_local() == Some(pointer) && body.local_decls[length].ty.is_integral()).then_some((
        buffer.local,
        pointer,
        length,
    ))
}

/// Calls traversed by a scalar prefix or skipped by an exit summary must have
/// no effects. An empty unit body can still initialize its return slot.
fn is_empty_unit_body(body: &Body<'_>) -> bool {
    if body.basic_blocks.len() != 1 {
        return false;
    }
    let block = &body.basic_blocks[BasicBlock::from(0_usize)];
    body.local_decls[Local::from_usize(0)].ty.is_unit()
        && matches!(block.rapx_terminator().kind, TerminatorKind::Return)
        && block.statements.iter().all(|stmt| {
            matches!(&stmt.kind, StatementKind::Assign(assign)
                if assign.0.as_local() == Some(Local::from_usize(0))
                    && matches!(&assign.1, Rvalue::Use(Operand::Constant(value), ..) if value.const_.ty().is_unit()))
        })
}

pub(crate) struct ScalarAccess<'a, 'tcx> {
    body: &'a Body<'tcx>,
    pub(crate) writes: FxHashSet<Local>,
    pub(crate) buffers: FxHashSet<Local>,
    metadata_temps: FxHashSet<Local>,
    pub(crate) borrows: FxHashSet<Local>,
    proof_read_temps: FxHashSet<Local>,
    memory: bool,
    unsupported: bool,
}

impl<'tcx> Visitor<'tcx> for ScalarAccess<'_, 'tcx> {
    fn visit_place(&mut self, place: &Place<'tcx>, _: PlaceContext, _: Location) {
        self.unsupported |= !scalar_place(self.body, place)
            && !(self.memory
                && place.projection.is_empty()
                && maybe_uninit_scalar(self.body.local_decls[place.local].ty).is_some());
    }
}

impl ScalarAccess<'_, '_> {
    pub(crate) fn buffer_writes_within(&self, buffers: &[Local]) -> bool {
        self.buffers.iter().all(|local| buffers.contains(local))
    }

    fn supports_local(&self, local: Local) -> bool {
        let ty = self.body.local_decls[local].ty;
        scalar_value(ty)
            || self.metadata_temps.contains(&local)
            || self.proof_read_temps.contains(&local)
            || (self.memory && maybe_uninit_scalar(ty).is_some())
    }
}

pub(crate) fn scalar_place<'tcx>(body: &Body<'tcx>, place: &Place<'tcx>) -> bool {
    scalar_value(body.local_decls[place.local].ty)
        && place
            .projection
            .iter()
            .all(|elem| matches!(elem, ProjectionElem::Field(..)))
}
