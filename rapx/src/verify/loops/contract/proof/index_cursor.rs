//! Static eligibility and write frame for index based loop induction.

use crate::contract::MirBase as _;
use rustc_middle::mir::{
    BasicBlock, Local, Location, Operand, Place, ProjectionElem, Rvalue, StatementKind,
    TerminatorKind,
    visit::{PlaceContext, Visitor},
};

use crate::analysis::dataflow::mir_effects::{
    InitializedWriteLocation, call_preserves_storage_on_return, initialized_write_location,
};
use crate::compat::{FxHashMap, FxHashSet, MirTerminatorExt as _};
use crate::contract::{ContractExpr, Property, PropertyArg, PropertyKind};
use crate::def_ids::{
    lang_api::{self, LangItem},
    other_api,
};

use super::super::{LoopRegion, maybe_uninit_scalar, scalar_value, stable_buffer_bindings};
use super::LoopVerifier;
use super::cursors::checked_exit_havoc;
use super::range::RangeIterator;

/// Keep loop-carried memory outside the initialized buffers and private iterator fixed.
/// Pointer temporaries are accepted only when all their definitions trace to
/// an allowed root and each use follows a definition in this iteration.
/// Scalar locals are havocked separately; calls use ordinary MIR effect checks.
fn loop_memory_frame<'tcx>(
    graph: &super::super::PathGraph<'tcx>,
    region: &LoopRegion,
    buffers: &FxHashSet<Local>,
    private_iterator: Option<Local>,
) -> bool {
    let body = graph.cfg.body();
    let tcx = graph.tcx();
    let roots: Vec<_> = buffers.iter().copied().collect();
    if !stable_buffer_bindings(body, &roots) {
        log::debug!("loop frame: unstable buffers {roots:?}");
        return false;
    }
    let pointer_local = |local: Local| {
        let ty = body.local_decls[local].ty;
        ty.is_ref() || ty.is_raw_ptr()
    };
    let mut definitions = FxHashMap::<Local, Vec<&Rvalue<'tcx>>>::default();
    let mut call_results = FxHashSet::default();
    let mut definition_sites = FxHashMap::<Local, Vec<Location>>::default();
    for (block, data) in body.basic_blocks.iter_enumerated() {
        for (statement_index, statement) in data.statements.iter().enumerate() {
            if let StatementKind::Assign(assign) = &statement.kind
                && let Some(local) = assign.0.as_local()
                && pointer_local(local)
            {
                definitions.entry(local).or_default().push(&assign.1);
                definition_sites.entry(local).or_default().push(Location {
                    block,
                    statement_index,
                });
            }
        }
        if let TerminatorKind::Call { destination, .. } = &data.rapx_terminator().kind
            && let Some(local) = destination.as_local()
            && pointer_local(local)
        {
            call_results.insert(local);
            definition_sites.entry(local).or_default().push(Location {
                block,
                statement_index: data.statements.len(),
            });
        }
    }
    let mut aliases = buffers.clone();
    if let Some(iterator) = private_iterator {
        aliases.insert(iterator);
    }
    let source = |place: &Place<'tcx>, aliases: &FxHashSet<Local>| {
        aliases.contains(&place.local)
            && (matches!(
                place.projection.first(),
                Some(ProjectionElem::Deref | ProjectionElem::Index(_))
            ) || private_iterator == Some(place.local) && place.projection.is_empty())
    };
    loop {
        let mut changed = false;
        for (&local, values) in &definitions {
            if aliases.contains(&local) || call_results.contains(&local) || values.is_empty() {
                continue;
            }
            let from_buffer = |value: &Rvalue<'tcx>| match value {
                Rvalue::Ref(_, _, place) | Rvalue::RawPtr(_, place) => source(place, &aliases),
                Rvalue::Use(Operand::Copy(place) | Operand::Move(place), ..) => place
                    .as_local()
                    .is_some_and(|local| aliases.contains(&local)),
                Rvalue::Cast(_, operand, _) => operand
                    .place()
                    .and_then(|place| place.as_local())
                    .is_some_and(|local| aliases.contains(&local)),
                _ => false,
            };
            if values.iter().all(|value| from_buffer(value)) {
                changed |= aliases.insert(local);
            }
        }
        if !changed {
            break;
        }
    }

    for &index in &region.blocks {
        let block = BasicBlock::from_usize(index);
        let data = &body.basic_blocks[block];
        if data.is_cleanup {
            log::debug!("loop frame: cleanup in {block:?}");
            return false;
        }
        for statement in &data.statements {
            match &statement.kind {
                StatementKind::Assign(assign) => {
                    let place = &assign.0;
                    if place.as_local().is_some_and(|local| {
                        let ty = body.local_decls[local].ty;
                        scalar_value(ty) || aliases.contains(&local)
                    }) {
                        continue;
                    }
                    if !source(place, &aliases) {
                        log::debug!("loop frame: unsupported write {place:?} in {block:?}");
                        return false;
                    }
                }
                StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::Nop => {}
                _ => {
                    log::debug!("loop frame: unsupported statement in {block:?}");
                    return false;
                }
            }
        }
        match &data.rapx_terminator().kind {
            TerminatorKind::Goto { .. }
            | TerminatorKind::SwitchInt { .. }
            | TerminatorKind::Assert { .. } => {}
            TerminatorKind::Call {
                func, destination, ..
            } if call_preserves_storage_on_return(tcx, graph.def_id(), func)
                && destination
                    .as_local()
                    .is_some_and(|local| scalar_value(body.local_decls[local].ty)) => {}
            TerminatorKind::Call {
                func, destination, ..
            } if func
                .const_fn_def()
                .is_some_and(|(callee, _)| other_api::is_maybe_uninit_constructor(tcx, callee))
                && destination.as_local().is_some_and(|local| {
                    maybe_uninit_scalar(body.local_decls[local].ty).is_some()
                }) => {}
            TerminatorKind::Call { func, args, .. }
                if private_iterator.is_some()
                    && block == BasicBlock::from_usize(region.header)
                    && func.const_fn_def().is_some_and(|(callee, _)| {
                        lang_api::matches(tcx, callee, LangItem::IteratorNext)
                    })
                    && matches!(&args[..], [receiver] if receiver.node.place()
                        .and_then(|place| place.as_local())
                        .is_some_and(|local| aliases.contains(&local))) => {}
            TerminatorKind::Call { func, args, .. }
                if initialized_write_location(tcx, graph.def_id(), body, func, args)
                    .and_then(|location| {
                        let index = match location {
                            InitializedWriteLocation::ReturnedRef => 0,
                            InitializedWriteLocation::PointerArg(index) => index,
                        };
                        args.get(index)?.node.place()?.as_local()
                    })
                    .is_some_and(|local| aliases.contains(&local)) => {}
            _ => {
                log::debug!("loop frame: unsupported terminator in {block:?}");
                return false;
            }
        }
    }
    struct PointerUses<'a> {
        tracked: &'a FxHashSet<Local>,
        sites: Vec<(Local, Location)>,
    }
    impl<'tcx> Visitor<'tcx> for PointerUses<'_> {
        fn visit_place(&mut self, place: &Place<'tcx>, context: PlaceContext, location: Location) {
            if self.tracked.contains(&place.local)
                && context.is_use()
                && (!context.is_mutating_use() || !place.projection.is_empty())
            {
                self.sites.push((place.local, location));
            }
            self.super_place(place, context, location);
        }
    }
    let tracked = aliases
        .iter()
        .copied()
        .filter(|local| !buffers.contains(local) && private_iterator != Some(*local))
        .chain(call_results)
        .collect();
    let mut uses = PointerUses {
        tracked: &tracked,
        sites: Vec::new(),
    };
    for &index in &region.blocks {
        let block = BasicBlock::from_usize(index);
        uses.visit_basic_block_data(block, &body.basic_blocks[block]);
    }
    let dominators = body.basic_blocks.dominators();
    for (local, use_site) in uses.sites {
        if !definition_sites.get(&local).is_some_and(|sites| {
            sites.iter().any(|definition| {
                region.blocks.contains(&definition.block.as_usize())
                    && dominators.dominates(definition.block, use_site.block)
                    && (definition.block != use_site.block
                        || definition.statement_index < use_site.statement_index)
            })
        }) {
            log::debug!("loop frame: loop-carried alias {local:?} at {use_site:?}");
            return false;
        }
    }
    true
}

/// A scalar index has no iterator layout to recognize. Its invariant names
/// the cursor; ordinary VM replay must establish every step and write.
pub(super) struct ScalarCursor {
    pub(super) locals: Vec<Local>,
    pub(super) blocks: FxHashSet<usize>,
    buffers: Vec<Local>,
}

pub(super) struct RangeCursor {
    pub(super) iterator: Local,
    pub(super) locals: Vec<Local>,
    pub(super) blocks: FxHashSet<usize>,
    buffers: Vec<Local>,
}

pub(super) struct IndexExitFrame {
    pub(super) havoc: Vec<Local>,
    pub(super) buffers: Vec<Local>,
    pub(super) range_start: Option<Local>,
}

fn exit_frame(
    body: &rustc_middle::mir::Body<'_>,
    blocks: &FxHashSet<usize>,
    locals: &[Local],
    buffers: &[Local],
    range_start: Option<Local>,
) -> Option<IndexExitFrame> {
    let mut writes: FxHashSet<_> = locals.iter().copied().collect();
    for &block in blocks {
        let data = &body.basic_blocks[BasicBlock::from_usize(block)];
        for statement in &data.statements {
            if let StatementKind::Assign(assign) = &statement.kind
                && let Some(local) = assign.0.as_local()
            {
                writes.insert(local);
            }
        }
        if let TerminatorKind::Call { destination, .. } = &data.rapx_terminator().kind
            && let Some(local) = destination.as_local()
        {
            writes.insert(local);
        }
    }
    writes.retain(|local| !buffers.contains(local) && Some(*local) != range_start);
    let havoc = checked_exit_havoc(body, blocks, writes, &|ty| ty.is_ref() || ty.is_raw_ptr())?;
    if let Some(iterator) = range_start {
        // Only `start` is replayed. The Range value itself must not be read
        // after the loop; dropping Range<usize> has no observable effect.
        checked_exit_havoc(body, blocks, [iterator].into_iter().collect(), &|_| true)?;
    }
    Some(IndexExitFrame {
        havoc,
        buffers: buffers.to_vec(),
        range_start,
    })
}

impl ScalarCursor {
    pub(super) fn exit_frame(&self, body: &rustc_middle::mir::Body<'_>) -> Option<IndexExitFrame> {
        exit_frame(body, &self.blocks, &self.locals, &self.buffers, None)
    }
}

impl RangeCursor {
    pub(super) fn exit_frame(&self, body: &rustc_middle::mir::Body<'_>) -> Option<IndexExitFrame> {
        exit_frame(
            body,
            &self.blocks,
            &self.locals,
            &self.buffers,
            Some(self.iterator),
        )
    }
}

impl<'tcx> LoopVerifier<'_, 'tcx> {
    pub(super) fn scalar_cursor(
        &self,
        header: BasicBlock,
        facts: &[&Property<'tcx>],
    ) -> Option<ScalarCursor> {
        let body = self.graph.cfg.body();
        let mut index = None;
        for fact in facts
            .iter()
            .filter(|fact| fact.kind() == Some(PropertyKind::Init))
        {
            let [_, _, PropertyArg::Expr(ContractExpr::Place(prefix))] = fact.args() else {
                return None;
            };
            if !prefix.projections.is_empty() {
                return None;
            }
            let local = prefix.base.to_local();
            if body.local_decls[local].ty != self.graph.tcx().types.usize
                || index
                    .replace(local)
                    .is_some_and(|previous| previous != local)
            {
                return None;
            }
        }
        let local = index?;
        let region = LoopRegion::new(self.graph, header)?;
        let buffers: FxHashSet<_> = facts
            .iter()
            .filter(|fact| fact.kind() == Some(PropertyKind::Init))
            .filter_map(|fact| {
                let PropertyArg::Expr(ContractExpr::Place(place)) = fact.args().first()? else {
                    return None;
                };
                Some(place.base.to_local())
            })
            .collect();
        if !loop_memory_frame(self.graph, &region, &buffers, None) {
            return None;
        }
        let locals = super::super::slice_bounds::loop_scalar_writes(self.graph, &region)?;
        if !locals.contains(&local) {
            return None;
        }
        Some(ScalarCursor {
            locals,
            blocks: region.blocks,
            buffers: buffers.into_iter().collect(),
        })
    }

    pub(super) fn range_cursor(
        &self,
        header: BasicBlock,
        facts: &[&Property<'tcx>],
    ) -> Option<RangeCursor> {
        let range = RangeIterator::recognize(self.graph, header)?;
        let mut has_init = false;
        let mut buffers = FxHashSet::default();
        for fact in facts
            .iter()
            .filter(|fact| fact.kind() == Some(PropertyKind::Init))
        {
            let [
                PropertyArg::Expr(ContractExpr::Place(buffer)),
                _,
                PropertyArg::Expr(ContractExpr::Place(prefix)),
            ] = fact.args()
            else {
                return None;
            };
            if !buffer.projections.is_empty()
                || prefix.base.to_local() != range.local
                || prefix.plain_field_path().as_deref() != Some(&[0])
            {
                return None;
            }
            buffers.insert(buffer.base.to_local());
            has_init = true;
        }
        if !has_init {
            return None;
        }
        let region = LoopRegion::new(self.graph, header)?;
        if !loop_memory_frame(self.graph, &region, &buffers, Some(range.local)) {
            return None;
        }
        let locals = super::super::slice_bounds::loop_scalar_writes(self.graph, &region)?;
        Some(RangeCursor {
            iterator: range.local,
            locals,
            blocks: region.blocks,
            buffers: buffers.into_iter().collect(),
        })
    }
}
