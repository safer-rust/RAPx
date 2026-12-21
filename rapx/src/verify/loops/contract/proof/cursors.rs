//! Locate slice cursors and restrict the writes permitted by cursor induction.

use rustc_middle::mir::{
    BasicBlock, Body, Local, Location, Place, ProjectionElem, Rvalue, StatementKind,
    TerminatorKind,
    visit::{MutatingUseContext, PlaceContext, Visitor},
};

use crate::{
    analysis::dataflow::mir_effects::call_preserves_storage_on_return,
    compat::{FxHashMap, FxHashSet, MirTerminatorExt as _},
    def_ids::lang_api::{self, LangItem},
    vm::SliceCursor,
};

use super::{LoopRegion, LoopVerifier, scalar_value};

pub(super) struct CursorLoop {
    pub(super) cursor: SliceCursor,
    pub(super) blocks: FxHashSet<usize>,
    pub(super) locals: FxHashSet<Local>,
}

impl CursorLoop {
    /// A summary must not drop aggregates observed outside the loop or retain
    /// aliases to locals whose storage it havocs.
    pub(super) fn exit_havoc(&self, body: &Body<'_>) -> Option<Vec<Local>> {
        let mut havoc = self.locals.clone();
        havoc.insert(self.cursor.local);
        checked_exit_havoc(body, &self.blocks, havoc)
    }
}

pub(super) fn checked_exit_havoc(
    body: &Body<'_>,
    blocks: &FxHashSet<usize>,
    havoc: FxHashSet<Local>,
) -> Option<Vec<Local>> {
    let mut check = OutsideAccess {
        body,
        havoc: &havoc,
        observed: false,
    };
    for (block, data) in body.basic_blocks.iter_enumerated() {
        if !blocks.contains(&block.as_usize()) {
            check.visit_basic_block_data(block, data);
        }
    }
    if check.observed {
        return None;
    }
    let mut havoc: Vec<_> = havoc.into_iter().collect();
    havoc.sort_unstable();
    Some(havoc)
}

struct OutsideAccess<'a, 'tcx> {
    body: &'a Body<'tcx>,
    havoc: &'a FxHashSet<Local>,
    observed: bool,
}

impl<'tcx> Visitor<'tcx> for OutsideAccess<'_, 'tcx> {
    fn visit_place(&mut self, place: &Place<'tcx>, context: PlaceContext, location: Location) {
        let overwrites = place.projection.is_empty()
            && matches!(
                context,
                PlaceContext::MutatingUse(MutatingUseContext::Store | MutatingUseContext::Call)
            );
        if !overwrites {
            self.visit_local(place.local, context, location);
        }
    }

    fn visit_local(&mut self, local: Local, context: PlaceContext, _: Location) {
        if self.havoc.contains(&local) && context.is_use() {
            let scalar = scalar_value(self.body.local_decls[local].ty);
            // MIR can retain a generic drop after specialization to a scalar.
            let trivial_drop =
                scalar && matches!(context, PlaceContext::MutatingUse(MutatingUseContext::Drop));
            self.observed |= !trivial_drop && (!scalar || context.may_observe_address());
        }
    }
}

impl<'tcx> LoopVerifier<'_, 'tcx> {
    pub(super) fn slice_cursor_loops(
        &self,
        headers: impl Iterator<Item = BasicBlock>,
    ) -> Option<FxHashMap<BasicBlock, CursorLoop>> {
        let body = self.graph.cfg.body();
        let mut loops = FxHashMap::default();
        for header in headers {
            let data = &body.basic_blocks[header];
            let TerminatorKind::Call {
                func,
                args,
                target: Some(_),
                ..
            } = &data.rapx_terminator().kind
            else {
                return None;
            };
            let (callee, _) = func.const_fn_def()?;
            if !lang_api::matches(self.graph.tcx(), callee, LangItem::IteratorNext) {
                return None;
            }
            let [argument] = &args[..] else {
                return None;
            };
            let local = iterator_borrow(&data.statements, argument.node.place()?.as_local()?)?;
            let cursor = SliceCursor::new(
                self.graph.tcx(),
                self.graph.def_id(),
                local,
                body.local_decls[local].ty,
            )?;
            let region = LoopRegion::new(self.graph, header)?;
            loops.insert(
                header,
                CursorLoop {
                    cursor,
                    blocks: region.blocks,
                    locals: FxHashSet::default(),
                },
            );
        }
        let headers: FxHashMap<_, _> = loops
            .iter()
            .map(|(&header, entry)| (header, entry.cursor.local))
            .collect();
        for (&header, entry) in &mut loops {
            for &block in &entry.blocks {
                let block = BasicBlock::from_usize(block);
                let data = &body.basic_blocks[block];
                if data.is_cleanup {
                    return None;
                }
                for stmt in &data.statements {
                    match &stmt.kind {
                        StatementKind::Assign(assign) => {
                            entry.locals.insert(assign.0.as_local()?);
                        }
                        StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                            entry.locals.insert(*local);
                        }
                        StatementKind::Nop => {}
                        _ => return None,
                    }
                }
                match &data.rapx_terminator().kind {
                    TerminatorKind::Goto { .. }
                    | TerminatorKind::SwitchInt { .. }
                    | TerminatorKind::Assert { .. } => {}
                    TerminatorKind::Call {
                        func,
                        destination,
                        target: Some(_),
                        ..
                    } => {
                        let (callee, _) = func.const_fn_def()?;
                        if lang_api::matches(self.graph.tcx(), callee, LangItem::IteratorNext) {
                            let cursor = *headers.get(&block)?;
                            if block != header {
                                entry.locals.insert(cursor);
                            }
                        } else if !call_preserves_storage_on_return(
                            self.graph.tcx(),
                            self.graph.def_id(),
                            func,
                        ) {
                            log::debug!(
                                "cannot prove cursor loop call preserves storage at {block:?}: {func:?}"
                            );
                            return None;
                        }
                        entry.locals.insert(destination.as_local()?);
                    }
                    _ => return None,
                }
            }
            if entry.locals.contains(&entry.cursor.local) {
                return None;
            }
        }
        Some(loops)
    }
}

fn iterator_borrow(
    statements: &[rustc_middle::mir::Statement<'_>],
    mut local: Local,
) -> Option<Local> {
    for statement in statements.iter().rev() {
        let StatementKind::Assign(assign) = &statement.kind else {
            continue;
        };
        if assign.0.as_local() != Some(local) {
            continue;
        }
        let Rvalue::Ref(_, rustc_middle::mir::BorrowKind::Mut { .. }, place) = &assign.1 else {
            return None;
        };
        match place.projection.as_ref() {
            [] => return Some(place.local),
            [ProjectionElem::Deref] => local = place.local,
            _ => return None,
        }
    }
    None
}
