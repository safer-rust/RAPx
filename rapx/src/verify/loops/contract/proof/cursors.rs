//! Locate slice cursors and restrict the writes permitted by cursor induction.

use rustc_middle::mir::{
    BasicBlock, Body, Local, Location, Place, ProjectionElem, Rvalue, StatementKind,
    TerminatorKind,
    visit::{MutatingUseContext, PlaceContext, Visitor},
};

use crate::{
    analysis::dataflow::mir_effects::{
        call_preserves_storage_on_return, call_writes_only_receiver_on_return,
    },
    compat::{FxHashMap, FxHashSet, MirTerminatorExt as _},
    def_ids::{
        lang_api::{self, LangItem},
        type_ids,
    },
    util::mir_utils,
    vm::SliceCursor,
};
use rustc_middle::ty::{Ty, TyCtxt, TyKind};

use super::super::LocalUse;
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
        // Finishing an owning cursor can drop its remaining elements and
        // deallocate the Vec buffer. The slice exit summary models neither.
        if body.local_decls[self.cursor.local]
            .ty
            .ty_adt_def()
            .is_some_and(|adt| type_ids::is_std_vec_into_iter(adt.did()))
        {
            return None;
        }
        let mut havoc = self.locals.clone();
        havoc.insert(self.cursor.local);
        checked_exit_havoc(body, &self.blocks, havoc, &|_| false)
    }
}

pub(super) fn checked_exit_havoc<'tcx>(
    body: &Body<'tcx>,
    blocks: &FxHashSet<usize>,
    havoc: FxHashSet<Local>,
    no_drop: &dyn Fn(Ty<'tcx>) -> bool,
) -> Option<Vec<Local>> {
    let mut check = OutsideAccess {
        body,
        havoc: &havoc,
        no_drop,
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
    no_drop: &'a dyn Fn(Ty<'tcx>) -> bool,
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
                matches!(context, PlaceContext::MutatingUse(MutatingUseContext::Drop))
                    && (scalar || (self.no_drop)(self.body.local_decls[local].ty));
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
                        args,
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
                            let Some(receiver) = private_numeric_receiver(
                                self.graph.tcx(),
                                body,
                                block,
                                args,
                                destination.local,
                            )
                            .filter(|_| {
                                call_writes_only_receiver_on_return(
                                    self.graph.tcx(),
                                    self.graph.def_id(),
                                    func,
                                )
                            }) else {
                                log::debug!(
                                    "cannot isolate cursor loop call writes at {block:?}: {func:?}"
                                );
                                return None;
                            };
                            entry.locals.insert(receiver);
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

pub(super) fn numeric_struct_fields<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
) -> Option<Vec<Ty<'tcx>>> {
    let TyKind::Adt(adt, args) = ty.kind() else {
        return None;
    };
    if !adt.is_struct() {
        return None;
    }
    adt.non_enum_variant()
        .fields
        .iter()
        .map(|field| {
            let field = mir_utils::field_ty(tcx, field, args);
            scalar_value(field).then_some(field)
        })
        .collect()
}

fn private_numeric_receiver<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    block: BasicBlock,
    args: &[crate::compat::Spanned<rustc_middle::mir::Operand<'tcx>>],
    destination: Local,
) -> Option<Local> {
    let [argument, rest @ ..] = args else {
        return None;
    };
    if !scalar_value(body.local_decls[destination].ty)
        || !rest
            .iter()
            .all(|arg| scalar_value(arg.node.ty(&body.local_decls, tcx)))
    {
        return None;
    }
    let reference = argument.node.place()?.as_local()?;
    let (borrow, receiver) = body.basic_blocks[block]
        .statements
        .iter()
        .enumerate()
        .find_map(|(index, stmt)| {
            let StatementKind::Assign(assign) = &stmt.kind else {
                return None;
            };
            let Rvalue::Ref(_, rustc_middle::mir::BorrowKind::Mut { .. }, place) = &assign.1 else {
                return None;
            };
            (assign.0.as_local() == Some(reference)).then_some((index, place.as_local()?))
        })?;
    if receiver.as_usize() <= body.arg_count || receiver == rustc_middle::mir::RETURN_PLACE {
        return None;
    }
    let ty = body.local_decls[receiver].ty;
    if ty.needs_drop(
        tcx,
        crate::compat::typing_env_post_analysis(tcx, body.source.def_id()),
    ) {
        return None;
    }
    numeric_struct_fields(tcx, ty)?;

    let locals = [reference].into_iter().collect();
    let mut uses = LocalUse {
        locals: &locals,
        found: false,
    };
    for (other, data) in body.basic_blocks.iter_enumerated() {
        for (statement_index, statement) in data.statements.iter().enumerate() {
            if other == block && statement_index == borrow {
                continue;
            }
            match &statement.kind {
                StatementKind::Assign(assign)
                    if matches!(&assign.1, Rvalue::Ref(_, _, place) | Rvalue::RawPtr(_, place)
                        if place.local == receiver) =>
                {
                    return None;
                }
                StatementKind::StorageLive(_) | StatementKind::StorageDead(_) => continue,
                _ => uses.visit_statement(
                    statement,
                    Location {
                        block: other,
                        statement_index,
                    },
                ),
            }
        }
        if other != block {
            uses.visit_terminator(
                data.rapx_terminator(),
                Location {
                    block: other,
                    statement_index: data.statements.len(),
                },
            );
        }
    }
    (!uses.found).then_some(receiver)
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
