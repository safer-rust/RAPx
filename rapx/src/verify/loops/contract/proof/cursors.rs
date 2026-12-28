//! Locate slice cursors and restrict the writes permitted by cursor induction.

use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    BasicBlock, Body, Local, Location, Place, ProjectionElem, Rvalue, StatementKind,
    TerminatorKind,
    visit::{MutatingUseContext, PlaceContext, Visitor},
};

use crate::{
    analysis::dataflow::mir_effects::{
        body_writes_only_receiver_on_return, call_preserves_storage_on_return,
        call_writes_only_receiver_on_return, initialized_write_location, instantiated_body,
    },
    compat::{FxHashMap, FxHashSet, MirTerminatorExt as _, typing_env_post_analysis},
    def_ids::{
        lang_api::{self, LangItem},
        type_ids,
    },
    util::{mir_utils, resolve},
    vm::SliceCursor,
};
use rustc_middle::ty::{Ty, TyCtxt, TyKind};

use super::super::LocalUse;
use super::{LoopRegion, LoopVerifier, scalar_value};

pub(super) struct CursorLoop {
    pub(super) cursor: SliceCursor,
    pub(super) blocks: FxHashSet<usize>,
    pub(super) locals: FxHashSet<Local>,
    pub(super) mutates_external_storage: bool,
}

/// The VM can generalize a cursor only after the verifier establishes that
/// every reachable `next` body is finite and confined to the receiver.
pub(super) fn checkable_slice_next(tcx: TyCtxt<'_>, wrapper: DefId, inner_field: usize) -> bool {
    let Some(next) = tcx.lang_items().get(LangItem::IteratorNext) else {
        return false;
    };
    let Some(iterator_trait) = tcx.trait_of_assoc(next) else {
        return false;
    };
    let methods: Vec<_> = tcx
        .all_impls(iterator_trait)
        .filter(|&impl_id| {
            tcx.impl_trait_ref(impl_id)
                .skip_binder()
                .self_ty()
                .ty_adt_def()
                .is_some_and(|adt| adt.did() == wrapper)
        })
        .filter_map(|impl_id| tcx.impl_item_implementor_ids(impl_id).get(&next).copied())
        .collect();
    let [method] = methods.as_slice() else {
        return false;
    };
    if !tcx.is_mir_available(*method) {
        return false;
    }
    let body = tcx.optimized_mir(*method);
    acyclic_next_body(tcx, *method, body, &mut FxHashSet::default())
        && body_writes_only_receiver_on_return(tcx, *method, body)
        && wrapper_side_fields_are_read_only(body, inner_field)
}

fn wrapper_side_fields_are_read_only(body: &Body<'_>, inner_field: usize) -> bool {
    struct SideFieldUse {
        inner_field: usize,
        invalid: bool,
    }
    impl<'tcx> Visitor<'tcx> for SideFieldUse {
        fn visit_place(&mut self, place: &Place<'tcx>, context: PlaceContext, _: Location) {
            if place.local != Local::from_usize(1) || !context.is_use() {
                return;
            }
            match place.projection.as_ref() {
                [ProjectionElem::Deref, ProjectionElem::Field(index, _), ..]
                    if index.as_usize() == self.inner_field => {}
                [ProjectionElem::Deref, ProjectionElem::Field(_, _)]
                    if !context.is_mutating_use() && !context.may_observe_address() => {}
                _ => self.invalid = true,
            }
        }
    }
    let mut uses = SideFieldUse {
        inner_field,
        invalid: false,
    };
    uses.visit_body(body);
    !uses.invalid
}

fn acyclic_next_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: DefId,
    body: &Body<'tcx>,
    calls: &mut FxHashSet<DefId>,
) -> bool {
    if !calls.insert(owner) || calls.len() > 12 {
        return false;
    }
    fn visit<'tcx>(
        tcx: TyCtxt<'tcx>,
        owner: DefId,
        body: &Body<'tcx>,
        block: BasicBlock,
        calls: &mut FxHashSet<DefId>,
        visiting: &mut FxHashSet<BasicBlock>,
        done: &mut FxHashSet<BasicBlock>,
    ) -> bool {
        if done.contains(&block) {
            return true;
        }
        if !visiting.insert(block) || body.basic_blocks[block].is_cleanup {
            return false;
        }
        let term = body.basic_blocks[block].rapx_terminator();
        if let TerminatorKind::Call { func, .. } = &term.kind {
            let trusted_slice_next = func.const_fn_def().is_some_and(|(callee, args)| {
                tcx.is_lang_item(callee, LangItem::IteratorNext)
                    && args.types().next().is_some_and(|ty| {
                        ty.ty_adt_def()
                            .is_some_and(|adt| type_ids::is_std_iter_or_itermut(adt.did()))
                    })
            });
            if !trusted_slice_next {
                let Some(instance) = resolve::resolve_callee_instance(tcx, owner, func) else {
                    return false;
                };
                let Some(callee_body) =
                    instantiated_body(tcx, typing_env_post_analysis(tcx, owner), instance)
                else {
                    return false;
                };
                if !acyclic_next_body(tcx, instance.def_id(), &callee_body, calls) {
                    return false;
                }
            }
        }
        let children: Vec<_> = term.successors().collect();
        if children.is_empty() && !matches!(term.kind, TerminatorKind::Return) {
            return false;
        }
        if !children
            .into_iter()
            .all(|next| visit(tcx, owner, body, next, calls, visiting, done))
        {
            return false;
        }
        visiting.remove(&block);
        done.insert(block);
        true
    }
    let checked = visit(
        tcx,
        owner,
        body,
        BasicBlock::from_usize(0),
        calls,
        &mut FxHashSet::default(),
        &mut FxHashSet::default(),
    );
    calls.remove(&owner);
    checked
}

impl CursorLoop {
    /// A summary must not drop aggregates observed outside the loop or retain
    /// aliases to locals whose storage it havocs.
    pub(super) fn exit_havoc(&self, body: &Body<'_>) -> Option<Vec<Local>> {
        if self.mutates_external_storage || self.cursor.custom_wrapper {
            return None;
        }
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
                checkable_slice_next,
            );
            let cursor = cursor?;
            let region = LoopRegion::new(self.graph, header)?;
            loops.insert(
                header,
                CursorLoop {
                    cursor,
                    blocks: region.blocks,
                    locals: FxHashSet::default(),
                    mutates_external_storage: false,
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
                        } else if initialized_write_location(
                            self.graph.tcx(),
                            self.graph.def_id(),
                            body,
                            func,
                            args,
                        )
                        .is_some()
                        {
                            // Exit summaries cannot retain unrelated memory facts.
                            entry.mutates_external_storage = true;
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
