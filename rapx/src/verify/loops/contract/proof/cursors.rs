//! Locate slice cursors and restrict the writes permitted by cursor induction.

use crate::contract::MirBase as _;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    BasicBlock, Body, Local, Location, Operand, Place, ProjectionElem, Rvalue, StatementKind,
    TerminatorKind,
    visit::{MutatingUseContext, PlaceContext, Visitor},
};

use crate::{
    analysis::dataflow::mir_effects::{
        body_writes_only_receiver_on_return, call_preserves_storage_on_return,
        call_writes_only_receiver_on_return, initialized_write_location, insert_acyclic_call,
        instantiated_body, is_std_slice_iterator_next,
    },
    compat::{FxHashMap, FxHashSet, MirTerminatorExt as _, typing_env_post_analysis},
    contract::{ContractExpr, Property, PropertyArg, PropertyKind},
    def_ids::{
        lang_api::{self, LangItem},
        type_ids,
    },
    util::{mir_utils, resolve},
    vm::SliceCursor,
};
use rustc_middle::ty::{Ty, TyCtxt, TyKind};

use super::super::{LocalUse, buffer_element, stable_buffer_bindings};
use super::{DirectExitFrame, LoopRegion, LoopVerifier, maybe_uninit_scalar, scalar_value};

pub(super) struct CursorLoop {
    pub(super) cursor: SliceCursor,
    pub(super) blocks: FxHashSet<usize>,
    pub(super) locals: FxHashSet<Local>,
    pub(super) mutates_external_storage: bool,
    call_effects: FxHashMap<BasicBlock, CursorCallEffect>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CursorCallEffect {
    Next,
    InitializedWrite,
    PreservesStorage,
    ReceiverWrite,
    Unknown,
}

fn cursor_call_effect<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: DefId,
    body: &Body<'tcx>,
    func: &Operand<'tcx>,
    args: &[crate::compat::Spanned<Operand<'tcx>>],
) -> CursorCallEffect {
    let Some((callee, _)) = func.const_fn_def() else {
        return CursorCallEffect::Unknown;
    };
    if lang_api::matches(tcx, callee, LangItem::IteratorNext) {
        CursorCallEffect::Next
    } else if initialized_write_location(tcx, owner, body, func, args).is_some() {
        CursorCallEffect::InitializedWrite
    } else if call_preserves_storage_on_return(tcx, owner, func) {
        CursorCallEffect::PreservesStorage
    } else if call_writes_only_receiver_on_return(tcx, owner, func) {
        CursorCallEffect::ReceiverWrite
    } else {
        CursorCallEffect::Unknown
    }
}

/// The VM can generalize a cursor only after the verifier establishes that
/// every reachable `next` body is finite and confined to the receiver.
pub(super) fn checkable_slice_next(
    tcx: TyCtxt<'_>,
    wrapper: DefId,
    inner_field: usize,
) -> Option<usize> {
    let Some(next) = tcx.lang_items().get(LangItem::IteratorNext) else {
        return None;
    };
    let Some(iterator_trait) = tcx.trait_of_assoc(next) else {
        return None;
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
        return None;
    };
    if !tcx.is_mir_available(*method) {
        return None;
    }
    let body = tcx.optimized_mir(*method);
    let depth = acyclic_next_body(tcx, *method, body)?;
    (body_writes_only_receiver_on_return(tcx, *method, body)
        && wrapper_side_fields_are_read_only(body, inner_field))
    .then_some(depth)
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

fn acyclic_next_body<'tcx>(tcx: TyCtxt<'tcx>, owner: DefId, body: &Body<'tcx>) -> Option<usize> {
    let mut pending = vec![(owner, body.clone())];
    let mut seen_instances = FxHashSet::default();
    let mut calls: FxHashMap<DefId, FxHashSet<DefId>> = FxHashMap::default();
    while let Some((owner, body)) = pending.pop() {
        let mut visiting = FxHashSet::default();
        let mut done = FxHashSet::default();
        let mut blocks = vec![(BasicBlock::from_usize(0), false)];
        while let Some((block, leaving)) = blocks.pop() {
            if leaving {
                visiting.remove(&block);
                done.insert(block);
                continue;
            }
            if done.contains(&block) {
                continue;
            }
            if !visiting.insert(block) || body.basic_blocks[block].is_cleanup {
                return None;
            }
            let term = body.basic_blocks[block].rapx_terminator();
            if let TerminatorKind::Call { func, .. } = &term.kind
                && !is_std_slice_iterator_next(tcx, func)
            {
                let instance = resolve::resolve_callee_instance(tcx, owner, func)?;
                let callee = instance.def_id();
                if !insert_acyclic_call(&mut calls, owner, callee) {
                    return None;
                }
                if seen_instances.insert(instance) {
                    let env = typing_env_post_analysis(tcx, owner);
                    pending.push((callee, instantiated_body(tcx, env, instance)?));
                }
            }
            let children: Vec<_> = term.successors().collect();
            if children.is_empty() && !matches!(term.kind, TerminatorKind::Return) {
                return None;
            }
            blocks.push((block, true));
            blocks.extend(children.into_iter().map(|next| (next, false)));
        }
    }
    Some(calls.len() + 1)
}

impl CursorLoop {
    /// A borrowed slice cursor may export an Init fact after checked element
    /// writes when replay matches every write to the buffer prefix.
    pub(super) fn initialized_exit_frame<'tcx>(
        &self,
        graph: &super::super::PathGraph<'tcx>,
        header: BasicBlock,
        facts: &[&Property<'tcx>],
    ) -> Option<(DirectExitFrame, FxHashSet<BasicBlock>)> {
        if !self.cursor.borrowed_slice {
            return None;
        }
        let body = graph.cfg.body();
        let tcx = graph.tcx();
        let mut buffers = FxHashSet::default();
        let mut elements = FxHashSet::default();
        for fact in facts
            .iter()
            .filter(|fact| fact.kind() == Some(PropertyKind::Init))
        {
            let [
                PropertyArg::Expr(ContractExpr::Place(place)),
                PropertyArg::Ty(element),
                _,
            ] = fact.args()
            else {
                return None;
            };
            if !place.projections.is_empty() {
                return None;
            }
            let buffer = place.base.to_local();
            if buffer_element(body, buffer) != Some(*element) {
                return None;
            }
            buffers.insert(buffer);
            elements.insert(*element);
        }
        if buffers.is_empty()
            || !stable_buffer_bindings(body, &buffers.iter().copied().collect::<Vec<_>>())
        {
            return None;
        }
        let mut writes = FxHashSet::default();
        for &index in &self.blocks {
            let block = BasicBlock::from_usize(index);
            let data = &body.basic_blocks[block];
            if data.is_cleanup {
                return None;
            }
            let mut projected = 0;
            for statement in &data.statements {
                match &statement.kind {
                    StatementKind::Assign(assign) if assign.0.as_local().is_some() => {}
                    StatementKind::Assign(assign) => {
                        let element = maybe_uninit_scalar(assign.0.ty(&body.local_decls, tcx).ty)?;
                        let Rvalue::Use(Operand::Copy(source) | Operand::Move(source), ..) =
                            &assign.1
                        else {
                            return None;
                        };
                        if !elements.contains(&element)
                            || source.as_local().is_none_or(|local| {
                                maybe_uninit_scalar(body.local_decls[local].ty) != Some(element)
                            })
                        {
                            return None;
                        }
                        projected += 1;
                        writes.insert(block);
                    }
                    StatementKind::StorageLive(_)
                    | StatementKind::StorageDead(_)
                    | StatementKind::Nop => {}
                    _ => return None,
                }
            }
            if projected > 1 {
                return None;
            }
            match &data.rapx_terminator().kind {
                TerminatorKind::Goto { .. } if projected > 0 => {}
                TerminatorKind::Goto { .. }
                | TerminatorKind::SwitchInt { .. }
                | TerminatorKind::Assert { .. }
                    if projected == 0 => {}
                TerminatorKind::Call { .. } if projected == 0 => {
                    match self.call_effects.get(&block)? {
                        CursorCallEffect::Next if block == header => {}
                        CursorCallEffect::PreservesStorage => {}
                        CursorCallEffect::InitializedWrite => {
                            writes.insert(block);
                        }
                        _ => return None,
                    }
                }
                _ => return None,
            }
        }
        if writes.is_empty() {
            return None;
        }
        let mut havoc = self.locals.clone();
        havoc.insert(self.cursor.local);
        let havoc = checked_exit_havoc(body, &self.blocks, havoc, &|_| false)?;
        let mut buffers: Vec<_> = buffers.into_iter().collect();
        buffers.sort_unstable();
        Some((
            DirectExitFrame {
                havoc,
                buffers,
                range_start: None,
            },
            writes,
        ))
    }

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
                    call_effects: FxHashMap::default(),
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
                            if let Some(local) = assign.0.as_local() {
                                entry.locals.insert(local);
                            } else if maybe_uninit_scalar(
                                assign.0.ty(&body.local_decls, self.graph.tcx()).ty,
                            )
                            .is_some()
                            {
                                // The VM checks a direct element store. Its
                                // destination is matched to each Init prefix
                                // during replay, and no exit summary may
                                // preserve unrelated storage.
                                entry.mutates_external_storage = true;
                            } else {
                                return None;
                            }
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
                        let effect = cursor_call_effect(
                            self.graph.tcx(),
                            self.graph.def_id(),
                            body,
                            func,
                            args,
                        );
                        entry.call_effects.insert(block, effect);
                        if effect == CursorCallEffect::Next {
                            let cursor = *headers.get(&block)?;
                            if block != header {
                                entry.locals.insert(cursor);
                            }
                        } else if effect == CursorCallEffect::InitializedWrite {
                            // Exit summaries cannot retain unrelated memory facts.
                            entry.mutates_external_storage = true;
                        } else if effect != CursorCallEffect::PreservesStorage {
                            let Some(receiver) = private_numeric_receiver(
                                self.graph.tcx(),
                                body,
                                block,
                                args,
                                destination.local,
                            )
                            .filter(|_| effect == CursorCallEffect::ReceiverWrite) else {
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
