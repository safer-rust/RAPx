//! Execute retained path items in the symbolic VM.

use crate::compat::MirTerminatorExt as _;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{Local, TerminatorKind, UnwindAction};
use rustc_middle::ty::{Ty, TyKind};
use z3::ast::{Ast, Int};

use crate::limit::TargetTimeBudget;
use crate::{analysis::path::CallArg, compat::FxHashSet, def_ids::type_ids, vm::RelevantItem};

use super::diagnostics::{ActiveMirItem, ActiveMirLocation};
use super::outcome::ExecutionOutcome;
use super::session::CleanupPolicy;
use super::state::{ValueSource, VmExecutor, VmValue};

/// Match generic types in a callee signature with the caller types bound to them.
fn collect_generic_type_pairs<'tcx>(
    caller: Ty<'tcx>,
    callee: Ty<'tcx>,
    pairs: &mut Vec<(Ty<'tcx>, Ty<'tcx>)>,
) {
    match (caller.kind_ref(), callee.kind_ref()) {
        (_, TyKind::Param(_)) => pairs.push((caller, callee)),
        (TyKind::Ref(_, a, _), TyKind::Ref(_, b, _))
        | (TyKind::RawPtr(a, _), TyKind::RawPtr(b, _)) => collect_generic_type_pairs(*a, *b, pairs),
        (TyKind::Adt(a, a_args), TyKind::Adt(b, b_args)) if a.did() == b.did() => {
            for (a, b) in a_args.iter().zip(b_args.iter()) {
                if let (Some(a), Some(b)) = (a.as_type(), b.as_type()) {
                    collect_generic_type_pairs(a, b, pairs);
                }
            }
        }
        _ => {}
    }
}

impl<'z3, 'tcx> VmExecutor<'z3, 'tcx> {
    /// Execute `items` on initialized VM states, retaining forked branches
    /// and dropping paths that cannot follow the selected successor.
    /// The outcome retains stopped states and their diagnostics/events.
    pub(crate) fn execute_items(
        states: Vec<Self>,
        items: &[RelevantItem<'tcx>],
        cleanup: CleanupPolicy,
    ) -> ExecutionOutcome<'z3, 'tcx> {
        Self::execute_items_with_budget(states, items, cleanup, None)
    }

    /// The caller must discard this outcome if the verification budget expired.
    pub(crate) fn execute_items_with_budget(
        mut states: Vec<Self>,
        items: &[RelevantItem<'tcx>],
        cleanup: CleanupPolicy,
        budget: Option<TargetTimeBudget>,
    ) -> ExecutionOutcome<'z3, 'tcx> {
        for item in items {
            let mut next = Vec::new();
            for mut state in states {
                if budget.is_some_and(TargetTimeBudget::expired) {
                    return ExecutionOutcome::new(Vec::new());
                }
                let viable = if !state.execution_status().can_continue() {
                    true
                } else {
                    let viable = state.execute_item(item, cleanup);
                    next.extend(
                        std::mem::take(&mut state.path_state.inline.pending_states)
                            .into_iter()
                            .map(|state| *state),
                    );
                    viable
                };
                if viable {
                    next.push(state);
                }
            }
            states = next;
        }
        ExecutionOutcome::new(states)
    }

    fn execute_item(&mut self, item: &RelevantItem<'tcx>, cleanup: CleanupPolicy) -> bool {
        match item {
            RelevantItem::Statement {
                def_id,
                block,
                stmt_index,
                ..
            } => {
                let body = self.body_for(*def_id);
                let statement = &body.basic_blocks[*block].statements[*stmt_index];
                self.path_state.diagnostics.active_mir = Some(ActiveMirLocation {
                    def_id: *def_id,
                    block: block.as_usize(),
                    item: ActiveMirItem::Statement(*stmt_index),
                    span: statement.source_info.span,
                });
                crate::vm::mir_rules::exec_statement(self, statement);
                true
            }
            RelevantItem::Terminator {
                def_id,
                block,
                switch_succ,
                ..
            } => {
                let body = self.body_for(*def_id);
                let terminator = &body.basic_blocks[*block].rapx_terminator();
                self.path_state.diagnostics.active_mir = Some(ActiveMirLocation {
                    def_id: *def_id,
                    block: block.as_usize(),
                    item: ActiveMirItem::Terminator,
                    span: terminator.source_info.span,
                });
                let viable = crate::vm::mir_rules::exec_terminator(self, terminator, *switch_succ)
                    .continues();
                viable
                    || (matches!(cleanup, CleanupPolicy::RetainSelected)
                        && matches!(&terminator.kind, TerminatorKind::Call { unwind: UnwindAction::Cleanup(target), .. } if Some(*target) == *switch_succ))
            }
            RelevantItem::CalleeEntry { callee, body, args } => {
                self.path_state.diagnostics.active_mir = None;
                self.handle_callee_entry(*callee, *body, args);
                true
            }
            RelevantItem::CalleeExit { dest } => {
                self.path_state.diagnostics.active_mir = None;
                self.handle_callee_exit(*dest);
                true
            }
        }
    }

    /// Enter an inlined callee during path execution: save the caller context,
    /// switch to the callee body, and bind the caller's argument locals to the
    /// callee's parameters.
    fn handle_callee_entry(
        &mut self,
        callee: DefId,
        body: Option<&'tcx rustc_middle::mir::Body<'tcx>>,
        args: &[CallArg],
    ) {
        let param_count = body
            .map(|body| body.arg_count)
            .unwrap_or_else(|| self.tcx.optimized_mir(callee).arg_count);
        let param_sources: Vec<Option<Local>> = (1..=param_count)
            .map(|param| match args.get(param - 1) {
                Some(CallArg::Local(local)) => Some(Local::from_usize(*local)),
                _ => None,
            })
            .collect();
        let arg_referents: Vec<Option<Local>> = param_sources
            .iter()
            .map(|arg| {
                let arg_local = (*arg)?;
                self.local_value(arg_local).and_then(|value| {
                    // A field reborrow writes through its base local on return.
                    if let ValueSource::FieldBorrow { base, .. } = &value.source {
                        return Some(*base);
                    }
                    let address_referent = self.find_local_by_address(&value.z3_term);
                    let borrow_referent = self.find_whole_borrow_referent(arg_local);
                    let referent = if address_referent == Some(arg_local) {
                        borrow_referent.or(address_referent)
                    } else {
                        address_referent.or(borrow_referent)
                    };
                    referent
                        .or_else(|| {
                            self.find_copy_root(arg_local).filter(|root| {
                                self.local_value(*root).is_some_and(|source| {
                                    value
                                        .provenance_alloc_id()
                                        .is_some_and(|id| source.provenance_alloc_id() == Some(id))
                                }) && self.field_value(*root, &[0]).is_some()
                            })
                        })
                        .or_else(|| {
                            let outer = arg_local
                                .as_usize()
                                .checked_sub(1)
                                .and_then(|index| self.path_state.inline.arg_referents.get(index))
                                .copied()
                                .flatten()?;
                            let parent_alloc = self
                                .path_state
                                .caller_frames
                                .last()?
                                .frame
                                .local_alloc
                                .get(&outer)?;
                            (value.provenance_alloc_id() == Some(*parent_alloc))
                                .then_some(arg_local)
                        })
                })
            })
            .collect();
        let saved_referents =
            std::mem::replace(&mut self.path_state.inline.arg_referents, arg_referents);
        let saved_writes = std::mem::take(&mut self.path_state.inline.deferred_field_writes);
        let callee_body = body.unwrap_or_else(|| self.tcx.optimized_mir(callee));
        let mut generic_layouts = Vec::new();
        for (index, source) in param_sources.iter().enumerate() {
            if let Some(source) = source {
                let caller_ty = self.frame_body().local_decls[*source].ty;
                let callee_ty = callee_body.local_decls[Local::from_usize(index + 1)].ty;
                // The iterator MIR names T with the callee's generic parameter;
                // its IS_ZST branch and pointer stride must use the caller's layout.
                let TyKind::Adt(adt, _) = callee_ty.peel_refs().kind() else {
                    continue;
                };
                if !type_ids::is_std_iter_or_itermut(adt.did()) {
                    continue;
                }
                let mut pairs = Vec::new();
                collect_generic_type_pairs(caller_ty, callee_ty, &mut pairs);
                for (caller, callee) in pairs {
                    generic_layouts.push((callee, self.size_sym(caller), self.align_sym(caller)));
                }
            }
        }
        // Collect the caller argument fields, so the callee's parameters
        // inherit them (e.g. NonZero's non-zero inner value, and an iterator's
        // `ptr`/`end_or_len`). A whole-place reborrow (`_7 = &mut (*_1)`)
        // carries its referent's fields, so resolve it too; likewise a
        // whole-place copy temporary (`_2 = copy _1`) that the optimizer
        // inserted between the caller's argument and the inlined callee's
        // parameter — follow both chains so the local that actually
        // materialized the fields is found. The chains name caller locals, so
        // resolve them before entering the callee frame.
        let mut arg_fields: Vec<(usize, Vec<usize>, VmValue<'z3, 'tcx>)> = Vec::new();
        let mut bound_fields: FxHashSet<(usize, Vec<usize>)> = FxHashSet::default();
        for (i, caller_local) in param_sources.iter().enumerate() {
            let Some(caller_local) = caller_local else {
                continue;
            };
            let caller_local = *caller_local;
            let mut source_locals: Vec<(Local, Vec<usize>)> = Vec::new();
            let mut seen: FxHashSet<(Local, Vec<usize>)> = FxHashSet::default();
            let mut stack = vec![(caller_local, Vec::new())];
            while let Some((cur, prefix)) = stack.pop() {
                if !seen.insert((cur, prefix.clone())) {
                    continue;
                }
                source_locals.push((cur, prefix.clone()));
                if let Some(r) = self.find_whole_borrow_referent(cur) {
                    stack.push((r, prefix.clone()));
                }
                if let Some((r, fields)) = self.find_field_reborrow_referent(cur) {
                    let mut new_prefix = prefix.clone();
                    new_prefix.extend(fields);
                    stack.push((r, new_prefix));
                }
                if let Some(c) = self.find_copy_root(cur) {
                    stack.push((c, prefix.clone()));
                }
            }
            for (src, prefix) in source_locals {
                let keys: Vec<Vec<usize>> = self
                    .field_paths(src)
                    .into_iter()
                    .filter(|f| {
                        // A path equal to the prefix is the borrowed place
                        // itself; binding it at `[]` would overwrite the
                        // reference parameter with the pointee.
                        prefix.is_empty()
                            || (f.len() > prefix.len() && f[..prefix.len()] == prefix[..])
                    })
                    .collect();
                for fields in keys {
                    if let Some(fv) = self.field_value(src, &fields).cloned() {
                        let stripped = if prefix.is_empty() {
                            fields
                        } else {
                            fields[prefix.len()..].to_vec()
                        };
                        if bound_fields.insert((i + 1, stripped.clone())) {
                            arg_fields.push((i + 1, stripped, fv));
                        }
                    }
                }
            }
        }

        let frame = self.enter_frame(callee, body);
        for (ty, size, align) in generic_layouts {
            self.path_state
                .constraints
                .term_caches
                .sizes
                .insert(ty, size);
            self.path_state
                .constraints
                .term_caches
                .aligns
                .insert(ty, align);
        }

        for (i, arg) in param_sources.iter().enumerate() {
            if let Some(v) = arg
                .and_then(|local| self.frame_local_value(&frame, local))
                .cloned()
            {
                let inner_uninit = arg
                    .and_then(|local| frame.local_alloc.get(&local))
                    .is_some_and(|id| self.content(*id).facts.inner_uninit);
                let param = Local::from_usize(i + 1);
                self.set_local(param, v);
                if inner_uninit
                    && let Some(&id) = self.path_state.current_frame.local_alloc.get(&param)
                {
                    self.content_mut(id).facts.inner_uninit = true;
                }
            }
        }

        for (index, arg) in args.iter().enumerate().take(param_count) {
            let local = Local::from_usize(index + 1);
            let ty = self.frame_body().local_decls[local].ty;
            let (term, source) = match arg {
                CallArg::Local(_) => continue,
                CallArg::Literal(value) => {
                    let width = self.size_of_ty(ty).saturating_mul(8);
                    let text = if matches!(ty.kind(), rustc_middle::ty::TyKind::Int(_))
                        && (1..=128).contains(&width)
                    {
                        let shift = 128 - width as u32;
                        (((*value << shift) as i128) >> shift).to_string()
                    } else {
                        value.to_string()
                    };
                    (
                        Int::from_str(self.z3_ctx, &text).expect("valid integer literal"),
                        ValueSource::CallsiteConst,
                    )
                }
                CallArg::Symbol(text) => (
                    Int::new_const(self.z3_ctx, format!("const_{text}")),
                    ValueSource::None,
                ),
                CallArg::FieldOffset => (
                    Int::fresh_const(self.z3_ctx, "field_offset"),
                    ValueSource::FieldOffset,
                ),
                CallArg::Opaque => (
                    Int::fresh_const(self.z3_ctx, "opaque_call_arg"),
                    ValueSource::None,
                ),
            };
            let mut value = VmValue::new(term, ty);
            value.source = source;
            self.set_local(local, value);
        }

        for (callee_param, fields, fv) in arg_fields {
            self.set_field_value(Local::from_usize(callee_param), fields, fv);
        }
        self.path_state
            .caller_frames
            .push(super::state::SavedCallerFrame {
                frame,
                postcondition_args: args
                    .iter()
                    .enumerate()
                    .map(|(index, arg)| match arg {
                        CallArg::Local(local) => {
                            crate::contract::place::CallArgBinding::Local(Local::from_usize(*local))
                        }
                        CallArg::Literal(_) => self
                            .local_value(Local::from_usize(index + 1))
                            .and_then(|value| {
                                value.z3_term.simplify().to_string().parse::<u128>().ok()
                            })
                            .map(crate::contract::place::CallArgBinding::Literal)
                            .unwrap_or(crate::contract::place::CallArgBinding::Unknown),
                        _ => crate::contract::place::CallArgBinding::Unknown,
                    })
                    .collect(),
                arg_referents: saved_referents,
                deferred_writes: saved_writes,
            });
    }

    /// Exit an inlined callee: capture the callee's return value, restore the
    /// caller context, and write the return value to the caller's destination.
    fn handle_callee_exit(&mut self, dest: usize) {
        let callee = self.path_state.current_frame.current_def_id;
        self.recover_leaked_owner_shares(callee);
        let ret = self.local_value(Local::from_usize(0)).cloned();
        let ret_inner_uninit = self
            .path_state
            .current_frame
            .local_alloc
            .get(&Local::from_usize(0))
            .is_some_and(|id| self.content(*id).facts.inner_uninit);
        let ret_fields: Vec<(Vec<usize>, VmValue<'z3, 'tcx>)> = self
            .field_paths(Local::from_usize(0))
            .into_iter()
            .filter_map(|f| {
                self.field_value(Local::from_usize(0), &f)
                    .cloned()
                    .map(|v| (f, v))
            })
            .collect();
        let writes = std::mem::take(&mut self.path_state.inline.deferred_field_writes);
        let postcondition_args = match self.path_state.caller_frames.pop() {
            Some(saved) => {
                self.path_state.current_frame = saved.frame;
                self.path_state.inline.arg_referents = saved.arg_referents;
                self.path_state.inline.deferred_field_writes = saved.deferred_writes;
                Some(saved.postcondition_args)
            }
            None => {
                self.path_state.inline.arg_referents.clear();
                None
            }
        };
        self.replay_deferred_writes(writes);
        if let Some(mut v) = ret.clone() {
            let dest_ty = self.frame_body().local_decls[Local::from_usize(dest)].ty;
            v.ty = dest_ty;
            let at_base = v
                .provenance
                .as_ref()
                .is_some_and(|p| p.offset.as_u64() == Some(0));
            if at_base {
                v.facts.non_null = true;
            }
            self.set_local(Local::from_usize(dest), v);
            if let Some(owner) =
                crate::analysis::alias::shared_owner::shared_raw_owner_type(self.tcx, callee)
            {
                self.begin_ownership_transfer(Local::from_usize(dest), owner);
            }
            if ret_inner_uninit
                && let Some(&dest_id) = self
                    .path_state
                    .current_frame
                    .local_alloc
                    .get(&Local::from_usize(dest))
            {
                self.content_mut(dest_id).facts.inner_uninit = true;
            }
            if let Some(dest_alloc_id) = self
                .path_state
                .current_frame
                .local_alloc
                .get(&Local::from_usize(dest))
                .copied()
            {
                self.content_mut(dest_alloc_id).facts.init = true;
            }
        }
        for (fields, fv) in ret_fields {
            self.set_field_value(Local::from_usize(dest), fields, fv);
        }
        self.materialize_slice_ref_return(Local::from_usize(dest));
        if let Some(args) = postcondition_args
            && self.local_value(Local::from_usize(dest)).is_some()
        {
            // An inlined callee keeps no generic arguments of its call.
            self.assert_call_postconditions(callee, None, &args, Local::from_usize(dest));
        }
    }

    /// A `ManuallyDrop<Owner>` retained at return keeps its strong share alive.
    pub(super) fn recover_leaked_owner_shares(&mut self, callee: DefId) {
        let raw_args: Vec<_> = crate::def_ids::other_api::shared_owner_raw_arg(self.tcx, callee)
            .into_iter()
            .map(|index| Local::from_usize(index + 1))
            .filter_map(|local| self.local_value(local).cloned())
            .collect();
        if raw_args.is_empty() {
            return;
        }
        let arg_count = self.frame_body().arg_count;
        let mut grants = Vec::new();
        for (local, decl) in self.frame_body().local_decls.iter_enumerated() {
            if local.as_usize() <= arg_count {
                continue;
            }
            let TyKind::Adt(wrapper, args) = decl.ty.kind() else {
                continue;
            };
            if !self.tcx.is_lang_item(
                wrapper.did(),
                crate::def_ids::lang_api::LangItem::ManuallyDrop,
            ) {
                continue;
            }
            let Some(owner) = args
                .first()
                .and_then(|arg| arg.as_type())
                .and_then(|ty| ty.ty_adt_def())
            else {
                continue;
            };
            let Some(alloc) = self
                .owner_ptr_field(local)
                .and_then(VmValue::provenance_alloc_id)
            else {
                continue;
            };
            let root = self.root_alloc(alloc);
            if let Some(raw) = raw_args.iter().find(|raw| {
                raw.provenance_alloc_id()
                    .is_some_and(|id| self.root_alloc(id) == root)
                    && self.ownership_share(raw, owner.did()).is_some()
            }) {
                grants.push((raw.clone(), owner.did()));
            }
        }
        for (raw, owner) in grants {
            self.grant_ownership_share(&raw, owner);
        }
    }
}
