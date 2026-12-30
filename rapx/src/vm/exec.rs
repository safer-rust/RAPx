//! Execute retained path items in the symbolic VM.

use crate::compat::MirTerminatorExt as _;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{Local, TerminatorKind, UnwindAction};
use rustc_middle::ty::{Ty, TyKind};
use z3::ast::{Ast, Int};

use crate::analysis::dataflow::{
    mir_effects::is_dead_cleanup,
    pointer_flow::{LocalSource, local_source},
};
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

impl<'tcx> VmExecutor<'tcx> {
    /// Apply `step` to this state and to its pending alternatives. They are at
    /// the same program point, and `step` can add more of them.
    pub(crate) fn for_each_alternative(&mut self, mut step: impl FnMut(&mut Self)) {
        let pending = std::mem::take(&mut self.path_state.inline.pending_states);
        step(self);
        for mut state in pending {
            step(&mut state);
            let added = std::mem::take(&mut state.path_state.inline.pending_states);
            let states = &mut self.path_state.inline.pending_states;
            states.push(state);
            states.extend(added);
        }
    }

    /// This state and its pending alternatives as independent states.
    pub(crate) fn into_alternatives(mut self) -> Vec<Self> {
        let pending = std::mem::take(&mut self.path_state.inline.pending_states);
        std::iter::once(self)
            .chain(pending.into_iter().map(|state| *state))
            .collect()
    }

    /// Execute `items` on initialized VM states, retaining forked branches
    /// and dropping paths that cannot follow the selected successor.
    /// The outcome retains stopped states and their diagnostics/events.
    pub(crate) fn execute_items(
        states: Vec<Self>,
        items: &[RelevantItem<'tcx>],
        cleanup: CleanupPolicy,
    ) -> ExecutionOutcome<'tcx> {
        Self::execute_items_with_budget(states, items, cleanup, None)
    }

    /// The caller must discard this outcome if the verification budget expired.
    pub(crate) fn execute_items_with_budget(
        mut states: Vec<Self>,
        items: &[RelevantItem<'tcx>],
        cleanup: CleanupPolicy,
        budget: Option<TargetTimeBudget>,
    ) -> ExecutionOutcome<'tcx> {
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

    fn apply_loop_contract(&mut self, step: &super::LoopContractStep<'tcx>) {
        self.path_state.diagnostics.active_mir = None;
        if self.current_def_id() != step.target.def_id {
            self.record_unsupported_effect("loop summary replayed in the wrong function");
            return;
        }
        if let super::LoopStepEffect::Exchange(exchange) = &step.effect {
            if let Err(reason) = self.apply_range_exchange(exchange) {
                self.record_unsupported_effect(reason);
            }
            return;
        }
        if self.path_state.inline.pending_exchange.is_some() {
            self.record_unsupported_effect(
                "mem exchange continuation crosses another loop summary",
            );
            return;
        }
        let (havoc, buffers, facts, range_start) = match &step.effect {
            super::LoopStepEffect::Facts {
                havoc,
                buffers,
                facts,
                range_start,
                ..
            } => (havoc, buffers.as_slice(), facts.as_slice(), *range_start),
            super::LoopStepEffect::InitializedArray { havoc, array } => {
                for &local in havoc {
                    let ty = self.frame_body().local_decls[local].ty;
                    self.havoc_loop_value(local, &[], ty);
                }
                if !self.apply_local_array_initialization(*array) {
                    self.record_unsupported_effect("could not replay local array initialization");
                }
                return;
            }
            super::LoopStepEffect::Exchange(_) => unreachable!(),
        };
        for &local in havoc {
            let ty = self.frame_body().local_decls[local].ty;
            self.havoc_loop_value(local, &[], ty);
        }
        if let Some(iterator) = range_start {
            self.havoc_loop_value(iterator, &[0], self.tcx.types.usize);
            // The arbitrary iteration uses index bounds for its memory effects.
            let constraints = &mut self.path_state.constraints;
            constraints
                .assertions
                .extend(constraints.symbolic_index_bounds.iter().cloned());
        }

        for &local in buffers {
            let Some(id) = self
                .local_value(local)
                .and_then(VmValue::provenance_alloc_id)
            else {
                self.record_unsupported_effect("could not resolve loop buffer storage");
                return;
            };
            self.forget_loop_buffer(id);
        }

        let solver = z3::Solver::new();
        self.assert_path_constraints(&solver);
        solver.push();
        let mut conditions = Vec::new();
        for property in facts {
            if property.kind() == Some(crate::contract::PropertyKind::Init) {
                continue;
            }
            let Some(condition) = self.loop_numeric_condition(property) else {
                self.record_unsupported_effect("could not evaluate loop contract");
                return;
            };
            solver.assert(&condition);
            conditions.push(condition);
        }
        // Reject contradictory annotations without treating the path as dead.
        // Include the typed domains of the havoc values and the entry facts.
        match crate::solver::check(&solver) {
            z3::SatResult::Sat => {
                for condition in conditions {
                    self.push_path_constraint(condition);
                }
                for property in facts {
                    if property.kind() == Some(crate::contract::PropertyKind::Init)
                        && !self.assume_loop_initialized_prefix(property)
                    {
                        self.record_unsupported_effect("could not establish loop Init range");
                        return;
                    }
                }
            }
            z3::SatResult::Unsat => {
                // An already infeasible prefix can legitimately be omitted.
                if solver.pop(1).is_err() || crate::solver::check(&solver) != z3::SatResult::Unsat {
                    self.record_unsupported_effect("inconsistent loop contract");
                }
            }
            z3::SatResult::Unknown => {
                self.record_unsupported_effect("loop contract feasibility unknown")
            }
        }
    }

    fn apply_local_array_initialization(&mut self, local: Local) -> bool {
        let wrapper = self.frame_body().local_decls[local].ty;
        let Some((element, length)) = crate::contract::loop_annotations::local_init_array(wrapper)
        else {
            return false;
        };
        let Some(alloc) = self.local_alloc_id(local) else {
            return false;
        };
        if self.alloc(alloc).dead || self.local_value(local).is_none() {
            return false;
        }
        let length = self.const_len_term(&length);
        self.forget_loop_buffer(alloc);
        let term = self.fresh_integer_input("initialized_array", wrapper);
        let mut value = VmValue::new(term, wrapper);
        value.facts.init = true;
        self.set_local(local, value);
        let content = self.content_mut(alloc);
        content.facts.init = true;
        content.facts.inner_uninit = false;
        content.copied_prefix = Some((element, length));
        true
    }

    pub(crate) fn loop_numeric_condition(
        &self,
        property: &crate::contract::Property<'tcx>,
    ) -> Option<z3::ast::Bool> {
        use crate::contract::{Property, PropertyArg};
        use z3::ast::Bool;
        if matches!(
            property.kind(),
            Some(
                crate::contract::PropertyKind::IndicesInBound
                    | crate::contract::PropertyKind::NonOverlapPrefix
            )
        ) {
            return self.index_contract_condition(property, None);
        }
        match property {
            Property::Or(or) => or
                .disjuncts
                .iter()
                .map(|fact| self.loop_numeric_condition(fact))
                .collect::<Option<Vec<_>>>()
                .map(|facts| Bool::or(&facts)),
            Property::And(and) => and
                .conjuncts
                .iter()
                .map(|fact| self.loop_numeric_condition(fact))
                .collect::<Option<Vec<_>>>()
                .map(|facts| Bool::and(&facts)),
            Property::Atom(atom) => {
                let [PropertyArg::Predicates(predicates)] = &atom.args[..] else {
                    return None;
                };
                predicates
                    .iter()
                    .map(|predicate| self.eval_predicate_as_bool(predicate))
                    .collect::<Option<Vec<_>>>()
                    .map(|facts| Bool::and(&facts))
            }
        }
    }

    fn replay_valued_loop_exits(&mut self, step: &super::LoopContractStep<'tcx>) {
        let super::LoopStepEffect::Facts { valued_exits, .. } = &step.effect else {
            return;
        };
        if valued_exits.is_empty() || !self.execution_status().can_continue() {
            return;
        }
        let mut branches = Vec::new();
        for exit in valued_exits {
            let mut branch = self.clone();
            let conditions = exit
                .facts
                .iter()
                .map(|fact| branch.loop_numeric_condition(fact))
                .collect::<Option<Vec<_>>>();
            if let Some(conditions) = conditions {
                for condition in conditions {
                    branch.push_path_constraint(condition);
                }
                let solver = z3::Solver::new();
                branch.assert_path_constraints(&solver);
                if crate::solver::check(&solver) == z3::SatResult::Unsat {
                    continue;
                }
                for location in &exit.result.statements {
                    let statement = &branch.frame_body().basic_blocks[location.block].statements
                        [location.statement_index];
                    super::mir_rules::exec_statement(&mut branch, statement);
                }
            } else {
                branch
                    .record_unsupported_effect("could not evaluate the valued loop exit condition");
            }
            branches.push(branch);
        }
        if let Some(first) = branches.pop() {
            *self = first;
            self.path_state
                .inline
                .pending_states
                .extend(branches.into_iter().map(Box::new));
        } else {
            self.record_unsupported_effect("no feasible valued loop exit in the summary");
        }
    }

    pub(crate) fn havoc_loop_value(&mut self, local: Local, path: &[usize], ty: Ty<'tcx>) {
        let term = self.fresh_integer_input("loop_value", ty);
        if ty.is_bool() {
            self.push_path_constraint(term.ge(0) & term.le(1));
        }
        self.write_local_path(local, path.to_vec(), VmValue::new(term, ty));
        if let TyKind::Tuple(fields) = ty.kind() {
            for (index, field) in fields.iter().enumerate() {
                let mut field_path = path.to_vec();
                field_path.push(index);
                self.havoc_loop_value(local, &field_path, field);
            }
        }
    }

    fn execute_item(&mut self, item: &RelevantItem<'tcx>, cleanup: CleanupPolicy) -> bool {
        let depth = self.path_state.caller_frames.len();
        if self.path_state.inline.exchange_leaf_depth == Some(depth) {
            if matches!(item, RelevantItem::CalleeExit { .. }) {
                self.path_state.inline.exchange_leaf_depth = None;
            } else {
                return true;
            }
        }
        match item {
            RelevantItem::LoopContract(step) => {
                self.apply_loop_contract(step);
                self.replay_valued_loop_exits(step);
                true
            }
            RelevantItem::ExchangeGuard {
                def_id,
                block,
                inlined_call,
                ..
            } => {
                if self.path_state.inline.pending_exchange.is_some()
                    && !self.preserves_pending_exchange(
                        self.body_for(*def_id),
                        *block,
                        *inlined_call,
                    )
                {
                    self.record_unsupported_effect(
                        "mem exchange continuation may access memory outside a proved exchange",
                    );
                }
                true
            }
            RelevantItem::LoopBufferWrite {
                buffer,
                index,
                element,
                initialized,
            } => {
                self.path_state.diagnostics.active_mir = None;
                if !self.update_loop_initialized_prefix(*buffer, *index, *element, *initialized) {
                    self.record_unsupported_effect("could not model indexed loop write");
                }
                true
            }
            RelevantItem::LoopBufferRead {
                buffer,
                index,
                element,
            } => {
                self.path_state.diagnostics.active_mir = None;
                if !self.loop_buffer_read_is_initialized(*buffer, *index, *element) {
                    self.record_unsupported_effect(
                        "loop read is not covered by the initialized prefix",
                    );
                }
                true
            }
            RelevantItem::LoopScalarLoad { dest } => {
                self.path_state.diagnostics.active_mir = None;
                let fields = crate::util::mir_utils::direct_fields(dest.as_ref())
                    .expect("scalar replay only emits direct field projections");
                let path: Vec<_> = fields.iter().map(|field| field.as_usize()).collect();
                let ty = dest.ty(&self.frame_body().local_decls, self.tcx).ty;
                self.havoc_loop_value(dest.local, &path, ty);
                true
            }
            RelevantItem::LoopBufferLen { buffer, dest } => {
                self.path_state.diagnostics.active_mir = None;
                if let Some(length) = self
                    .local_value(*buffer)
                    .and_then(|value| self.len_from_value(value))
                {
                    self.set_local(*dest, VmValue::new(length, self.tcx.types.usize));
                } else {
                    self.record_unsupported_effect("could not resolve loop buffer length");
                }
                true
            }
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
                if matches!(cleanup, CleanupPolicy::NormalOnly)
                    && is_dead_cleanup(self.tcx, *def_id, terminator, *switch_succ)
                {
                    return false;
                }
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
                if let Err(reason) = self.replay_exchange_leaf() {
                    self.record_unsupported_effect(reason);
                }
                true
            }
            RelevantItem::CalleeExit { dest } => {
                self.path_state.diagnostics.active_mir = None;
                if let Err(reason) = self.finish_pending_exchange(depth) {
                    self.record_unsupported_effect(reason);
                    return true;
                }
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
        body: Option<super::InstantiatedBody<'tcx>>,
        args: &[CallArg],
    ) {
        let param_count = body
            .map(|body| body.body.arg_count)
            .unwrap_or_else(|| self.tcx.optimized_mir(callee).arg_count);
        let param_sources: Vec<Option<Local>> = (1..=param_count)
            .map(|param| match args.get(param - 1) {
                Some(CallArg::Local(local)) => Some(Local::from_usize(*local)),
                _ => None,
            })
            .collect();
        let projected: Vec<_> = args
            .iter()
            .take(param_count)
            .map(|arg| match arg {
                CallArg::Field { local, fields } => {
                    self.field_value(Local::from_usize(*local), fields).cloned()
                }
                _ => None,
            })
            .collect();
        if let Some(owner) = crate::def_ids::other_api::box_raw_reconstruction(self.tcx, callee) {
            let value = projected.first().and_then(Option::as_ref).or_else(|| {
                let local = param_sources.first().copied().flatten()?;
                self.local_value(local)
            });
            self.consume_ownership_share(value.cloned().as_ref(), owner, false);
        }
        let arg_referents: Vec<Option<Local>> = param_sources
            .iter()
            .enumerate()
            .map(|(index, arg)| {
                if let Some(value) = projected.get(index).and_then(Option::as_ref) {
                    return self.find_local_by_address(&value.z3_term);
                }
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
                            let LocalSource::Copy(root) =
                                local_source(self.frame_body(), arg_local)?
                            else {
                                return None;
                            };
                            Some(root).filter(|root| {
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
        let arg_referent_fields: Vec<Option<Vec<usize>>> = param_sources
            .iter()
            .enumerate()
            .map(|(index, source)| {
                arg_referents[index].map(|_| {
                    let value = projected
                        .get(index)
                        .and_then(Option::as_ref)
                        .or_else(|| source.and_then(|local| self.local_value(local)));
                    match args.get(index) {
                        Some(CallArg::Field { fields, .. }) => return fields.clone(),
                        _ => {}
                    }
                    match value.map(|value| &value.source) {
                        Some(ValueSource::FieldBorrow { base, fields })
                            if *source != Some(*base) =>
                        {
                            fields.clone()
                        }
                        _ => Vec::new(),
                    }
                })
            })
            .collect();
        let saved_referents =
            std::mem::replace(&mut self.path_state.inline.arg_referents, arg_referents);
        let saved_referent_fields = std::mem::replace(
            &mut self.path_state.inline.arg_referent_fields,
            arg_referent_fields,
        );
        let saved_writes = std::mem::take(&mut self.path_state.inline.deferred_field_writes);
        let callee_body = body.map_or_else(|| self.tcx.optimized_mir(callee), |body| body.body);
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
        let mut arg_fields: Vec<(usize, Vec<usize>, VmValue<'tcx>)> = Vec::new();
        let mut bound_fields: FxHashSet<(usize, Vec<usize>)> = FxHashSet::default();
        for (i, caller_local) in param_sources.iter().enumerate() {
            if let Some(CallArg::Field { local, fields }) = args.get(i) {
                let local = Local::from_usize(*local);
                for field in self.field_paths(local) {
                    if let Some(suffix) = field.strip_prefix(fields.as_slice())
                        && !suffix.is_empty()
                        && let Some(value) = self.field_value(local, &field)
                    {
                        arg_fields.push((i + 1, suffix.to_vec(), value.clone()));
                    }
                }
                continue;
            }
            let Some(caller_local) = caller_local else {
                continue;
            };
            let caller_local = *caller_local;
            let mut seen = FxHashSet::default();
            let mut src = caller_local;
            let mut prefix = Vec::new();
            while seen.insert(src) {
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
                match local_source(self.frame_body(), src) {
                    Some(LocalSource::Borrow(base) | LocalSource::Copy(base)) => src = base,
                    Some(LocalSource::Fields(base, mut fields)) => {
                        // Tracing backwards discovers the innermost projection first.
                        fields.append(&mut prefix);
                        prefix = fields;
                        src = base;
                    }
                    None => break,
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
                CallArg::Field { .. } => {
                    if let Some(value) = &projected[index] {
                        self.set_local(local, value.clone());
                        continue;
                    }
                    (Int::fresh_const("opaque_call_arg"), ValueSource::None)
                }
                CallArg::Literal(value) => {
                    let width = self.size_of_ty(ty).saturating_mul(8);
                    let term = if matches!(ty.kind(), rustc_middle::ty::TyKind::Int(_))
                        && (1..=128).contains(&width)
                    {
                        let shift = 128 - width as u32;
                        Int::from_i128(((*value << shift) as i128) >> shift)
                    } else {
                        Int::from_u128(*value)
                    };
                    (term, ValueSource::CallsiteConst)
                }
                CallArg::Symbol(text) => {
                    (Int::new_const(format!("const_{text}")), ValueSource::None)
                }
                CallArg::FieldOffset => {
                    (Int::fresh_const("field_offset"), ValueSource::FieldOffset)
                }
                CallArg::Opaque => (Int::fresh_const("opaque_call_arg"), ValueSource::None),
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
                arg_referent_fields: saved_referent_fields,
                deferred_writes: saved_writes,
            });
    }

    /// Exit an inlined callee: capture the callee's return value, restore the
    /// caller context, and write the return value to the caller's destination.
    fn handle_callee_exit(&mut self, dest: usize) {
        let callee = self.path_state.current_frame.current_def_id;
        let align_source = crate::def_ids::other_api::is_slice_align_to(self.tcx, callee)
            .then(|| self.local_value(Local::from_usize(1)).cloned())
            .flatten();
        self.recover_leaked_owner_shares(callee);
        let ret = self.local_value(Local::from_usize(0)).cloned();
        let ret_inner_uninit = self
            .path_state
            .current_frame
            .local_alloc
            .get(&Local::from_usize(0))
            .is_some_and(|id| self.content(*id).facts.inner_uninit);
        let ret_fields: Vec<(Vec<usize>, VmValue<'tcx>)> = self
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
                self.path_state.inline.arg_referent_fields = saved.arg_referent_fields;
                self.path_state.inline.deferred_field_writes = saved.deferred_writes;
                Some(saved.postcondition_args)
            }
            None => {
                self.path_state.inline.arg_referents.clear();
                self.path_state.inline.arg_referent_fields.clear();
                None
            }
        };
        self.replay_deferred_writes(writes);
        if let Some(mut v) = ret.clone() {
            let dest_ty = self.frame_body().local_decls[Local::from_usize(dest)].ty;
            v.ty = dest_ty;
            self.set_local(Local::from_usize(dest), v);
            self.record_raw_owner_return(Local::from_usize(dest), callee);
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
        if self.execution_status() == super::outcome::ExecutionStatus::Complete
            && let Some(source) = align_source.as_ref()
        {
            self.record_align_to_result_spans(callee, source, Local::from_usize(dest));
        }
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
            if !crate::def_ids::lang_api::matches(
                self.tcx,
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
