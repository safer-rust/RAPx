use crate::compat::MirTerminatorExt as _;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_middle::{
    mir::{
        BasicBlock, BinOp, Body, Local, Operand, Place, Rvalue, StatementKind, Terminator,
        TerminatorKind,
    },
    ty::{EarlyBinder, Instance, Ty, TyKind},
};
use z3::ast::{Ast, Bool, Int};
use z3::{Params, SatResult, Solver};

use super::query_context::QueryContext;
use super::traversal::pointer_query;
use super::{
    InstantiatedBody,
    state::{AllocId, MemoryContent, VmExecutor, VmValue},
};
use crate::compat::{FxHashMap, FxHashSet, Spanned};
use crate::contract::{ContractExpr, RustPredicate};
use crate::limit::{MAX_INLINE_BLOCK_VISITS, MAX_INLINE_DEPTH, MAX_INLINE_MIR_ITEMS};
use crate::util::{mir_utils, resolve};

/// A state, the block that it runs next, the first statement to run there, and
/// the visits of each block.
type InlineWorkItem<'tcx> = (
    VmExecutor<'tcx>,
    BasicBlock,
    usize,
    FxHashMap<BasicBlock, usize>,
);

enum InlineStep<'tcx> {
    Complete(bool),
    TailReturns(Vec<VmExecutor<'tcx>>),
    Fork(Vec<InlineWorkItem<'tcx>>),
    Incomplete,
}

impl<'tcx> VmExecutor<'tcx> {
    pub(crate) fn set_extra_inline_depth(&mut self, depth: usize) {
        self.path_state.inline.extra_inline_depth = depth;
    }

    fn inline_feasibility(&self) -> SatResult {
        let solver = Solver::new();
        let safedrop = self.path_state.memory_events.is_some();
        if safedrop {
            let mut params = Params::new();
            params.set_u32("timeout", crate::limit::SAFEDROP_INLINE_TIMEOUT_MS);
            if solver.set_params(&params).is_err() {
                return SatResult::Unknown;
            }
        }
        if self.path_state.inline.symbolic_generic_const_inline {
            self.assert_path_constraints(&solver);
        } else {
            self.assert_query_constraints(&solver);
        }
        if safedrop {
            // The shared tactic pipeline creates new solvers with separate budgets.
            solver.check()
        } else {
            crate::solver::check_linear_first(&solver)
        }
    }

    pub(crate) fn inline_truncated(&self) -> bool {
        self.path_state.inline.inline_truncated
    }

    fn concrete_array_length(&self, ty: Ty<'tcx>) -> Option<usize> {
        match ty.kind_ref() {
            TyKind::Array(element, len) => len
                .try_to_target_usize(self.tcx)
                .and_then(|length| usize::try_from(length).ok())
                .or_else(|| self.concrete_array_length(*element)),
            TyKind::Slice(element) | TyKind::Ref(_, element, _) | TyKind::RawPtr(element, _) => {
                self.concrete_array_length(*element)
            }
            TyKind::Tuple(fields) => fields
                .iter()
                .filter_map(|field| self.concrete_array_length(field))
                .max(),
            _ => None,
        }
    }

    fn instantiated_array_length(
        &self,
        generic: &Body<'tcx>,
        instance: &Body<'tcx>,
    ) -> Option<usize> {
        generic
            .local_decls
            .iter()
            .zip(instance.local_decls.iter())
            .filter(|(original, _)| mir_utils::has_symbolic_array_length(original.ty))
            .filter_map(|(_, concrete)| self.concrete_array_length(concrete.ty))
            .max()
    }

    fn array_inline_visit_budget(&self) -> Option<usize> {
        let instance = self.instantiated_target_body?;
        let generic = self.tcx.optimized_mir(self.target_def_id);
        if !generic
            .local_decls
            .iter()
            .any(|decl| mir_utils::has_symbolic_array_length(decl.ty))
        {
            return None;
        }
        // Array length only raises the fallback budget; other loops in a callee may run longer.
        Some(
            self.instantiated_array_length(generic, instance)
                .map_or(MAX_INLINE_BLOCK_VISITS, |length| {
                    length.saturating_add(1).max(MAX_INLINE_BLOCK_VISITS)
                }),
        )
    }
    // Preserve pointer provenance for every argument, including non-receiver fields.
    pub(super) fn contract_method_args(
        &self,
        method: DefId,
        args: &[ContractExpr<'tcx>],
        scalar: impl Fn(&ContractExpr<'tcx>) -> Option<Int>,
        value: impl Fn(&ContractExpr<'tcx>) -> Option<VmValue<'tcx>>,
    ) -> Option<Vec<VmValue<'tcx>>> {
        let inputs = self.tcx.fn_sig(method).skip_binder().inputs().skip_binder();
        if inputs.len() != args.len() + 1 {
            return None;
        }
        args.iter()
            .zip(&inputs[1..])
            .map(|(arg, ty)| {
                if ty.is_raw_ptr() {
                    value(arg)
                } else {
                    Some(VmValue::new(scalar(arg)?, *ty))
                }
            })
            .collect()
    }

    pub(crate) fn eval_contract_method(
        &self,
        method: DefId,
        receiver: VmValue<'tcx>,
        receiver_local: Option<Local>,
        args: Vec<VmValue<'tcx>>,
    ) -> Option<Int> {
        if args.is_empty()
            && crate::def_ids::other_api::is_vec_capacity(self.tcx, method)
            && let Some(capacity) = self.eval_vec_capacity(&receiver)
        {
            return Some(capacity);
        }
        if !super::method_cache::stable_contract_query(self.tcx, method)
            && !pointer_query(self.tcx, method)
        {
            return None;
        }
        let sig = self.tcx.fn_sig(method).skip_binder();
        let inputs = sig.inputs().skip_binder();
        if inputs.len() != args.len() + 1 {
            return None;
        }
        let mut values = vec![receiver];
        values.extend(args);
        self.eval_contract_method_paths(method, &values, receiver_local)
    }

    fn eval_vec_capacity(&self, receiver: &VmValue<'tcx>) -> Option<Int> {
        let ty = receiver.ty.peel_refs();
        let elem = crate::analysis::dataflow::call_summary::effects::vec_elem_ty(ty)?;
        let (_, max, _, _) = self.integer_limits(self.tcx.types.usize)?;
        if self.known_size_of_ty(elem) == Some(0) {
            return Some(max);
        }
        let path = self.vec_capacity_path(ty)?;
        let prov = receiver.provenance.as_ref()?;
        if prov.offset.simplify().as_u64() != Some(0) {
            return None;
        }
        let capacity = self
            .load_value(prov.alloc_id, ty, &path)
            .map(|value| value.z3_term.clone())
            .or_else(|| {
                let field_ty = mir_utils::projected_field_ty(self.tcx, ty, &path)?;
                self.load_transparent_field(prov.alloc_id, ty, &path, field_ty)
                    .map(|value| value.z3_term)
            })?;
        Some(self.size_sym_read(elem).eq(0).ite(&max, &capacity))
    }

    fn eval_contract_method_paths(
        &self,
        method: DefId,
        values: &[VmValue<'tcx>],
        receiver_local: Option<Local>,
    ) -> Option<Int> {
        let mut state = self.clone();
        let input_ty = state
            .tcx
            .fn_sig(method)
            .skip_binder()
            .inputs()
            .skip_binder()[0];
        let same_receiver = values[0].ty == input_ty
            || (input_ty.is_raw_ptr()
                && crate::contract::generic_tag_matches(
                    self.tcx,
                    self.path_state.current_frame.typing_owner(),
                    method,
                    &values.iter().map(|v| v.ty).collect::<Vec<_>>(),
                ))
            || matches!((values[0].ty.kind(), input_ty.kind()),
                (TyKind::Ref(_, actual, _), TyKind::Ref(_, expected, _)) if actual == expected);
        let receiver_ref = if same_receiver {
            None
        } else {
            let TyKind::Ref(_, pointee, _) = input_ty.kind_ref() else {
                return None;
            };
            if *pointee != values[0].ty {
                return None;
            }
            let source = receiver_local?;
            // Contract arguments can own the ADT while its getter expects `&self`.
            let mut address = state.address_of_place(&Place::from(source))?;
            address.ty = input_ty;
            Some(address)
        };
        let frame = state.enter_frame(method, None);
        for (index, value) in values.iter().enumerate() {
            let local = Local::from_usize(index + 1);
            state.ensure_local_allocation(local);
            let bound = if index == 0 {
                receiver_ref.clone().unwrap_or_else(|| value.clone())
            } else {
                value.clone()
            };
            state.set_local(local, bound);
        }
        if let Some(source) = receiver_local.filter(|_| receiver_ref.is_none() && input_ty.is_ref())
        {
            for path in self.frame_field_paths(&frame, source) {
                if let Some(value) = self.frame_field_value(&frame, source, &path) {
                    state.set_field_value(Local::from_usize(1), path, value.clone());
                }
            }
        }
        if pointer_query(self.tcx, method) {
            return state.pointer_query_result(method);
        }
        self.contract_returns(state, method, false)
    }

    pub(crate) fn eval_rust_predicate(
        &self,
        predicate: RustPredicate<'_, 'tcx>,
        query: Option<&QueryContext<'tcx>>,
    ) -> Option<Bool> {
        let result = match predicate {
            RustPredicate::Requires {
                function,
                first,
                rest,
            } => {
                let values = std::iter::once(first)
                    .chain(rest)
                    .map(|expr| match (query, expr) {
                        (None, ContractExpr::Place(place)) => {
                            self.bound_contract_place_value(place)
                        }
                        _ => self.eval_contract_expr_to_value(query, expr),
                    })
                    .collect::<Option<Vec<_>>>()?;
                self.predicate_returns(self.clone(), function, values)?
            }
            RustPredicate::Ensures { function } => self.eval_rust_postcondition(function)?,
        };
        Some(result.eq(1))
    }

    fn eval_rust_postcondition(&self, predicate: DefId) -> Option<Int> {
        let mut inputs = self
            .path_state
            .constraints
            .predicate_inputs
            .as_deref()?
            .to_vec();
        let body = self.tcx.optimized_mir(predicate);
        if inputs.len() + 1 != body.arg_count || self.current_def_id() != self.target_def_id {
            return None;
        }
        let mut state = self.clone();
        let mut result = state.address_of_place(&Place::from(rustc_middle::mir::RETURN_PLACE))?;
        result.ty = body.local_decls[Local::from_usize(body.arg_count)].ty;
        inputs.push(result);
        self.predicate_returns(state, predicate, inputs)
    }

    fn predicate_returns(
        &self,
        mut state: Self,
        predicate: DefId,
        values: Vec<VmValue<'tcx>>,
    ) -> Option<Int> {
        if values.len() != self.tcx.optimized_mir(predicate).arg_count {
            return None;
        }
        state.enter_frame(predicate, None);
        for (i, value) in values.into_iter().enumerate() {
            let local = Local::from_usize(i + 1);
            state.ensure_local_allocation(local);
            state.set_local(local, value);
        }
        self.contract_returns(state, predicate, true)
    }

    fn contract_returns(&self, state: Self, method: DefId, predicate: bool) -> Option<Int> {
        let baseline = state.path_state.constraints.assertions.len();
        let body = self.tcx.optimized_mir(method);
        let mut pending = vec![(state, BasicBlock::from_usize(0), FxHashSet::default())];
        let mut returns = Vec::new();
        let mut explored = 0;
        while let Some((mut state, block, mut visited)) = pending.pop() {
            if crate::limit::verify_budget_expired() {
                return None;
            }
            if explored >= crate::limit::CONTRACT_RETURN_VISITS || !visited.insert(block) {
                return None;
            }
            explored += 1;
            let data = &body.basic_blocks[block];
            for statement in &data.statements {
                // Simplification can remove rustc's remainder assertion. Prove
                // definedness here too, before projecting the expression.
                if predicate
                    && let StatementKind::Assign(assign) = &statement.kind
                    && let Rvalue::BinaryOp(BinOp::Rem, args) = &assign.1
                {
                    let dest = assign.0.as_local()?;
                    let ty = body.local_decls[dest].ty;
                    let divisor = state.value_of_operand(&args.1).z3_term;
                    if !matches!(ty.kind(), TyKind::Uint(_))
                        || !state
                            .path_implies_with(&divisor.gt(0), crate::solver::check_range_probe)
                    {
                        return None;
                    }
                    let term = state.value_of_operand(&args.0).z3_term.modulo(&divisor);
                    state.set_local(dest, VmValue::new(term, ty));
                    continue;
                }
                crate::vm::mir_rules::exec_contract_method_statement(&mut state, statement);
            }
            let terminator = &data.rapx_terminator();
            match &terminator.kind {
                TerminatorKind::Return => {
                    if state.path_state.diagnostics.is_unsupported()
                        || state.path_state.diagnostics.has_incomplete_inline_branch()
                    {
                        return None;
                    }
                    let term = state.local_value(Local::from_usize(0))?.z3_term.clone();
                    let constraints = &state.path_state.constraints.assertions[baseline..];
                    let guard = Bool::and(&constraints.iter().collect::<Vec<_>>());
                    returns.push((guard, term));
                }
                TerminatorKind::Goto { target, .. } => pending.push((state, *target, visited)),
                TerminatorKind::Assert {
                    cond,
                    expected,
                    target,
                    ..
                } if predicate => {
                    let ok = state
                        .value_of_operand(cond)
                        .z3_term
                        .eq(u64::from(*expected));
                    if !state.path_implies_with(&ok, crate::solver::check_range_probe) {
                        return None;
                    }
                    pending.push((state, *target, visited));
                }
                TerminatorKind::SwitchInt { targets, .. } => {
                    let mut seen_targets = FxHashSet::default();
                    for target in targets
                        .all_targets()
                        .iter()
                        .copied()
                        .filter(|target| seen_targets.insert(*target))
                    {
                        let mut branch = state.clone();
                        if crate::vm::mir_rules::exec_terminator(
                            &mut branch,
                            terminator,
                            Some(target),
                        )
                        .continues()
                        {
                            pending.push((branch, target, visited.clone()));
                        }
                    }
                }
                TerminatorKind::Call {
                    func,
                    args,
                    destination,
                    target: Some(next),
                    ..
                } => {
                    let helper = mir_utils::dep_callee_def_id(func)?;
                    let term = if crate::def_ids::diagnostic_api::is_ptr_is_null(self.tcx, helper) {
                        let [arg] = &args[..] else {
                            return None;
                        };
                        let ptr = state.value_of_operand(&arg.node);
                        ptr.z3_term.eq(0).ite(&Int::from_u64(1), &Int::from_u64(0))
                    } else if predicate {
                        let inputs = args
                            .iter()
                            .map(|arg| state.value_of_operand(&arg.node))
                            .collect();
                        state.predicate_returns(state.clone(), helper, inputs)?
                    } else {
                        return None;
                    };
                    let ty = body.local_decls[destination.local].ty;
                    state.ensure_local_allocation(destination.local);
                    state.set_local(destination.local, VmValue::new(term, ty));
                    pending.push((state, *next, visited));
                }
                TerminatorKind::Unreachable => {}
                _ => return None,
            }
        }
        if returns.is_empty() {
            return None;
        }
        let guards: Vec<&Bool> = returns.iter().map(|(guard, _)| guard).collect();
        let coverage = Bool::or(&guards);
        let solver = Solver::new();
        self.assert_all(&solver);
        solver.assert(&coverage.not());
        if crate::solver::check(&solver) != SatResult::Unsat {
            return None;
        }
        let mut result = None;
        for (guard, term) in returns.into_iter().rev() {
            result = Some(match result {
                Some(other) => guard.ite(&term, &other),
                None => term,
            });
        }
        result
    }

    /// Recursively execute a callee's MIR body inline.
    ///
    /// Binds the caller's argument values to the callee's parameters,
    /// executes the callee's MIR, and writes the return value to
    /// the caller's destination local. Returns whether the call may return.
    pub(super) fn exec_inline_call(
        &mut self,
        callee_def_id: DefId,
        instance: Option<(Instance<'tcx>, DefId)>,
        call_args: &[Spanned<Operand<'tcx>>],
        arg_values: &[VmValue<'tcx>],
        caller_arg_locals: &[Option<Local>],
        dest: Local,
    ) -> bool {
        if self.path_state.inline.inline_depth
            >= MAX_INLINE_DEPTH.saturating_add(self.path_state.inline.extra_inline_depth)
        {
            // Keep an unknown return value and stop replaying this path after
            // the call; reachable checks report incomplete inlining.
            let dest_ty = self.frame_body().local_decls[dest].ty;
            let truncated_term = Int::fresh_const("inline_truncated");
            self.path_state.inline.inline_truncated = true;
            self.set_local(dest, VmValue::new(truncated_term, dest_ty));
            return true;
        }
        let instantiated_body = if let Some((instance, typing_owner)) = instance {
            let caller = self.path_state.current_frame.current_def_id;
            // Beyond the immediate caller, symbolic consts are supported for array replay.
            if resolve::has_unresolved_const_args(self.tcx, typing_owner, instance.args)
                || (typing_owner != caller
                    && resolve::has_unresolved_const_args(self.tcx, caller, instance.args)
                    && !instance
                        .args
                        .types()
                        .any(mir_utils::has_symbolic_array_length)
                    && !self
                        .frame_body()
                        .local_decls
                        .iter()
                        .any(|decl| mir_utils::has_symbolic_array_length(decl.ty)))
            {
                self.record_missing_mir(callee_def_id);
                return true;
            }
            let body = self.tcx.optimized_mir(callee_def_id).clone();
            let Ok(body) = instance.try_instantiate_mir_and_normalize_erasing_regions(
                self.tcx,
                crate::compat::typing_env_post_analysis(self.tcx, typing_owner),
                EarlyBinder::bind(self.tcx, body),
            ) else {
                self.record_missing_mir(callee_def_id);
                return true;
            };
            Some(InstantiatedBody {
                body: self.tcx.arena.alloc(body),
                typing_owner,
            })
        } else {
            None
        };
        // RustCall passes the closure and a tuple, while closure MIR has one
        // local per tuple element after the closure environment.
        let mut normalized_args = None;
        if self.tcx.def_kind(callee_def_id) == DefKind::Closure
            && arg_values.len() == 2
            && let TyKind::Tuple(fields) = arg_values[1].ty.kind_ref()
        {
            let tuple_local = caller_arg_locals.get(1).copied().flatten();
            let mut values = vec![arg_values[0].clone()];
            let mut locals = vec![caller_arg_locals.first().copied().flatten()];
            for (index, ty) in fields.iter().enumerate() {
                let value = tuple_local
                    .and_then(|local| self.field_value(local, &[index]).cloned())
                    .filter(|value| value.ty == ty)
                    .unwrap_or_else(|| VmValue::new(Int::fresh_const("rust_call_arg"), ty));
                values.push(value);
                locals.push(None);
            }
            normalized_args = Some((values, locals));
        }
        let (arg_values, caller_arg_locals) = normalized_args
            .as_ref()
            .map_or((arg_values, caller_arg_locals), |(values, locals)| {
                (values.as_slice(), locals.as_slice())
            });
        let body = instantiated_body
            .map_or_else(|| self.tcx.optimized_mir(callee_def_id), |body| body.body);
        if arg_values.len() != body.arg_count {
            self.record_unsupported_effect("inline argument count differs from callee MIR");
            let dest_ty = self.frame_body().local_decls[dest].ty;
            self.set_local(
                dest,
                VmValue::new(Int::fresh_const("inline_result"), dest_ty),
            );
            return true;
        }
        let before_inline = self.clone();
        self.path_state.inline.inline_depth += 1;
        self.path_state.inline.symbolic_generic_const_inline |=
            instance.is_some_and(|(instance, _)| {
                instance.args.types().any(mir_utils::ty_has_type_param)
                    && mir_utils::has_generic_const_call_argument(self.tcx, callee_def_id)
            });

        // Resolve each arg's referent local (for `&self`/`&mut self` reborrow
        // temps) *before* the caller's address map is saved away, so that
        // `exec_assign` can resolve `(*self).field = val` writes back to the
        // caller's referent while the callee executes.
        let caller_local_count = self.frame_body().local_decls.len();
        let resolved_arg_referents: Vec<Option<Local>> = arg_values
            .iter()
            .enumerate()
            .map(|(index, value)| {
                if let super::state::ValueSource::FieldBorrow { base, .. } = &value.source {
                    return Some(*base);
                }
                let arg_local = caller_arg_locals.get(index).copied().flatten();
                let address_referent = self.find_local_by_address(&value.z3_term);
                let borrow_referent =
                    arg_local.and_then(|local| self.find_whole_borrow_referent(local));
                let referent = if address_referent == arg_local {
                    borrow_referent.or(address_referent)
                } else {
                    address_referent.or(borrow_referent)
                };
                referent.or_else(|| {
                    let local = caller_arg_locals.get(index).copied().flatten()?;
                    local
                        .as_usize()
                        .checked_sub(1)
                        .and_then(|index| self.path_state.inline.arg_referents.get(index))
                        .copied()
                        .flatten()?;
                    let provenance = value.provenance_alloc_id()?;
                    (self
                        .local_value(local)
                        .and_then(VmValue::provenance_alloc_id)
                        == Some(provenance))
                    .then_some(local)
                })
            })
            .collect();
        if resolved_arg_referents
            .iter()
            .flatten()
            .any(|local| local.as_usize() >= caller_local_count)
        {
            self.path_state.diagnostics.mark_unsupported();
        }
        let inline_arg_referents: Vec<Option<Local>> = resolved_arg_referents
            .into_iter()
            .map(|local| local.filter(|local| local.as_usize() < caller_local_count))
            .collect();
        let inline_arg_referent_fields: Vec<Option<Vec<usize>>> = arg_values
            .iter()
            .zip(&inline_arg_referents)
            .enumerate()
            .map(|(index, (value, referent))| {
                referent.map(|_| match &value.source {
                    super::state::ValueSource::FieldBorrow { base, fields }
                        if caller_arg_locals.get(index).copied().flatten() != Some(*base) =>
                    {
                        fields.clone()
                    }
                    _ => Vec::new(),
                })
            })
            .collect();
        let caller_referents = inline_arg_referents.clone();
        // Whole-place reborrow referents, resolved from the *caller's* MIR
        // before the body is switched to the callee (used to propagate the
        // referent's struct fields into the callee for `old = self.ptr`).
        let reborrow_referents: Vec<Option<Local>> = caller_arg_locals
            .iter()
            .map(|arg_opt| arg_opt.and_then(|a| self.find_whole_borrow_referent(a)))
            .collect();
        let arg_inner_uninit: Vec<bool> = caller_arg_locals
            .iter()
            .map(|arg| {
                arg.and_then(|local| self.path_state.current_frame.local_alloc.get(&local))
                    .is_some_and(|id| self.content(*id).facts.inner_uninit)
            })
            .collect();
        let frame = self.enter_frame(callee_def_id, instantiated_body);
        let saved_inline_arg_referents = std::mem::replace(
            &mut self.path_state.inline.arg_referents,
            inline_arg_referents,
        );
        let saved_inline_arg_referent_fields = std::mem::replace(
            &mut self.path_state.inline.arg_referent_fields,
            inline_arg_referent_fields,
        );
        let saved_deferred_field_writes =
            std::mem::take(&mut self.path_state.inline.deferred_field_writes);

        for (i, arg_val) in arg_values.iter().enumerate() {
            let callee_local = Local::from_usize(i + 1);
            self.ensure_local_allocation(callee_local);
            let mut arg_val = arg_val.clone();
            if let super::state::ValueSource::FieldBorrow { base, fields } = &mut arg_val.source {
                // The caller projection is already saved in arg_referent_fields.
                // Subsequent reborrows start at the callee parameter.
                fields.clear();
                *base = callee_local;
            }
            if normalized_args.is_none()
                && let Some(arg) = call_args.get(i)
                && matches!(arg.node, Operand::Constant(_))
            {
                self.try_materialize_const_bytes(&mut arg_val, &arg.node);
            }
            self.set_local(callee_local, arg_val);
            if arg_inner_uninit.get(i) == Some(&true)
                && let Some(&id) = self.path_state.current_frame.local_alloc.get(&callee_local)
            {
                self.content_mut(id).facts.inner_uninit = true;
            }
            if normalized_args.is_none()
                && let Some(Operand::Constant(constant)) = call_args.get(i).map(|arg| &arg.node)
            {
                self.materialize_const_adt(callee_local, &constant.const_);
            }
        }

        // Propagate the caller arg locals' field values into the callee context
        // so that the inline body can access struct fields (e.g. Iter::ptr /
        // end_or_len for len/is_empty computations).
        for (i, caller_arg_opt) in caller_arg_locals.iter().enumerate() {
            let callee_param = Local::from_usize(i + 1);
            let Some(caller_arg) = caller_arg_opt else {
                continue;
            };
            // A whole-place reborrow (`_7 = &mut (*_1)`) shares the referent's
            // struct fields; when the reborrow temp's own assignment was pruned,
            // propagate the referent's fields so `self.ptr` resolves in the
            // callee (Iter::next).  Excludes field reborrows.
            let mut source_locals = vec![*caller_arg];
            if let Some(r) = reborrow_referents.get(i).copied().flatten()
                && r != *caller_arg
            {
                source_locals.push(r);
            }
            for src in source_locals {
                let caller_field_keys: Vec<Vec<usize>> = self.frame_field_paths(&frame, src);
                for fields in caller_field_keys {
                    if let Some(fv) = self.frame_field_value(&frame, src, &fields).cloned() {
                        self.set_field_value(callee_param, fields, fv);
                    }
                }
            }
        }

        let pre_uninit: Vec<AllocId> = caller_referents
            .iter()
            .flatten()
            .filter(|local| {
                crate::def_ids::strips_to_maybe_uninit(
                    before_inline.frame_body().local_decls[**local].ty,
                )
            })
            .filter_map(|local| {
                before_inline
                    .path_state
                    .current_frame
                    .local_alloc
                    .get(local)
                    .copied()
            })
            .filter(|id| before_inline.allocation_needs_write(*id))
            .collect();
        let may_recurse = self.frame_body().basic_blocks.iter().any(|block| {
            let (TerminatorKind::Call { func, .. } | TerminatorKind::TailCall { func, .. }) =
                &block.rapx_terminator().kind
            else {
                return false;
            };
            resolve::resolve_callee_def_id(self.tcx, callee_def_id, func) == Some(callee_def_id)
        });
        let mut returns = self.inline_execute_body(&pre_uninit);
        let return_ty = self.frame_body().local_decls[Local::from_usize(0)].ty;
        if crate::util::mir_utils::layout_of_ty(self.tcx, callee_def_id, return_ty)
            .is_some_and(|layout| layout.size.bytes() == 0)
            && let Some(states) = returns.as_mut()
        {
            for state in states {
                if state.local_value(Local::from_usize(0)).is_none() {
                    let term = Int::fresh_const("zst_return");
                    state.set_local(Local::from_usize(0), VmValue::new(term, return_ty));
                }
            }
        }
        if returns.as_ref().is_none_or(|states| {
            states
                .iter()
                .any(|state| state.local_value(Local::from_usize(0)).is_none())
        }) {
            let witnessed: Vec<_> = self
                .path_state
                .mem_units
                .iter()
                .enumerate()
                .filter_map(|(index, unit)| {
                    unit.content
                        .facts
                        .may_be_uninit()
                        .then(|| (AllocId(index), unit.content.facts.invalidated.clone()))
                })
                .collect();
            let explored_diagnostics = self.path_state.diagnostics.clone();
            *self = before_inline;
            for (id, invalidated) in witnessed {
                if let Some(unit) = self.path_state.mem_units.get_mut(id.0) {
                    unit.content.facts.invalidated.merge(&invalidated);
                }
            }
            self.path_state
                .diagnostics
                .merge_inline_fallback(&explored_diagnostics);
            let dest_ty = self.frame_body().local_decls[dest].ty;
            let unknown_term = Int::fresh_const("inline_branch_unknown");
            if may_recurse || self.path_state.memory_events.is_some() {
                self.path_state.inline.inline_truncated = true;
            }
            self.set_local(dest, VmValue::new(unknown_term, dest_ty));
            let mut unknown_effect = matches!(
                self.tcx.def_kind(callee_def_id),
                DefKind::Fn | DefKind::AssocFn
            ) && self.tcx.fn_sig(callee_def_id).skip_binder().safety()
                == rustc_hir::Safety::Unsafe;
            for (arg, referent) in arg_values.iter().zip(&caller_referents) {
                match arg.ty.kind() {
                    TyKind::Bool
                    | TyKind::Char
                    | TyKind::Int(_)
                    | TyKind::Uint(_)
                    | TyKind::Float(_) => {}
                    TyKind::Ref(..) | TyKind::RawPtr(..) => {
                        if let Some(local) = referent {
                            self.forget_inline_referent(*local);
                        } else {
                            unknown_effect = true;
                        }
                    }
                    _ => unknown_effect = true,
                }
            }
            self.track_unknown_call(dest, arg_values, caller_arg_locals);
            self.path_state
                .diagnostics
                .mark_unsupported_if(unknown_effect);
            return true;
        }
        let mut completed = Vec::new();
        for mut state in returns.unwrap() {
            state.recover_leaked_owner_shares(callee_def_id);
            let return_val = state.local_value(Local::from_usize(0)).cloned();
            let return_inner_uninit = state
                .path_state
                .current_frame
                .local_alloc
                .get(&Local::from_usize(0))
                .is_some_and(|id| state.content(*id).facts.inner_uninit);
            let return_fields: Vec<_> = state
                .field_paths(Local::from_usize(0))
                .into_iter()
                .filter_map(|path| {
                    state
                        .field_value(Local::from_usize(0), &path)
                        .cloned()
                        .map(|val| (path, val))
                })
                .collect();
            state.path_state.current_frame = frame.clone();
            let writes = std::mem::take(&mut state.path_state.inline.deferred_field_writes);
            state.path_state.inline.arg_referents = saved_inline_arg_referents.clone();
            state.path_state.inline.arg_referent_fields = saved_inline_arg_referent_fields.clone();
            state.path_state.inline.deferred_field_writes = saved_deferred_field_writes.clone();
            state.replay_deferred_writes(writes);
            let mut val = return_val.unwrap();
            let dest_ty = state.frame_body().local_decls[dest].ty;
            val.ty = dest_ty;
            state.set_local(dest, val);
            if return_inner_uninit
                && let Some(&dest_id) = state.path_state.current_frame.local_alloc.get(&dest)
            {
                state.content_mut(dest_id).facts.inner_uninit = true;
            }
            for (path, fv) in return_fields {
                state.set_field_value(dest, path, fv);
            }
            state.materialize_slice_ref_return(dest);
            if let Some(dest_alloc_id) = state
                .path_state
                .current_frame
                .local_alloc
                .get(&dest)
                .copied()
            {
                state.content_mut(dest_alloc_id).facts.init = true;
            }
            state.path_state.inline.inline_depth -= 1;
            state.path_state.inline.symbolic_generic_const_inline = before_inline
                .path_state
                .inline
                .symbolic_generic_const_inline;
            completed.push(state);
        }
        if completed.is_empty() {
            *self = before_inline;
            return false;
        }
        *self = completed.remove(0);
        self.path_state
            .inline
            .pending_states
            .extend(completed.into_iter().map(Box::new));
        true
    }

    fn forget_inline_referent(&mut self, local: Local) {
        let Some(alloc_id) = self
            .path_state
            .current_frame
            .local_alloc
            .get(&local)
            .copied()
        else {
            self.path_state.diagnostics.mark_unsupported();
            return;
        };
        if self.content(alloc_id).facts.may_be_uninit() {
            return;
        }
        let prior = self.local_value(local).cloned();
        *self.content_mut(alloc_id) = MemoryContent::default();
        let ty = self.frame_body().local_decls[local].ty;
        let unknown_term = Int::fresh_const("inline_write_unknown");
        let mut unknown = VmValue::new(unknown_term, ty);
        if let Some(prior) = prior
            && prior.provenance_alloc_id() == Some(alloc_id)
        {
            unknown.provenance = prior.provenance;
        }
        self.set_local(local, unknown);
    }

    // TailCall writes directly to RETURN_PLACE. There is no successor block
    // to collect the callee's primary or alternative return states.
    fn inline_tail_returns(&mut self, term: &Terminator<'tcx>) -> Option<Vec<Self>> {
        let viable = crate::vm::mir_rules::exec_terminator(self, term, None).continues();
        let alternatives = std::mem::take(&mut self.path_state.inline.pending_states);
        let mut returns = Vec::new();
        for state in viable
            .then(|| self.clone())
            .into_iter()
            .chain(alternatives.into_iter().map(|state| *state))
        {
            match state.inline_feasibility() {
                SatResult::Sat => returns.push(state),
                SatResult::Unknown => return None,
                SatResult::Unsat => {}
            }
        }
        Some(returns)
    }

    fn inline_execute_body(&mut self, pre_uninit: &[AllocId]) -> Option<Vec<Self>> {
        match self.inline_execute_single() {
            InlineStep::TailReturns(states) => Some(states),
            InlineStep::Complete(true) => Some(vec![self.clone()]),
            InlineStep::Complete(false) => Some(Vec::new()),
            InlineStep::Fork(pending) => self.inline_execute_branches(pre_uninit, pending),
            InlineStep::Incomplete => None,
        }
    }

    fn inline_execute_single(&mut self) -> InlineStep<'tcx> {
        let array_limit = self.array_inline_visit_budget();
        let visit_limit = array_limit.unwrap_or(1);
        let mut visited = FxHashMap::default();
        let mut queue = vec![BasicBlock::from_usize(0)];
        let mut returned = false;
        let mut mir_items = 0usize;
        while let Some(block) = queue.pop() {
            if crate::limit::verify_budget_expired() {
                return InlineStep::Incomplete;
            }
            let visits = visited.entry(block).or_insert(0);
            *visits += 1;
            if *visits > visit_limit {
                if array_limit.is_some() {
                    return InlineStep::Incomplete;
                }
                continue;
            }
            let bb_data = &self.frame_body().basic_blocks[block];
            mir_items = mir_items.saturating_add(bb_data.statements.len() + 1);
            if self.path_state.memory_events.is_some() && mir_items > MAX_INLINE_MIR_ITEMS {
                return InlineStep::Incomplete;
            }
            for stmt in &bb_data.statements {
                crate::vm::mir_rules::exec_statement(self, stmt);
            }
            if !self.path_state.inline.pending_states.is_empty() {
                let end = bb_data.statements.len();
                return InlineStep::Fork(
                    self.clone()
                        .into_alternatives()
                        .into_iter()
                        .map(|state| (state, block, end, visited.clone()))
                        .collect(),
                );
            }
            let terminator = &bb_data.rapx_terminator();
            match &terminator.kind {
                TerminatorKind::Goto { target, .. } => queue.push(*target),
                TerminatorKind::Return => returned = true,
                TerminatorKind::TailCall { .. } => {
                    return self
                        .inline_tail_returns(terminator)
                        .map_or(InlineStep::Incomplete, InlineStep::TailReturns);
                }
                TerminatorKind::Assert { target, .. } => {
                    if crate::vm::mir_rules::exec_terminator(self, terminator, None).continues() {
                        queue.push(*target);
                    }
                }
                TerminatorKind::SwitchInt { discr, targets } => {
                    if let Some(target) = super::mir_rules::forced_inline_switch_target(
                        self,
                        self.frame_body(),
                        discr,
                        targets,
                    ) {
                        queue.push(target);
                        continue;
                    }
                    if mir_utils::switch_targets_unreachable(self.tcx, self.frame_body(), targets) {
                        queue.push(targets.otherwise());
                        continue;
                    }
                    let mut feasible = Vec::new();
                    let mut seen_targets = FxHashSet::default();
                    for target in targets
                        .all_targets()
                        .iter()
                        .copied()
                        .filter(|target| seen_targets.insert(*target))
                    {
                        let mut candidate = self.clone();
                        if !crate::vm::mir_rules::exec_terminator(
                            &mut candidate,
                            terminator,
                            Some(target),
                        )
                        .continues()
                        {
                            continue;
                        }
                        match candidate.inline_feasibility() {
                            SatResult::Sat => feasible.push((target, candidate)),
                            SatResult::Unknown => return InlineStep::Incomplete,
                            SatResult::Unsat => {}
                        }
                    }
                    if feasible.is_empty() {
                        return InlineStep::Complete(false);
                    }
                    if feasible.len() > 1 {
                        return InlineStep::Fork(
                            feasible
                                .into_iter()
                                .map(|(target, state)| (state, target, 0, visited.clone()))
                                .collect(),
                        );
                    }
                    let (target, state) = feasible.pop().unwrap();
                    *self = state;
                    queue.push(target);
                }
                TerminatorKind::Call { target, .. } => {
                    let viable =
                        crate::vm::mir_rules::exec_terminator(self, terminator, None).continues();
                    if !self.path_state.inline.pending_states.is_empty() {
                        let Some(target) = target else {
                            return InlineStep::Complete(false);
                        };
                        let mut states = std::mem::take(&mut self.path_state.inline.pending_states)
                            .into_iter()
                            .map(|state| (*state, *target, 0, visited.clone()))
                            .collect::<Vec<_>>();
                        if viable {
                            states.push((self.clone(), *target, 0, visited));
                        }
                        return InlineStep::Fork(states);
                    }
                    if !viable {
                        return InlineStep::Complete(false);
                    }
                    if let Some(target) = target {
                        queue.push(*target);
                    }
                }
                TerminatorKind::Drop { target, .. } => {
                    if crate::vm::mir_rules::exec_terminator(self, terminator, None).continues() {
                        queue.push(*target);
                    }
                }
                _ => {
                    if !crate::vm::mir_rules::exec_terminator(self, terminator, None).continues() {
                        return InlineStep::Complete(false);
                    }
                }
            }
        }
        InlineStep::Complete(returned)
    }

    fn inline_execute_branches(
        &mut self,
        pre_uninit: &[AllocId],
        mut pending: Vec<InlineWorkItem<'tcx>>,
    ) -> Option<Vec<Self>> {
        let array_limit = self.array_inline_visit_budget();
        let visit_limit = array_limit.unwrap_or(1);
        let mut returns = Vec::new();
        let mut mir_items = 0usize;
        while let Some((mut state, block, start, mut visited)) = pending.pop() {
            let visits = visited.entry(block).or_insert(0);
            // A state that resumes inside a block has already counted this visit.
            *visits += usize::from(start == 0);
            if *visits > visit_limit {
                if array_limit.is_some() {
                    return None;
                }
                continue;
            }
            let bb_data = &state.frame_body().basic_blocks[block];
            mir_items = mir_items.saturating_add(bb_data.statements.len() + 1);
            if state.path_state.memory_events.is_some() && mir_items > MAX_INLINE_MIR_ITEMS {
                return None;
            }
            for stmt in &bb_data.statements[start..] {
                crate::vm::mir_rules::exec_statement(&mut state, stmt);
            }
            if !state.path_state.inline.pending_states.is_empty() {
                let end = bb_data.statements.len();
                pending.extend(
                    state
                        .into_alternatives()
                        .into_iter()
                        .map(|state| (state, block, end, visited.clone())),
                );
                continue;
            }
            let terminator = &bb_data.rapx_terminator();
            match &terminator.kind {
                TerminatorKind::Goto { target, .. } => pending.push((state, *target, 0, visited)),
                TerminatorKind::TailCall { .. } => {
                    returns.extend(state.inline_tail_returns(terminator)?)
                }
                TerminatorKind::Return => match state.inline_feasibility() {
                    SatResult::Sat => returns.push(state),
                    SatResult::Unknown => return None,
                    SatResult::Unsat => {}
                },
                TerminatorKind::Assert { target, .. } => {
                    if crate::vm::mir_rules::exec_terminator(&mut state, terminator, None)
                        .continues()
                    {
                        pending.push((state, *target, 0, visited));
                    }
                }
                TerminatorKind::SwitchInt { discr, targets } => {
                    if let Some(target) = super::mir_rules::forced_inline_switch_target(
                        &state,
                        state.frame_body(),
                        discr,
                        targets,
                    ) {
                        pending.push((state, target, 0, visited));
                        continue;
                    }
                    if mir_utils::switch_targets_unreachable(state.tcx, state.frame_body(), targets)
                    {
                        pending.push((state, targets.otherwise(), 0, visited));
                        continue;
                    }
                    let mut seen_targets = FxHashSet::default();
                    for target in targets
                        .all_targets()
                        .iter()
                        .copied()
                        .filter(|target| seen_targets.insert(*target))
                    {
                        let mut candidate = state.clone();
                        if !crate::vm::mir_rules::exec_terminator(
                            &mut candidate,
                            terminator,
                            Some(target),
                        )
                        .continues()
                        {
                            continue;
                        }
                        match candidate.inline_feasibility() {
                            SatResult::Sat => pending.push((candidate, target, 0, visited.clone())),
                            SatResult::Unknown => return None,
                            SatResult::Unsat => {}
                        }
                    }
                    if pre_uninit
                        .iter()
                        .any(|id| state.allocation_needs_write(*id))
                    {
                        let witness = state.find_uninit_witness(terminator, pre_uninit);
                        if !witness.is_empty() {
                            for id in witness {
                                self.content_mut(id).facts.invalidated.invalidate_all();
                            }
                            return None;
                        }
                    }
                }
                TerminatorKind::Call { target, .. } => {
                    let viable =
                        crate::vm::mir_rules::exec_terminator(&mut state, terminator, None)
                            .continues();
                    if let Some(target) = target {
                        for alternative in
                            std::mem::take(&mut state.path_state.inline.pending_states)
                        {
                            pending.push((*alternative, *target, 0, visited.clone()));
                        }
                        if viable {
                            pending.push((state, *target, 0, visited));
                        }
                    }
                }
                TerminatorKind::Drop { target, .. } => {
                    if crate::vm::mir_rules::exec_terminator(&mut state, terminator, None)
                        .continues()
                    {
                        pending.push((state, *target, 0, visited));
                    }
                }
                _ => {
                    let _ = crate::vm::mir_rules::exec_terminator(&mut state, terminator, None);
                }
            }
        }
        Some(returns)
    }

    fn find_uninit_witness(
        &self,
        switch: &Terminator<'tcx>,
        candidates: &[AllocId],
    ) -> FxHashSet<AllocId> {
        let TerminatorKind::SwitchInt { targets, .. } = &switch.kind else {
            return FxHashSet::default();
        };
        if candidates.is_empty() {
            return FxHashSet::default();
        }
        let mut found = FxHashSet::default();
        let mut stack = Vec::new();
        let mut seen_targets = FxHashSet::default();
        for target in targets
            .all_targets()
            .iter()
            .copied()
            .filter(|target| seen_targets.insert(*target))
        {
            let mut state = self.clone();
            if crate::vm::mir_rules::exec_terminator(&mut state, switch, Some(target)).continues() {
                stack.push((state, target, FxHashSet::default()));
            }
        }
        let mut explored = 0;
        while let Some((mut state, block, mut visited)) = stack.pop() {
            if crate::limit::verify_budget_expired() {
                break;
            }
            if explored >= crate::limit::UNINIT_WITNESS_VISITS || !visited.insert(block) {
                continue;
            }
            explored += 1;
            let data = &state.frame_body().basic_blocks[block];
            for statement in &data.statements {
                crate::vm::mir_rules::exec_statement(&mut state, statement);
            }
            let terminator = &data.rapx_terminator();
            match &terminator.kind {
                TerminatorKind::Return => {
                    let solver = Solver::new();
                    state.assert_all(&solver);
                    if crate::solver::check(&solver) == SatResult::Sat {
                        for id in candidates {
                            if state.allocation_needs_write(*id) {
                                found.insert(*id);
                            }
                        }
                    }
                    if found.len() == candidates.len() {
                        break;
                    }
                }
                TerminatorKind::Goto { target, .. } => stack.push((state, *target, visited)),
                TerminatorKind::SwitchInt { targets, .. } => {
                    let mut seen_targets = FxHashSet::default();
                    for target in targets
                        .all_targets()
                        .iter()
                        .copied()
                        .filter(|target| seen_targets.insert(*target))
                    {
                        let mut branch = state.clone();
                        if crate::vm::mir_rules::exec_terminator(
                            &mut branch,
                            terminator,
                            Some(target),
                        )
                        .continues()
                        {
                            stack.push((branch, target, visited.clone()));
                        }
                    }
                }
                TerminatorKind::Assert { target, .. } => {
                    if crate::vm::mir_rules::exec_terminator(&mut state, terminator, None)
                        .continues()
                    {
                        stack.push((state, *target, visited));
                    }
                }
                TerminatorKind::Call {
                    func,
                    target: Some(target),
                    ..
                } => {
                    let callee = resolve::resolve_callee_def_id(
                        state.tcx,
                        state.path_state.current_frame.current_def_id,
                        func,
                    );
                    if callee.is_some_and(|def_id| state.tcx.is_mir_available(def_id)) {
                        let incomplete =
                            state.path_state.diagnostics.has_incomplete_inline_branch();
                        let viable =
                            crate::vm::mir_rules::exec_terminator(&mut state, terminator, None)
                                .continues();
                        if viable
                            && !state.path_state.diagnostics.is_unsupported()
                            && state.path_state.diagnostics.has_incomplete_inline_branch()
                                == incomplete
                            && !state.path_state.inline.inline_truncated
                        {
                            stack.push((state, *target, visited));
                        }
                    }
                }
                _ => {}
            }
        }
        found
    }

    fn allocation_needs_write(&self, id: AllocId) -> bool {
        let facts = &self.content(id).facts;
        !facts.init || (facts.inner_uninit && facts.written_pointee_ty.is_none())
    }

    pub(crate) fn replay_deferred_writes(
        &mut self,
        writes: Vec<(Local, Vec<usize>, VmValue<'tcx>)>,
    ) {
        for (local, path, value) in writes {
            let arg_idx = local.as_usize().checked_sub(1);
            let outer_referent = arg_idx
                .and_then(|i| {
                    self.path_state
                        .inline
                        .arg_referents
                        .get(i)
                        .copied()
                        .flatten()
                })
                .filter(|_| {
                    matches!(
                        self.frame_body().local_decls[local].ty.kind(),
                        TyKind::Ref(..) | TyKind::RawPtr(..)
                    )
                });
            if let Some(referent) = outer_referent {
                let Some(prefix) = arg_idx
                    .and_then(|i| self.path_state.inline.arg_referent_fields.get(i))
                    .and_then(Option::as_ref)
                else {
                    self.record_unsupported_effect("missing inline borrow projection");
                    continue;
                };
                let outer_path = prefix.iter().chain(&path).copied().collect();
                // The restored frame may read this field before it returns.
                // Its parameter stores the pointee's fields relative to the
                // borrow, while the outer caller needs the full projection.
                if !path.is_empty() {
                    self.write_local_path(local, path, value.clone());
                }
                self.path_state
                    .inline
                    .deferred_field_writes
                    .push((referent, outer_path, value));
            } else {
                self.write_local_path(local, path, value);
            }
        }
    }

    pub(crate) fn find_whole_borrow_referent(&self, local: Local) -> Option<Local> {
        use crate::analysis::dataflow::pointer_flow::{LocalSource, local_source};
        match local_source(self.frame_body(), local)? {
            LocalSource::Borrow(base) => Some(base),
            _ => None,
        }
    }
}
