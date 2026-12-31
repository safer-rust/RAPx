mod comparison;
mod constructor;
mod effect;
mod function_var;
mod index;

use self::{comparison::ComparisonPlan, index::BuiltinIndexPlan};
use super::{
    super::state::{AllocId, AllocKind, VmExecutor, VmValue},
    RuleFlow,
};
use crate::analysis::dataflow::call_summary::{self, CallEffect, trait_method};
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::compat::{GenericArgsRef, Spanned};
use crate::contract::place::CallArgBinding;
use crate::def_ids::{self, diagnostic_api, lang_api};
use crate::util::{
    fn_info::{self, FnKind},
    mir_utils, resolve,
};
use crate::vm::array_map::ArrayMapSummary;
use crate::vm::constructor_policy::{ConstructorMirMode, effective_constructor_mir_mode};
use crate::vm::diagnostics::UNRESOLVED_POINTEE_DROP;
use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_middle::{
    mir::{Local, Operand},
    ty::{Instance, InstanceKind, TyKind},
};
use z3::ast::{Ast, Int};

#[derive(Clone, Copy)]
struct CallSite<'a, 'tcx> {
    func: &'a Operand<'tcx>,
    args: &'a [Spanned<Operand<'tcx>>],
    arg_values: &'a [VmValue<'tcx>],
    arg_locals: &'a [Option<Local>],
    callee: Option<DefId>,
    destination: Local,
    caller_def_id: DefId,
}

enum CallModel<'tcx> {
    Comparison(ComparisonPlan),
    UbCheck,
    Drop(DropCall),
    UnsupportedIntrinsic,
    BuiltinIndex(BuiltinIndexPlan<'tcx>),
    PostconditionsOnly,
    AbstractTrait(DefId),
    Summary(Vec<CallEffect>),
    Constructor(DefId),
    Inline(DefId),
    Unknown,
}

#[derive(Clone, Copy)]
enum DropCall {
    Value,
    Pointee,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CallFinish {
    None,
    MethodOnly,
    Full,
}

impl CallModel<'_> {
    fn finish_policy(&self) -> CallFinish {
        match self {
            Self::Comparison(_) => CallFinish::MethodOnly,
            Self::UbCheck | Self::Drop(_) | Self::UnsupportedIntrinsic => CallFinish::None,
            _ => CallFinish::Full,
        }
    }

    fn should_assert_result_invariants(&self) -> bool {
        // Constructors already establish invariants before copying payloads.
        matches!(self, Self::AbstractTrait(_))
            || matches!(self, Self::Summary(effects) if !effects.is_empty())
    }
}

pub(super) fn exec_call<'tcx>(
    state: &mut VmExecutor<'tcx>,
    func: &Operand<'tcx>,
    args: &[Spanned<Operand<'tcx>>],
    destination: Local,
    caller_def_id: DefId,
) -> RuleFlow {
    let prior_result = state
        .local_value(destination)
        .map(|value| value.z3_term.clone());
    let arg_values: Vec<VmValue<'tcx>> = args
        .iter()
        .map(|arg| state.value_of_operand(&arg.node))
        .collect();
    let caller_arg_locals: Vec<Option<Local>> = args
        .iter()
        .map(|a| a.node.place().map(|p| p.local))
        .collect();
    let typing_owner = state.path_state.current_frame.typing_owner();
    let callee = resolve::resolve_callee_def_id(state.tcx, typing_owner, func);
    if let Some(callee) = callee
        && let [receiver] = arg_values.as_slice()
        && def_ids::other_api::is_global_box_destructor(state.tcx, callee, receiver.ty)
        && def_ids::other_api::uses_default_global_allocator(state.tcx)
        && state.replay_shallow_box_drop(receiver, destination)
    {
        return RuleFlow::Continue;
    }
    if state.path_state.memory_events.is_none()
        && let Some(callee) = callee
        && let Some(summary) = ArrayMapSummary::new(
            state.tcx,
            callee,
            typing_owner,
            state.frame_body(),
            args,
            destination,
        )
    {
        if summary.apply(state, destination).is_none() {
            state.record_unsupported_effect("could not replay array map callback");
            state.set_opaque_return(destination);
        }
        return RuleFlow::Continue;
    }
    if let Some((source, owner)) = callee.and_then(|id| {
        crate::def_ids::other_api::box_raw_reconstruction(state.tcx, id)
            .map(|owner| (0, owner))
            .or_else(|| {
                crate::analysis::dataflow::pointer_effect::reconstructed_owner(state.tcx, id)
            })
    }) {
        state.consume_ownership_share(arg_values.get(source), owner, false);
    }
    let site = CallSite {
        func,
        args,
        arg_values: &arg_values,
        arg_locals: &caller_arg_locals,
        callee,
        destination,
        caller_def_id,
    };
    let leaked_box = callee.and_then(|id| state.box_leak_source(id, args));
    let drop_call = if callee.is_some_and(|id| diagnostic_api::is_drop(state.tcx, id))
        || callee.is_some_and(|id| {
            def_ids::lang_api::matches(state.tcx, id, def_ids::lang_api::LangItem::DropGlue)
        }) {
        Some(DropCall::Value)
    } else if callee.is_some_and(|id| diagnostic_api::is_drop_in_place(state.tcx, id))
        || callee.is_some_and(|id| def_ids::other_api::is_manually_drop(state.tcx, id))
    {
        Some(DropCall::Pointee)
    } else {
        None
    };
    if callee.is_some_and(|c| {
        matches!(state.tcx.def_kind(c), DefKind::Fn | DefKind::AssocFn)
            && matches!(
                state
                    .tcx
                    .fn_sig(c)
                    .skip_binder()
                    .output()
                    .skip_binder()
                    .kind(),
                TyKind::Never
            )
    }) {
        return RuleFlow::Pruned;
    }
    let method_call = callee.and_then(|method| {
        arg_values.first().and_then(|receiver| {
            state.begin_method_call(
                method,
                receiver,
                caller_arg_locals.first().copied().flatten(),
            )
        })
    });

    let model = state.select_call_model(&site, drop_call);
    // Passing a pointer does not access its pointee; only memory effects do.
    if let CallModel::Summary(effects) = &model {
        for effect in effects {
            let memory_args = match effect {
                CallEffect::LoadMemory { pointer_arg }
                | CallEffect::StoreMemory { pointer_arg, .. }
                | CallEffect::AtomicRmw { pointer_arg }
                | CallEffect::FillBytes { pointer_arg, .. }
                | CallEffect::SimdHavocMemory { pointer_arg, .. } => [Some(*pointer_arg), None],
                CallEffect::CopyMemory {
                    source_arg,
                    destination_arg,
                    ..
                } => [Some(*source_arg), Some(*destination_arg)],
                CallEffect::SwapMemory {
                    left_arg,
                    right_arg,
                }
                | CallEffect::ReturnRawEq {
                    left_arg,
                    right_arg,
                } => [Some(*left_arg), Some(*right_arg)],
                CallEffect::ReturnCompareBytes {
                    left_arg,
                    right_arg,
                    ..
                } => [Some(*left_arg), Some(*right_arg)],
                _ => [None, None],
            };
            for index in memory_args.into_iter().flatten() {
                if let Some((Some(local), value)) =
                    site.arg_locals.get(index).zip(site.arg_values.get(index))
                    && let Some(alloc_id) = value.provenance_alloc_id()
                {
                    state.record_memory_use(alloc_id, *local);
                }
            }
        }
    }
    if let Some(callee) = callee
        && let Some(pointer) = arg_values.first()
        && let Some(provenance) = &pointer.provenance
        && let Some(ty) = mir_utils::pointee_ty(pointer.ty)
    {
        if diagnostic_api::is_ptr_read(state.tcx, callee)
            && let Some(local) = caller_arg_locals.first().copied().flatten()
        {
            state.record_typed_value_use(provenance, ty, local);
        }
        if let Some(write) = def_ids::ptr_write(state.tcx, callee) {
            let count = if write == diagnostic_api::MemoryApi::WriteBytes {
                arg_values
                    .get(2)
                    .and_then(|count| count.z3_term.simplify().as_u64())
            } else {
                Some(1)
            };
            state.invalidate_dropped_values(provenance, ty, count);
        }
    }
    let finish_policy = model.finish_policy();
    let assert_result_invariants = model.should_assert_result_invariants();
    if state.execute_call_model(model, &site) == RuleFlow::Pruned {
        return RuleFlow::Pruned;
    }
    if finish_policy == CallFinish::None {
        return RuleFlow::Continue;
    }
    if finish_policy == CallFinish::MethodOnly {
        let result = state.local_value(destination).cloned();
        state.finish_method_call(method_call, result.as_ref());
        return RuleFlow::Continue;
    }
    state.finish_call(
        &site,
        prior_result.as_ref(),
        assert_result_invariants,
        method_call,
        leaked_box,
    );
    RuleFlow::Continue
}

impl<'tcx> VmExecutor<'tcx> {
    /// The compiler's direct Box destructor releases its allocation. Drop glue
    /// is responsible for running the payload destructor before this call.
    fn replay_shallow_box_drop(&mut self, receiver: &VmValue<'tcx>, destination: Local) -> bool {
        let Some(owner) = self.find_local_by_address(&receiver.z3_term) else {
            return false;
        };
        let box_ty = receiver.ty.peel_refs();
        if self.frame_body().local_decls[owner].ty != box_ty
            || self.local_alloc_id(owner) != receiver.provenance_alloc_id()
        {
            return false;
        }
        let TyKind::Adt(_, args) = box_ty.kind() else {
            return false;
        };
        let payload = args.type_at(0);
        let env = crate::compat::typing_env_post_analysis(self.tcx, self.current_def_id());
        if !payload.is_sized(self.tcx, env) {
            return false;
        }
        let Some(path) = self.container_ptr_field(box_ty) else {
            return false;
        };
        let Some(pointer) = self.field_value(owner, &path) else {
            return false;
        };
        let Some(provenance) = &pointer.provenance else {
            return false;
        };
        let (allocation, offset) = self.storage_location(provenance.alloc_id, &provenance.offset);
        let storage = self.alloc(allocation);
        // The owning Box field supplies the storage identity, even when
        // the VM uses separate symbols for the address and allocation base.
        if !matches!(storage.kind, AllocKind::Object)
            || storage.element_ty.as_ty() != Some(payload)
            || storage.drop_may_free
            || storage.function_var_may_free
            || self.allocation_is_dead(provenance.alloc_id)
            || offset.as_u64() != Some(0)
        {
            return false;
        }
        // Box drops of ZSTs have no allocation to release.
        let Some(has_storage) = self.shallow_box_has_storage(payload) else {
            return false;
        };
        if has_storage {
            self.record_memory_drop(allocation, owner);
            log::debug!("replayed Box storage deallocation for {owner:?}");
        }
        self.set_local(destination, VmValue::new(self.int(0), self.tcx.types.unit));
        true
    }

    fn shallow_box_has_storage(&self, payload: rustc_middle::ty::Ty<'tcx>) -> Option<bool> {
        if let Some(size) = self.known_size_of_ty(payload) {
            return Some(size > 0);
        }
        // A generic struct containing a nonzero-sized field cannot be a ZST.
        if let TyKind::Adt(adt, args) = payload.kind()
            && adt.is_struct()
            && adt.non_enum_variant().fields.iter().any(|field| {
                let ty = mir_utils::field_ty(self.tcx, field, args);
                self.known_size_of_ty(ty).is_some_and(|size| size > 0)
            })
        {
            return Some(true);
        }
        let size = self.cached_size(payload)?;
        if self.path_implies(&size.gt(0)) {
            Some(true)
        } else {
            self.path_implies(&size.eq(0)).then_some(false)
        }
    }

    /// Give an unmodeled call a fresh return value without assuming its semantics.
    fn set_opaque_return(&mut self, destination: Local) {
        let ty = self.frame_body().local_decls[destination].ty;
        if ty.is_unit() {
            return;
        }
        let term = self.fresh_integer_input("opaque_return", ty);
        if ty.is_bool() {
            self.push_path_constraint(term.ge(0) & term.le(1));
        }
        self.set_local(destination, VmValue::new(term, ty));
    }

    /// Forget observations that an unknown implementation may invalidate.
    /// A whole scalar slot can be replaced by a fresh value without provenance.
    /// More complex writes require an effect model to continue replay.
    fn abstract_call_argument(&mut self, arg: &VmValue<'tcx>) -> bool {
        match arg.ty.kind_ref() {
            TyKind::Ref(_, ty, rustc_hir::Mutability::Not) => {
                let env = crate::compat::typing_env_post_analysis(
                    self.tcx,
                    self.path_state.current_frame.typing_owner(),
                );
                if !ty.is_freeze(self.tcx, env) {
                    // A concrete interior-mutable aggregate may have cached
                    // field views or reachable storage beyond its allocation.
                    // Only an opaque receiver has no typed fields to replay.
                    if !matches!(ty.kind(), TyKind::Param(_) | TyKind::Dynamic(..)) {
                        return false;
                    }
                    let Some(id) = arg.provenance_alloc_id() else {
                        return false;
                    };
                    self.forget_memory_values(id);
                }
                true
            }
            TyKind::Ref(_, ty, rustc_hir::Mutability::Mut)
                if ty.is_integral() || ty.is_raw_ptr() =>
            {
                let Some(local) = self.find_local_by_address(&arg.z3_term) else {
                    return false;
                };
                let Some(id) = arg.provenance_alloc_id() else {
                    return false;
                };
                if self.local_alloc_id(local) != Some(id)
                    || self.frame_body().local_decls[local].ty != *ty
                {
                    return false;
                }
                self.forget_memory_values(id);
                let term = if ty.is_raw_ptr() {
                    Int::fresh_const("callback_pointer")
                } else {
                    self.fresh_integer_input("trait_write", *ty)
                };
                self.set_local(local, VmValue::new(term, *ty));
                true
            }
            TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_) => {
                true
            }
            _ => false,
        }
    }

    fn select_call_model(
        &self,
        site: &CallSite<'_, 'tcx>,
        drop_call: Option<DropCall>,
    ) -> CallModel<'tcx> {
        let CallSite {
            func,
            arg_values: args,
            arg_locals,
            callee,
            destination,
            caller_def_id,
            ..
        } = *site;
        if let Some(plan) = self.prepare_comparison(callee, args, destination) {
            return CallModel::Comparison(plan);
        }
        if callee.is_some_and(|id| crate::def_ids::other_api::is_ub_check(self.tcx, id)) {
            return CallModel::UbCheck;
        }
        if let Some(drop_call) = drop_call {
            return CallModel::Drop(drop_call);
        }
        if call_summary::effects::is_unmodeled_intrinsic(self.tcx, callee) {
            return CallModel::UnsupportedIntrinsic;
        }
        let ctor_mode = callee
            .filter(|id| fn_info::get_type(self.tcx, *id) == FnKind::Constructor)
            .map(|id| effective_constructor_mir_mode(self.tcx, id, self.policy.constructors));
        let force_constructor_mir = matches!(ctor_mode, Some(ConstructorMirMode::Expand))
            && callee.is_some_and(|id| self.tcx.is_mir_available(id));
        if !force_constructor_mir {
            if let Some(plan) = self.prepare_builtin_index(callee, args, arg_locals, destination) {
                return CallModel::BuiltinIndex(plan);
            }
            if callee.is_some_and(|id| trait_method::has_slice_offset_ensures(self.tcx, id)) {
                return CallModel::PostconditionsOnly;
            }
            if let Some(effects) =
                call_summary::effects::lookup_effect(self.tcx, caller_def_id, callee, func)
            {
                return CallModel::Summary(effects);
            }
            if let Some(effects) = call_summary::effects::effect_summary(self.tcx, func) {
                return CallModel::Summary(effects);
            }
        }
        // A trait declaration may have default MIR, but that is not the
        // runtime target until rustc resolves this call to an item instance.
        if callee.is_some_and(|id| {
            self.tcx
                .opt_associated_item(id)
                .and_then(|item| item.trait_container(self.tcx))
                .is_some()
        }) && !resolve::resolve_callee_instance(
            self.tcx,
            self.path_state.current_frame.typing_owner(),
            func,
        )
        .is_some_and(|instance| matches!(instance.def, InstanceKind::Item(_)))
        {
            if let Some(id) = callee
                && trait_method::is_safe(self.tcx, id)
                && !resolve::is_compiler_callable_trait_method(self.tcx, id)
            {
                return CallModel::AbstractTrait(id);
            }
            if callee.is_some_and(|id| trait_method::can_summarize(self.tcx, id)) {
                return CallModel::PostconditionsOnly;
            }
            return CallModel::Unknown;
        }
        if let Some(callee) = callee
            && matches!(ctor_mode, Some(ConstructorMirMode::Skip))
        {
            CallModel::Constructor(callee)
        } else if let Some(callee) = callee
            && self.tcx.is_mir_available(callee)
        {
            CallModel::Inline(callee)
        } else {
            CallModel::Unknown
        }
    }

    fn execute_call_model(
        &mut self,
        model: CallModel<'tcx>,
        site: &CallSite<'_, 'tcx>,
    ) -> RuleFlow {
        let CallSite {
            func,
            args,
            arg_values,
            arg_locals,
            callee,
            destination,
            ..
        } = *site;
        match model {
            CallModel::Comparison(plan) => {
                self.apply_comparison(plan, destination);
                RuleFlow::Continue
            }
            CallModel::UbCheck => {
                let ty = self.frame_body().local_decls[destination].ty;
                self.set_local(destination, VmValue::new(self.int(0), ty));
                RuleFlow::Continue
            }
            CallModel::Drop(DropCall::Value) => {
                if let Some(Operand::Move(place)) = args.first().map(|arg| &arg.node) {
                    super::terminator::exec_drop(self, place);
                }
                RuleFlow::Continue
            }
            CallModel::Drop(DropCall::Pointee) => {
                let Some(pointer) = arg_values.first() else {
                    return RuleFlow::Continue;
                };
                let local = arg_locals.first().copied().flatten().unwrap_or(destination);
                // A first field can have the same address as its container.
                let target = self
                    .find_local_by_address(&pointer.z3_term)
                    .filter(|&target| {
                        mir_utils::pointee_ty(pointer.ty).is_some_and(|ty| {
                            self.tcx.erase_and_anonymize_regions(ty)
                                == self.tcx.erase_and_anonymize_regions(
                                    self.frame_body().local_decls[target].ty,
                                )
                        })
                    });
                if let Some(target) = target {
                    let alloc_id = self.local_alloc_id(target).expect("resolved drop target");
                    let already_freed = self
                        .content(alloc_id)
                        .facts
                        .moved_out_owner
                        .filter(|&owner| self.allocation_is_dead(owner));
                    if let Some(owner) = already_freed {
                        self.record_memory_drop(owner, local);
                    } else if self.allocation_is_dead(alloc_id) {
                        self.record_memory_use(alloc_id, local);
                    } else {
                        super::terminator::exec_drop(self, &rustc_middle::mir::Place::from(target));
                    }
                } else {
                    // Dropping a value in place can access its storage, while
                    // only the destructor's effects can free an allocation.
                    if let Some(provenance) = &pointer.provenance {
                        self.record_memory_use(provenance.alloc_id, local);
                        let pointee = mir_utils::pointee_ty(pointer.ty);
                        let ty = if callee
                            .is_some_and(|id| def_ids::other_api::is_manually_drop(self.tcx, id))
                        {
                            pointee.and_then(|wrapper| match wrapper.kind() {
                                TyKind::Adt(_, args) => args.types().next(),
                                _ => None,
                            })
                        } else {
                            pointee
                        };
                        if let Some(ty) = ty {
                            self.record_dropped_value(provenance, ty, local);
                        }
                    }
                    // Scalar drop glue cannot run a destructor. Address and
                    // initialization requirements are checked at the callsite.
                    if !mir_utils::pointee_ty(pointer.ty)
                        .is_some_and(|ty| ty.is_integral() || ty.is_bool() || ty.is_unit())
                    {
                        self.record_unsupported_effect(UNRESOLVED_POINTEE_DROP);
                    }
                }
                RuleFlow::Continue
            }
            CallModel::UnsupportedIntrinsic => {
                let name = callee
                    .map(|id| self.tcx.def_path_str(id))
                    .unwrap_or_else(|| "<unresolved>".to_string());
                self.record_unsupported(&format!("intrinsic {name}"));
                self.set_opaque_return(destination);
                RuleFlow::Continue
            }
            CallModel::BuiltinIndex(plan) => {
                self.apply_builtin_index(plan, destination);
                RuleFlow::Continue
            }
            CallModel::AbstractTrait(method) => {
                if let Some(value) = self.entry_value(method, arg_values, destination) {
                    self.invalidate_field_descendants(destination, &[]);
                    self.invalidate_indexed_array(destination);
                    self.set_local(destination, value);
                    return RuleFlow::Continue;
                }
                self.path_state.diagnostics.abstract_trait_call = Some(method);
                for arg in arg_values {
                    if !self.abstract_call_argument(arg) {
                        self.record_unsupported_effect(&format!(
                            "unmodeled writes by safe trait method {}",
                            self.tcx.def_path_str(method)
                        ));
                        return RuleFlow::Continue;
                    }
                }
                self.invalidate_field_descendants(destination, &[]);
                self.invalidate_indexed_array(destination);
                let ty = self.frame_body().local_decls[destination].ty;
                if matches!(ty.kind(), TyKind::Adt(adt, _) if adt.is_enum()) {
                    self.materialize_abstract_enum(destination);
                } else {
                    self.set_opaque_return(destination);
                }
                RuleFlow::Continue
            }
            CallModel::PostconditionsOnly => {
                // The postconditions constrain a fresh return, never the previous
                // value of a reused destination.
                self.set_opaque_return(destination);
                RuleFlow::Continue
            }
            CallModel::Summary(effects) => {
                for effect in &effects {
                    self.apply_call_effect(effect, arg_values, arg_locals, args, destination, func);
                }
                RuleFlow::Continue
            }
            CallModel::Constructor(callee) => {
                self.materialize_constructor_result(
                    destination,
                    arg_values,
                    args.first().map(|arg| &arg.node),
                    callee,
                );
                RuleFlow::Continue
            }
            CallModel::Inline(callee) => {
                if self.summarize_recursive_call(callee, func, arg_values, destination) {
                    return RuleFlow::Continue;
                }
                let typing_owner = self.path_state.current_frame.typing_owner();
                let instance = resolve::resolve_callee_instance(self.tcx, typing_owner, func)
                    .or_else(|| {
                        let Operand::Constant(constant) = func else {
                            return None;
                        };
                        let TyKind::FnDef(def_id, args) = constant.const_.ty().kind_ref() else {
                            return None;
                        };
                        let args = args.skip_binder();
                        (*def_id == callee && self.tcx.trait_of_assoc(callee).is_none()).then_some(
                            Instance {
                                def: InstanceKind::Item(callee),
                                args,
                            },
                        )
                    })
                    // `?` may leave the success type generic while resolving the error conversion.
                    .filter(|instance| {
                        matches!(instance.def, InstanceKind::Item(_))
                            && instance.def_id() == callee
                            // Preserve known type structure even when its fields remain generic.
                            && (instance.args.types().next().is_none()
                                || instance.args.types().any(|ty| !matches!(ty.kind(), TyKind::Param(..)))
                                // Keep the caller's size symbol across generic iterator helpers.
                                || instance.args.types().any(|ty| mir_utils::frozen_non_zst_param(self.tcx, typing_owner, ty))
                                || self.path_state.inline.symbolic_generic_const_inline
                                || mir_utils::has_generic_const_call_argument(self.tcx, callee)
                                || lang_api::is_from_residual(self.tcx, callee))
                    });
                if self.exec_inline_call(
                    callee,
                    instance.map(|instance| (instance, typing_owner)),
                    args,
                    arg_values,
                    arg_locals,
                    destination,
                ) {
                    RuleFlow::Continue
                } else {
                    RuleFlow::Pruned
                }
            }
            CallModel::Unknown => {
                if let Some(callee) = callee {
                    if crate::analysis::dataflow::closure::is_fn_trait_method(self.tcx, callee) {
                        self.apply_function_var_effect(arg_values, arg_locals, destination, callee);
                        self.track_unknown_call(destination, arg_values, arg_locals);
                        return RuleFlow::Continue;
                    }
                    if self.tcx.trait_of_assoc(callee).is_some() {
                        self.record_unsupported_effect(&format!(
                            "unresolved trait dispatch: {}",
                            self.tcx.def_path_str(callee)
                        ));
                    } else if !crate::def_ids::lang_api::is_panic_exit(self.tcx, callee) {
                        self.record_missing_mir(callee);
                    }
                } else {
                    for arg in arg_values {
                        if !self.abstract_call_argument(arg) {
                            self.record_unsupported_effect("unmodeled indirect call writes");
                        }
                    }
                }
                self.set_opaque_return(destination);
                self.track_unknown_call(destination, arg_values, arg_locals);
                RuleFlow::Continue
            }
        }
    }

    fn finish_call(
        &mut self,
        site: &CallSite<'_, 'tcx>,
        prior_result: Option<&Int>,
        assert_result_invariants: bool,
        method_call: Option<super::super::method_cache::MethodSnapshot<'tcx>>,
        leaked_box: Option<AllocId>,
    ) {
        self.for_each_alternative(|state| {
            if state.inline_truncated() {
                return;
            }
            state.finish_call_state(
                site,
                prior_result,
                assert_result_invariants,
                method_call.clone(),
                leaked_box,
            );
        });
    }

    /// The generic arguments of `callee` at this call. They are the call's own
    /// arguments when it names `callee`, or those of the implementation it
    /// resolves to, resolved like `callee` itself.
    fn callee_generic_args(
        &self,
        func: &Operand<'tcx>,
        callee: DefId,
    ) -> Option<GenericArgsRef<'tcx>> {
        if let Some((def_id, args)) = func.const_fn_def()
            && def_id == callee
        {
            return Some(args);
        }
        resolve::resolve_callee_instance(
            self.tcx,
            self.path_state.current_frame.typing_owner(),
            func,
        )
        .filter(|instance| instance.def_id() == callee)
        .map(|instance| instance.args)
    }

    fn finish_call_state(
        &mut self,
        site: &CallSite<'_, 'tcx>,
        prior_result: Option<&Int>,
        assert_result_invariants: bool,
        method_call: Option<super::super::method_cache::MethodSnapshot<'tcx>>,
        leaked_box: Option<AllocId>,
    ) {
        let callee = site.callee;
        let destination = site.destination;
        if matches!(site.arg_values, [value] if matches!(value.ty.kind(), TyKind::Adt(adt, _) if def_ids::type_ids::is_std_vec(adt.did())))
            && site.func.const_fn_def().is_some_and(|(method, _)| {
                lang_api::matches(self.tcx, method, lang_api::LangItem::IntoIterIntoIter)
            })
            && self.execution_status() == crate::vm::outcome::ExecutionStatus::Complete
        {
            self.record_vec_iterator_span(destination);
        }
        if let Some(callee) = callee {
            self.record_raw_owner_return(destination, callee);
            if let Some(source) = leaked_box
                && self.execution_status() == crate::vm::outcome::ExecutionStatus::Complete
            {
                self.record_box_leak(destination, source, callee);
            }
            let contract_args: Vec<CallArgBinding> = site
                .args
                .iter()
                .zip(site.arg_values)
                .map(|(arg, value)| crate::vm::call_arg_binding(&arg.node, value))
                .collect();
            let generic_args = self.callee_generic_args(site.func, callee);
            self.assert_call_postconditions(callee, generic_args, &contract_args, destination);
            self.for_each_alternative(|state| {
                if state.execution_status() == crate::vm::outcome::ExecutionStatus::Complete
                    && let Some(source) = site.arg_values.first()
                {
                    state.record_align_to_result_spans(callee, source, destination);
                }
                if state
                    .local_value(destination)
                    .is_some_and(|value| prior_result != Some(&value.z3_term))
                {
                    if assert_result_invariants {
                        state.assert_value_invariants(destination);
                    }
                }
            });
        }
        self.for_each_alternative(|state| {
            let result = state.local_value(destination).cloned();
            state.finish_method_call(method_call.clone(), result.as_ref());
        });
    }
}
