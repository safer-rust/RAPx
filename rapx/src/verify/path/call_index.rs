use super::CalleeBodies;
use crate::analysis::dataflow::call_summary::trait_method;
use crate::analysis::path::{CallArg, CallBinding, PathTree};
use crate::compat::{FxHashMap, FxHashSet, MirTerminatorExt};
use crate::contract::loop_annotations;
use crate::def_ids::lang_api::{self, LangItem};
use crate::limit::{HINTED_CALLEE_BLOCK_LIMIT, LOCAL_CALLEE_BLOCK_LIMIT};
use crate::util::{
    fn_info::{self, FnKind},
    mir_utils,
    name::get_adt_self_ty,
    resolve,
};
use crate::verify::config::VerifyConfig;
use crate::vm::InstantiatedBody;
use crate::vm::array_map::ArrayMapSummary;
use crate::vm::constructor_policy::{ConstructorMirMode, effective_constructor_mir_mode};
use rustc_attr_ir::InlineAttr;
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{BasicBlock, Body, Operand, RETURN_PLACE, Terminator, TerminatorKind},
    ty::{EarlyBinder, Instance, InstanceKind, TyCtxt, TyKind},
};
use std::rc::Rc;

pub(crate) type EntryBodies<'tcx> = FxHashMap<usize, InstantiatedBody<'tcx>>;

/// Maps callsites to callee block identities and argument bindings.
pub(crate) struct CallSiteIndex<'tcx> {
    tcx: TyCtxt<'tcx>,
    config: Rc<VerifyConfig>,
    blocks: Vec<(DefId, usize)>,
    bodies: FxHashMap<usize, (Body<'tcx>, DefId)>,
    instances: FxHashMap<usize, Instance<'tcx>>,
    callee_bodies: CalleeBodies<'tcx>,
    pub(super) bindings: FxHashMap<usize, CallBinding>,
    pub(crate) entries: FxHashMap<usize, Vec<usize>>,
    limited_trait_calls: FxHashSet<usize>,
}

impl<'tcx> CallSiteIndex<'tcx> {
    pub(crate) fn new(
        tcx: TyCtxt<'tcx>,
        config: Rc<VerifyConfig>,
        root: DefId,
        body: Option<Body<'tcx>>,
        callee_bodies: CalleeBodies<'tcx>,
    ) -> Self {
        let block_count = body
            .as_ref()
            .map(|body| body.basic_blocks.len())
            .unwrap_or_else(|| tcx.optimized_mir(root).basic_blocks.len());
        let blocks = (0..block_count).map(|index| (root, index)).collect();
        let mut bodies = FxHashMap::default();
        if let Some(body) = body {
            bodies.insert(0, (body, root));
        }
        Self {
            tcx,
            config,
            blocks,
            bodies,
            instances: FxHashMap::default(),
            callee_bodies,
            bindings: FxHashMap::default(),
            entries: FxHashMap::default(),
            limited_trait_calls: FxHashSet::default(),
        }
    }

    pub(crate) fn attach_metadata(&self, tree: &mut PathTree) {
        tree.set_block_metadata(self.blocks.clone(), self.bindings.clone());
    }

    pub(super) fn has_limited_trait_calls(&self) -> bool {
        !self.limited_trait_calls.is_empty()
    }

    pub(super) fn limited_trait_call(&self, block: usize) -> bool {
        self.limited_trait_calls.contains(&block)
    }

    pub(crate) fn blocks(&self) -> &[(DefId, usize)] {
        &self.blocks
    }

    pub(crate) fn tcx(&self) -> TyCtxt<'tcx> {
        self.tcx
    }

    pub(crate) fn body(&self, block: usize) -> &Body<'tcx> {
        let (def_id, local) = self.blocks[block];
        self.bodies
            .get(&(block - local))
            .map(|(body, _)| body)
            .unwrap_or_else(|| self.tcx.optimized_mir(def_id))
    }

    fn typing_owner(&self, block: usize) -> DefId {
        let (def_id, local) = self.blocks[block];
        self.bodies
            .get(&(block - local))
            .map_or(def_id, |(_, owner)| *owner)
    }

    pub(crate) fn has_body_override(&self, entry: usize) -> bool {
        self.bodies.contains_key(&entry)
    }

    pub(super) fn instance_at(&self, entry: usize) -> Option<Instance<'tcx>> {
        self.instances.get(&entry).copied()
    }

    pub(crate) fn unambiguous_bodies(&self) -> CalleeBodies<'tcx> {
        let mut bodies = self.callee_bodies.clone();
        let mut chosen = FxHashMap::default();
        let mut conflicting = FxHashSet::default();
        for (&entry, &instance) in &self.instances {
            let callee = self.blocks[entry].0;
            if let Some(previous) = chosen.insert(callee, (instance, entry))
                && (previous.0 != instance
                    || self.typing_owner(previous.1) != self.typing_owner(entry))
            {
                conflicting.insert(callee);
            }
        }
        for &entry in self.bindings.keys() {
            let callee = self.blocks[entry].0;
            if chosen.contains_key(&callee) && !self.instances.contains_key(&entry) {
                conflicting.insert(callee);
            }
        }
        for (callee, (_, entry)) in chosen {
            if !conflicting.contains(&callee)
                && let Some((body, _)) = self.bodies.get(&entry)
            {
                bodies.insert(callee, &*self.tcx.arena.alloc(body.clone()));
            }
        }
        for callee in conflicting {
            bodies.remove(&callee);
        }
        bodies
    }

    pub(crate) fn entry_bodies(&self) -> EntryBodies<'tcx> {
        self.bodies
            .iter()
            .filter(|(entry, _)| **entry != 0)
            .map(|(&entry, (body, typing_owner))| {
                let body: &'tcx Body<'tcx> = &*self.tcx.arena.alloc(body.clone());
                (
                    entry,
                    InstantiatedBody {
                        body,
                        typing_owner: *typing_owner,
                    },
                )
            })
            .collect()
    }

    fn terminator(&self, block: usize) -> Option<&Terminator<'tcx>> {
        let (_, local) = self.blocks[block];
        self.body(block)
            .basic_blocks
            .get(BasicBlock::from(local))
            .map(|data| data.rapx_terminator())
    }

    pub(crate) fn normal_successor(&self, block: usize) -> Option<usize> {
        let (_, local) = self.blocks[block];
        let TerminatorKind::Call {
            target: Some(target),
            ..
        } = &self.terminator(block)?.kind
        else {
            return None;
        };
        Some(block - local + target.as_usize())
    }

    fn call_chain_contains(&self, block: usize, callee: DefId) -> bool {
        let mut entry = block - self.blocks[block].1;
        loop {
            if self.blocks[entry].0 == callee {
                return true;
            }
            let Some(binding) = self.bindings.get(&entry) else {
                return false;
            };
            let call_block = binding.call_block;
            entry = call_block - self.blocks[call_block].1;
        }
    }

    pub(crate) fn collect(&mut self, budget: Option<crate::limit::TargetTimeBudget>) {
        let mut next_block = 0;
        loop {
            let block_count = self.blocks.len();
            let mut pending = Vec::new();
            for block in next_block..block_count {
                if budget.is_some_and(crate::limit::TargetTimeBudget::expired) {
                    return;
                }
                let Some(terminator) = self.terminator(block) else {
                    continue;
                };
                let (func, args, destination) = match &terminator.kind {
                    TerminatorKind::Call {
                        func,
                        args,
                        destination,
                        ..
                    } => (func, args, destination.as_local()),
                    TerminatorKind::TailCall { func, args, .. } => (func, args, None),
                    _ => continue,
                };
                let Some(base_callee) = mir_utils::dep_callee_def_id(func) else {
                    continue;
                };
                // A diverging local call can still contain an Alias read witness.
                if matches!(&terminator.kind, TerminatorKind::Call { target: None, .. })
                    && base_callee.as_local().is_none()
                {
                    continue;
                }
                // Keep calls covered by the VM's array-map summary on the caller path.
                if let Some(dest) = destination
                    && ArrayMapSummary::new(
                        self.tcx,
                        base_callee,
                        self.typing_owner(block),
                        self.body(block),
                        args,
                        dest,
                    )
                    .is_some()
                {
                    continue;
                }
                let actual_caller = self.blocks[block].0;
                let caller = self.typing_owner(block);
                let cross_crate = base_callee.as_local().is_none();
                let is_trait_method = self
                    .tcx
                    .opt_associated_item(base_callee)
                    .and_then(|item| item.trait_container(self.tcx))
                    .is_some();
                let effect_modeled =
                    crate::verify::call_summary::effects::has_registered_effect(
                        self.tcx,
                        Some(base_callee),
                    ) || trait_method::has_slice_offset_ensures(self.tcx, base_callee);
                let resolve_to_impl = !cross_crate || !is_trait_method || !effect_modeled;
                let local_caller = actual_caller.as_local().is_some()
                    || self.callee_bodies.contains_key(&actual_caller)
                        && self.blocks[0].0.as_local().is_some();
                if !local_caller && !(is_trait_method && resolve_to_impl) {
                    continue;
                }
                let callee = if resolve_to_impl {
                    resolve::resolve_callee_def_id(self.tcx, caller, func).unwrap_or(base_callee)
                } else {
                    base_callee
                };
                // The VM call records the Box source before entering MIR and
                // attaches its raw ownership to the returned mutable reference.
                if crate::def_ids::other_api::is_box_method(self.tcx, callee, &["leak"]) {
                    continue;
                }
                if let [receiver] = &args[..]
                    && crate::def_ids::other_api::is_global_box_destructor(
                        self.tcx,
                        callee,
                        receiver.node.ty(&self.body(block).local_decls, self.tcx),
                    )
                    && crate::def_ids::other_api::uses_default_global_allocator(self.tcx)
                {
                    continue;
                }
                if fn_info::get_type(self.tcx, callee) == FnKind::Constructor
                    && matches!(
                        effective_constructor_mir_mode(
                            self.tcx,
                            callee,
                            ConstructorMirMode::Default
                        ),
                        ConstructorMirMode::Skip
                    )
                {
                    continue;
                }
                // An instantiated root can resolve Clone at this callsite.
                // Leave the call in the path so the VM executes that exact MIR.
                if self.bodies.contains_key(&0)
                    && crate::def_ids::lang_api::is_clone(self.tcx, base_callee)
                    && resolve::resolve_callee_instance(self.tcx, caller, func).is_some_and(
                        |instance| {
                            matches!(instance.def, InstanceKind::Item(_))
                                && instance.def_id() == callee
                                && instance
                                    .args
                                    .types()
                                    .all(|ty| !mir_utils::ty_has_type_param(ty))
                        },
                    )
                    && self.tcx.is_mir_available(callee)
                {
                    continue;
                }
                if is_trait_method {
                    let resolved_instance =
                        resolve::resolve_callee_instance(self.tcx, caller, func);
                    let is_virtual = resolved_instance
                        .is_some_and(|instance| resolve::instance_def_id(self.tcx, instance).1);
                    // A trait default body is not selected by an unresolved call.
                    let unresolved = callee == base_callee
                        && !resolved_instance
                            .is_some_and(|instance| matches!(instance.def, InstanceKind::Item(_)));
                    if is_virtual || unresolved {
                        if trait_method::is_safe(self.tcx, base_callee)
                            || self.config.contract_first
                                && trait_method::can_summarize(self.tcx, base_callee)
                        {
                            continue;
                        }
                        if !effect_modeled
                            && !resolve::is_compiler_callable_trait_method(self.tcx, base_callee)
                        {
                            if let Some(candidates) = resolve::possible_trait_impl_methods(
                                self.tcx,
                                caller,
                                base_callee,
                                func,
                                is_virtual,
                            ) {
                                // Enumerated impls are bounded even when all currently known
                                // candidates fit: downstream crates may add more implementations.
                                if !candidates.is_empty() {
                                    self.limited_trait_calls.insert(block);
                                }
                                for candidate in
                                    candidates.into_iter().take(self.config.trait_impl_limit())
                                {
                                    if !self.call_chain_contains(block, candidate.def_id) {
                                        pending.push((block, candidate.def_id, candidate.instance));
                                    }
                                }
                            }
                        }
                        continue;
                    }
                }
                let generic_const_call =
                    cross_crate && mir_utils::has_generic_const_call_argument(self.tcx, callee);
                let size_or_align_of =
                    crate::def_ids::diagnostic_api::is_mem_size_or_align_of(self.tcx, callee);
                let returns_adt = self.tcx.is_mir_available(callee)
                    && matches!(
                        self.tcx.optimized_mir(callee).return_ty().kind(),
                        TyKind::Adt(..)
                    );
                let generic_callee = self.tcx.is_mir_available(callee)
                    && self
                        .tcx
                        .generics_of(callee)
                        .requires_monomorphization(self.tcx);
                let unmodeled_generic_call = (generic_callee
                    || (returns_adt && (cross_crate || is_trait_method)))
                    && mir_utils::has_unmodeled_generic_call(self.tcx, callee);
                let generic_trait_call = !cross_crate && generic_callee && unmodeled_generic_call;
                let trait_method = self
                    .tcx
                    .opt_associated_item(callee)
                    .and_then(|item| item.trait_item_def_id())
                    .unwrap_or(base_callee);
                let modeled_comparison =
                    self.tcx
                        .trait_of_assoc(trait_method)
                        .is_some_and(|trait_id| {
                            lang_api::matches(self.tcx, trait_id, LangItem::PartialEq)
                                || lang_api::matches(self.tcx, trait_id, LangItem::PartialOrd)
                        });
                // Preserve callsite types regardless of the return shape. Comparisons
                // retain their generic MIR so the VM can apply its comparison model.
                let instantiate = self.tcx.is_mir_available(callee)
                    && (!modeled_comparison
                        || self.tcx.optimized_mir(callee).basic_blocks.len() == 1);
                let instance = instantiate
                    .then(|| resolve::resolve_callee_instance(self.tcx, caller, func))
                    .flatten()
                    .filter(|instance| {
                        let has_concrete_arg = instance
                            .args
                            .types()
                            .any(|ty| !mir_utils::ty_has_type_param(ty));
                        matches!(instance.def, InstanceKind::Item(_))
                            && instance.def_id() == callee
                            && !instance.args.is_empty()
                            && instance.args.types().all(|ty| {
                                !mir_utils::ty_has_type_param(ty)
                                    || size_or_align_of
                                    || mir_utils::frozen_non_zst_param(self.tcx, caller, ty)
                                    || (generic_trait_call && has_concrete_arg)
                                    || (cross_crate
                                        && returns_adt
                                        && matches!(ty.kind(), TyKind::Adt(..)))
                            })
                            // Symbolic const MIR is used for loop contract replay.
                            // Other callees keep their original MIR and call effects.
                            && (instance.args.consts().all(|value| {
                                !matches!(value.kind(), rustc_middle::ty::ConstKind::Param(_))
                            }) || {
                                let annotations = loop_annotations::collect(self.tcx, callee);
                                annotations.errors.is_empty() && !annotations.by_header.is_empty()
                            })
                    });
                if generic_const_call && instance.is_none() && returns_adt {
                    continue;
                }
                let cross_crate_trait_default = cross_crate
                    && is_trait_method
                    && self.tcx.is_mir_available(base_callee)
                    && (callee == base_callee
                        || self.tcx.fn_sig(base_callee).skip_binder().safety()
                            != rustc_hir::Safety::Unsafe);
                let range_next = self
                    .tcx
                    .opt_item_name(callee)
                    .is_some_and(|name| name.as_str() == "next")
                    && get_adt_self_ty(self.tcx, callee).is_some_and(|ty| {
                        matches!(ty.kind(), TyKind::Adt(adt, _)
                        if matches!(
                            mir_utils::range_kind(self.tcx, adt.did()),
                            mir_utils::RangeKind::Range | mir_utils::RangeKind::RangeInclusive
                        ))
                    });
                let ctor_mode =
                    (fn_info::get_type(self.tcx, callee) == FnKind::Constructor).then(|| {
                        effective_constructor_mir_mode(
                            self.tcx,
                            callee,
                            ConstructorMirMode::Default,
                        )
                    });
                if crate::def_ids::intrinsic_api::is_intrinsic(self.tcx, callee)
                    || !self.tcx.is_mir_available(callee)
                    || self.call_chain_contains(block, callee)
                    || (crate::verify::call_summary::effects::has_registered_effect(
                        self.tcx,
                        Some(callee),
                    ) && !matches!(ctor_mode, Some(ConstructorMirMode::Expand)))
                    || trait_method::has_slice_offset_ensures(self.tcx, callee)
                    || crate::def_ids::other_api::is_ub_check(self.tcx, callee)
                    || (range_next
                        && mir_utils::blocks_reachable_after_call(
                            self.tcx,
                            actual_caller,
                            BasicBlock::from(self.blocks[block].1),
                        )
                        .contains(&BasicBlock::from(self.blocks[block].1)))
                    || cross_crate_trait_default
                {
                    continue;
                }
                let small_local = !cross_crate && {
                    let limit = if matches!(
                        self.tcx.codegen_fn_attrs(callee).inline,
                        InlineAttr::Hint | InlineAttr::Always
                    ) {
                        HINTED_CALLEE_BLOCK_LIMIT
                    } else {
                        LOCAL_CALLEE_BLOCK_LIMIT
                    };
                    self.tcx.optimized_mir(callee).basic_blocks.len() <= limit
                };
                if cross_crate || small_local {
                    pending.push((block, callee, instance));
                }
            }
            next_block = block_count;
            if pending.is_empty() {
                break;
            }
            for (block, callee, instance) in pending {
                if budget.is_some_and(crate::limit::TargetTimeBudget::expired) {
                    return;
                }
                self.insert(block, callee, instance);
            }
        }
        for entries in self.entries.values_mut() {
            entries.sort_unstable();
        }
    }

    fn insert(&mut self, call_block: usize, callee: DefId, instance: Option<Instance<'tcx>>) {
        let Some(terminator) = self.terminator(call_block) else {
            return;
        };
        let (args, destination) = match &terminator.kind {
            TerminatorKind::Call {
                args, destination, ..
            } => (args, destination.local),
            TerminatorKind::TailCall { args, .. } => (args, RETURN_PLACE),
            _ => return,
        };
        let parent = self.typing_owner(call_block);
        let args = args
            .iter()
            .map(|arg| {
                if let Some(place) = arg.node.place() {
                    if !place.projection.is_empty()
                        && let Some(fields) = place
                            .projection
                            .iter()
                            .map(|projection| match projection {
                                rustc_middle::mir::ProjectionElem::Field(field, _) => {
                                    Some(field.as_usize())
                                }
                                _ => None,
                            })
                            .collect::<Option<Vec<_>>>()
                    {
                        return CallArg::Field {
                            local: place.local.as_usize(),
                            fields,
                        };
                    }
                    return CallArg::Local(place.local.as_usize());
                }
                let Operand::Constant(constant) = &arg.node else {
                    return CallArg::Opaque;
                };
                if mir_utils::offset_of_container(self.tcx, &constant.const_).is_some() {
                    return CallArg::FieldOffset;
                }
                if matches!(
                    constant.const_.ty().kind(),
                    TyKind::Int(_) | TyKind::Uint(_) | TyKind::Bool | TyKind::Char
                ) && let Some(value) =
                    mir_utils::eval_const_bits(self.tcx, parent, constant.const_)
                {
                    // Named constants and literals must bind the same bits in the inlined frame.
                    return CallArg::Literal(value);
                }
                CallArg::Symbol(format!("{:?}", constant.const_))
            })
            .collect();
        let binding = CallBinding {
            call_block,
            args,
            dest_local: destination.as_usize(),
        };
        let instantiated = instance
            .filter(|instance| !resolve::has_unresolved_const_args(self.tcx, parent, instance.args))
            .and_then(|instance| {
                let mir = self.tcx.optimized_mir(instance.def_id());
                instance
                    .try_instantiate_mir_and_normalize_erasing_regions(
                        self.tcx,
                        crate::compat::typing_env_post_analysis(self.tcx, parent),
                        EarlyBinder::bind(self.tcx, mir.clone()),
                    )
                    .ok()
                    .map(|body| (instance, body))
            });
        let instantiated_body = instantiated
            .as_ref()
            .map(|(_, body)| (body.clone(), parent))
            .or_else(|| {
                self.callee_bodies
                    .get(&callee)
                    .map(|body| ((**body).clone(), self.blocks[0].0))
            });
        let block_count = instantiated_body
            .as_ref()
            .map(|(body, _)| body.basic_blocks.len())
            .unwrap_or_else(|| self.tcx.optimized_mir(callee).basic_blocks.len());
        let entry = self.blocks.len();
        if let Some((instance, _)) = instantiated {
            self.instances.insert(entry, instance);
        }
        self.blocks
            .extend((0..block_count).map(|local| (callee, local)));
        if let Some(body) = instantiated_body {
            self.bodies.insert(entry, body);
        }
        self.bindings.insert(entry, binding);
        self.entries.entry(call_block).or_default().push(entry);
    }
}
