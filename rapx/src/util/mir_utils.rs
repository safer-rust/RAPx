use crate::analysis::dataflow::call_summary::{effects::has_registered_effect, trait_method};
use crate::analysis::dataflow::closure;
use crate::compat::MirTerminatorExt as _;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::compat::{FxHashMap, GenericArgsRef};
use crate::def_ids::{
    diagnostic_api, intrinsic_api,
    lang_api::{self, LangItem},
    type_ids,
};
use rustc_abi::{FieldIdx, Size, VariantIdx};
use rustc_hir::{
    ItemKind,
    def::DefKind,
    def_id::{DefId, LocalDefId},
};
use rustc_middle::ty::AliasConstKind;
use rustc_middle::{
    mir::interpret::{AllocId, Allocation, GlobalAlloc, Scalar, alloc_range},
    mir::{
        BasicBlock, Body, ConstValue, Local, Location, Operand, Place, Rvalue, StatementKind,
        SwitchTargets, TerminatorKind, UnwindAction,
        visit::{MutatingUseContext, PlaceContext, Visitor},
    },
    ty::{
        ConstKind, FieldDef, GenericArgKind, GenericArgs, GenericParamDefKind, Instance,
        PseudoCanonicalInput, ScalarInt, Ty, TyCtxt, TyKind, TypeFlags, TypeVisitableExt,
        TypingEnv,
    },
};
use rustc_span::{DUMMY_SP, Symbol};

use std::collections::HashSet;

use super::def_use::PlaceKey;
use super::resolve;

pub(crate) fn pointee_ty<'tcx>(ty: Ty<'tcx>) -> Option<Ty<'tcx>> {
    match ty.kind_ref() {
        TyKind::RawPtr(ty, _) | TyKind::Ref(_, ty, _) => Some(*ty),
        // `NonNull<T>` is a raw-pointer wrapper; unwrap it so pointer-arith
        // effects (`NonNull::add`/`sub`/`offset`) keep their provenance.
        TyKind::Adt(adt, args) if type_ids::is_std_nonnull(adt.did()) => args.types().next(),
        _ => None,
    }
}

pub(crate) fn dep_callee_def_id(func: &Operand<'_>) -> Option<DefId> {
    let Operand::Constant(c) = func else {
        return None;
    };
    let TyKind::FnDef(def_id, _) = c.const_.ty().kind_ref() else {
        return None;
    };
    Some(*def_id)
}

/// Whether `def_id` is `core::ptr::drop_in_place`.
pub(crate) fn is_drop_in_place(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    diagnostic_api::is_drop_in_place(tcx, def_id)
}

/// Whether `def_id` is a diverging call target: a `panic*` lang item or the
/// `unreachable`/`abort` intrinsics.
fn is_diverging_call(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    crate::def_ids::lang_api::is_panic_family(tcx, def_id)
        || intrinsic_api::intrinsic_name(tcx, Some(def_id)).is_some_and(|name| {
            name == rustc_span::sym::unreachable || name == rustc_span::sym::abort
        })
}

/// Whether a `SwitchInt`'s non-`otherwise` targets all lead straight to
/// `panic`/`unreachable` (a `debug_assert!`/`assert!` dispatch).  Such a switch
/// is dead on the normal path and can be inlined by following only the
/// `otherwise` edge.
pub(crate) fn switch_targets_unreachable<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    targets: &SwitchTargets,
) -> bool {
    targets.iter().all(|(_, target)| {
        let mut cur = target;
        let mut seen = HashSet::new();
        loop {
            if !seen.insert(cur) {
                return false;
            }
            let bb = &body.basic_blocks[cur];
            let term = &bb.rapx_terminator();
            match &term.kind {
                TerminatorKind::Unreachable => return true,
                TerminatorKind::Call {
                    func,
                    target,
                    unwind,
                    ..
                } => {
                    if target.is_none() && !matches!(unwind, UnwindAction::Cleanup(_)) {
                        return true;
                    }
                    let Some(callee) = dep_callee_def_id(func) else {
                        return false;
                    };
                    return is_diverging_call(tcx, callee);
                }
                TerminatorKind::Goto { target: next, .. } => {
                    cur = *next;
                }
                _ => return false,
            }
        }
    })
}

/// Resolve a `cfg!`-style runtime-check flag (`UbChecks`, `ContractChecks`,
/// `OverflowChecks`) to a constant `u64`. We fold to the *no-check* edge (`0`):
/// the check only panics on a violated precondition, and its branchy body would
/// otherwise corrupt field/Typed propagation during inlining. Rustc lowers
/// these to `Operand::RuntimeChecks`.
pub(crate) fn rvalue_runtime_checks_value(rvalue: &Rvalue<'_>) -> Option<u64> {
    if let Rvalue::Use(Operand::RuntimeChecks(_), ..) = rvalue {
        return Some(0);
    }
    None
}

/// The range struct a `DefId` denotes.
pub(crate) enum RangeKind {
    RangeTo,
    RangeFrom,
    Range,
    RangeInclusive,
    Other,
}

/// Classify a `DefId` as one of the `core::ops::Range*` structs, or as its
/// `Copy` counterpart in `core::range`, which has the same field layout.
pub(crate) fn range_kind(tcx: TyCtxt<'_>, def_id: DefId) -> RangeKind {
    if lang_api::matches(tcx, def_id, LangItem::RangeTo) {
        RangeKind::RangeTo
    } else if lang_api::matches(tcx, def_id, LangItem::RangeFrom)
        || lang_api::matches(tcx, def_id, LangItem::RangeFromCopy)
    {
        RangeKind::RangeFrom
    } else if lang_api::matches(tcx, def_id, LangItem::RangeInclusiveStruct)
        || lang_api::matches(tcx, def_id, LangItem::RangeInclusiveCopy)
    {
        RangeKind::RangeInclusive
    } else if lang_api::matches(tcx, def_id, LangItem::Range)
        || lang_api::matches(tcx, def_id, LangItem::RangeCopy)
    {
        RangeKind::Range
    } else {
        RangeKind::Other
    }
}

/// Build a partially-monomorphized [`Instance`] for `def_id`, replacing one
/// type parameter and leaving the others as parameters.
pub(crate) fn monomorphize_instance<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    param_id: DefId,
    concrete_ty: Ty<'tcx>,
) -> Instance<'tcx> {
    let args = GenericArgs::for_item(tcx, def_id, |param, _| {
        if param.def_id == param_id {
            concrete_ty.into()
        } else {
            tcx.mk_param_from_def(param)
        }
    });
    Instance::new_raw(def_id, args)
}

/// Enumerate the concrete self types implementing a type parameter's trait
/// bounds. Chooses the bound with the fewest concrete (non-generic) impls —
/// the "small" helper trait that usually pins the supported types (e.g.
/// `GetDisjointMutIndex` over the generic `SliceIndex`/`Clone` bounds) — and
/// returns its concrete impl self types.
pub(crate) fn type_param_impl_tys<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    param_ty: Ty<'tcx>,
) -> Vec<Ty<'tcx>> {
    if !matches!(param_ty.kind(), TyKind::Param(_)) {
        return Vec::new();
    }
    let mut bounds = Vec::new();
    let mut unsafe_bound = false;
    let clauses = std::iter::successors(Some(def_id), |&did| tcx.clauses_of(did).parent)
        .flat_map(|did| tcx.clauses_of(did).clauses.iter().map(|(clause, _)| clause));
    for clause in clauses {
        let Some(trait_clause) = clause.as_trait_clause() else {
            continue;
        };
        let self_ty = trait_clause.self_ty().skip_binder();
        if self_ty != param_ty || tcx.trait_is_auto(trait_clause.def_id()) {
            continue;
        }
        unsafe_bound |= tcx.trait_def(trait_clause.def_id()).safety.is_unsafe();
        let requested_args = trait_clause.skip_binder().trait_ref.args;
        let mut impl_tys: Vec<Ty<'tcx>> = tcx
            .all_impls(trait_clause.def_id())
            .filter(|impl_def_id| {
                tcx.impl_polarity(*impl_def_id) == rustc_middle::ty::ImplPolarity::Positive
                    && requested_args
                        .iter()
                        .skip(1)
                        .zip(
                            tcx.impl_trait_ref(*impl_def_id)
                                .skip_binder()
                                .args
                                .iter()
                                .skip(1),
                        )
                        .all(|(requested, implemented)| match implemented.kind() {
                            GenericArgKind::Type(ty) if matches!(ty.kind(), TyKind::Param(_)) => {
                                true
                            }
                            GenericArgKind::Const(ct)
                                if matches!(ct.kind(), ConstKind::Param(_)) =>
                            {
                                true
                            }
                            _ => requested == implemented,
                        })
            })
            .map(|impl_def_id| tcx.type_of(impl_def_id).skip_binder())
            // Only concrete self types are usable as monomorphization candidates
            // (a generic `impl<T: Clone> Clone for Range<T>` must not count).
            .filter(|ty| !ty_has_type_param(*ty))
            .collect();
        let mut seen = HashSet::new();
        impl_tys.retain(|ty| seen.insert(*ty));
        if impl_tys.is_empty() {
            continue;
        }
        bounds.push(impl_tys);
    }
    // Do not specialize an unrelated safe-only parameter when another
    // parameter in the same signature needs unsafe trait fallback.
    if !unsafe_bound {
        return Vec::new();
    }
    let Some(best) = bounds.iter().min_by_key(|types| types.len()) else {
        return Vec::new();
    };
    best.iter()
        .copied()
        .filter(|ty| bounds.iter().all(|types| types.contains(ty)))
        .collect()
}

/// A restricted trait with only concrete implementations has a closed set
/// of possible self types. A blanket impl invalidates this inference.
pub(crate) fn closed_trait_types<'tcx>(tcx: TyCtxt<'tcx>, id: DefId) -> Option<Vec<Ty<'tcx>>> {
    if !matches!(
        tcx.trait_def(id).impl_restriction,
        rustc_middle::ty::RestrictionKind::Restricted(..)
    ) || tcx.generics_of(id).count() != 1
        || tcx.trait_is_auto(id)
    {
        return None;
    }
    let mut types = Vec::new();
    for impl_id in tcx.all_impls(id) {
        if tcx.impl_polarity(impl_id) != rustc_middle::ty::ImplPolarity::Positive
            || tcx.generics_of(impl_id).count() != 0
        {
            return None;
        }
        types.push(tcx.type_of(impl_id).skip_binder());
    }
    (!types.is_empty()).then_some(types)
}

/// A positive closed bound supplies a complete set of candidates. Never
/// use the visible implementations of an open trait for a universal check.
fn all_param_types<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    ty: Ty<'tcx>,
    check: impl Fn(Ty<'tcx>) -> bool,
) -> bool {
    if !matches!(ty.kind(), TyKind::Param(_)) {
        return false;
    }
    tcx.clauses_of(caller).clauses.iter().any(|(clause, _)| {
        let Some(bound) = clause.as_trait_clause() else {
            return false;
        };
        bound.self_ty().skip_binder() == ty
            && bound.skip_binder().polarity == rustc_middle::ty::ClausePolarity::Positive
            && closed_trait_types(tcx, bound.def_id())
                .is_some_and(|types| types.into_iter().all(&check))
    })
}

/// Specialize just the bounded parameter, keeping the caller's other
/// parameters symbolic for both type normalization and MIR inspection.
pub(crate) fn all_param_instances<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    ty: Ty<'tcx>,
    check: impl Fn(Ty<'tcx>, GenericArgsRef<'tcx>) -> bool,
) -> bool {
    let TyKind::Param(param) = ty.kind() else {
        return false;
    };
    all_param_types(tcx, caller, ty, |concrete| {
        let id = tcx
            .generics_of(caller)
            .param_at(param.index as usize, tcx)
            .def_id;
        check(
            concrete,
            monomorphize_instance(tcx, caller, id, concrete).args,
        )
    })
}

/// Generic MIR retains drops even when a restricted bound rules out drop glue.
pub(crate) fn trivial_drop<'tcx>(tcx: TyCtxt<'tcx>, caller: DefId, ty: Ty<'tcx>) -> bool {
    let env = crate::compat::typing_env_post_analysis(tcx, caller);
    if !ty.needs_drop(tcx, env) {
        return true;
    }
    let ty = match ty.kind_ref() {
        TyKind::Array(item, _) => *item,
        _ => ty,
    };
    all_param_types(tcx, caller, ty, |item| !item.needs_drop(tcx, env))
}

/// Only use a symbolic element stride for immutable, non-ZST elements.
pub(crate) fn frozen_non_zst_param<'tcx>(tcx: TyCtxt<'tcx>, caller: DefId, ty: Ty<'tcx>) -> bool {
    all_param_types(tcx, caller, ty, |item| {
        item.is_freeze(tcx, crate::compat::typing_env_post_analysis(tcx, caller))
            && layout_of_ty(tcx, caller, item).is_some_and(|layout| layout.size.bytes() > 0)
    })
}

/// Enumerate up to `limit` instances of a generic function using concrete
/// implementors of one type parameter bound, including containing impl bounds.
pub(crate) fn enumerate_mono_instances<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    limit: usize,
) -> Vec<Instance<'tcx>> {
    let candidate = std::iter::successors(Some(def_id), |id| tcx.generics_of(*id).parent)
        .flat_map(|id| tcx.generics_of(id).own_params.iter())
        .filter(|param| matches!(param.kind, GenericParamDefKind::Type { .. }))
        .filter_map(|param| {
            let param_ty = tcx.mk_param_from_def(param).expect_ty();
            let impl_tys = type_param_impl_tys(tcx, def_id, param_ty);
            (!impl_tys.is_empty()).then_some((param.def_id, impl_tys))
        })
        .next();
    let Some((param_id, impl_tys)) = candidate else {
        return Vec::new();
    };
    impl_tys
        .into_iter()
        .take(limit)
        .map(|ty| monomorphize_instance(tcx, def_id, param_id, ty))
        .collect()
}

/// Keep the caller's concrete arguments when they can resolve nested dispatch.
pub(crate) fn has_unmodeled_generic_call<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> bool {
    generic_dispatch(tcx, def_id) != GenericDispatch::Resolved
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum GenericDispatch {
    Resolved,
    Abstract,
    ContractFirst,
    Enumerate,
}

pub(crate) fn generic_dispatch(tcx: TyCtxt<'_>, def_id: DefId) -> GenericDispatch {
    dispatch_in_body(tcx, def_id, Some(&mut HashSet::default()))
}

pub(crate) fn has_generic_const_call_argument(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    if !tcx.is_mir_available(def_id) {
        return false;
    }
    tcx.optimized_mir(def_id).basic_blocks.iter().any(|bb| {
        let TerminatorKind::Call { args, .. } = &bb.rapx_terminator().kind else {
            return false;
        };
        args.iter().any(|arg| {
            let Operand::Constant(constant) = &arg.node else {
                return false;
            };
            match constant.const_ {
                rustc_middle::mir::Const::Ty(_, value) => value.has_param(),
                rustc_middle::mir::Const::Unevaluated(value, _) => value.args.has_param(),
                _ => false,
            }
        })
    })
}

/// A callee may need its own MIR instantiated when an immediate trait call
/// can change target after substituting the caller's type arguments.
pub(crate) fn has_direct_unmodeled_generic_call<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> bool {
    dispatch_in_body(tcx, def_id, None) != GenericDispatch::Resolved
}

/// A visited set enables transitive lookup. Instantiating an intermediate
/// callee only needs to inspect its own call sites.
fn dispatch_in_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    mut visited: Option<&mut HashSet<DefId>>,
) -> GenericDispatch {
    if visited
        .as_deref_mut()
        .is_some_and(|seen| !seen.insert(def_id))
        || !tcx.is_mir_available(def_id)
    {
        return GenericDispatch::Resolved;
    }
    let mut plan = GenericDispatch::Resolved;
    let body = tcx.optimized_mir(def_id);
    for bb in body.basic_blocks.iter() {
        let TerminatorKind::Call {
            func, destination, ..
        } = &bb.rapx_terminator().kind
        else {
            continue;
        };
        let Some(callee) = dep_callee_def_id(func) else {
            continue;
        };
        let target = if tcx
            .opt_associated_item(callee)
            .and_then(|a| a.trait_container(tcx))
            .is_some()
        {
            if has_registered_effect(tcx, Some(callee)) {
                continue;
            }
            let resolved = resolve::resolve_callee_instance(tcx, def_id, func)
                .filter(|instance| matches!(instance.def, rustc_middle::ty::InstanceKind::Item(_)))
                .map(|instance| instance.def_id());
            // Keep scanning for unsafe trait obligations in the same body.
            if resolved.is_none() && trait_method::is_safe(tcx, callee) {
                plan = GenericDispatch::Abstract;
                continue;
            }
            if resolved.is_none() && trait_method::can_summarize(tcx, callee) {
                return GenericDispatch::ContractFirst;
            }
            if resolved.is_none_or(|target| !tcx.is_mir_available(target))
                && !closure::can_abstract_call(tcx, callee, body.local_decls[destination.local].ty)
            {
                return GenericDispatch::Enumerate;
            }
            let Some(target) = resolved else { continue };
            target
        } else {
            callee
        };
        let Some(seen) = visited.as_deref_mut() else {
            continue;
        };
        match dispatch_in_body(tcx, target, Some(seen)) {
            GenericDispatch::Resolved => {}
            GenericDispatch::Abstract => plan = GenericDispatch::Abstract,
            other => return other,
        }
    }
    plan
}

/// Collect all return basic block indices for a function body.
pub fn collect_return_block_indices(tcx: TyCtxt<'_>, def_id: DefId) -> Vec<BasicBlock> {
    let mut blocks = Vec::new();
    if !tcx.is_mir_available(def_id) {
        return blocks;
    }
    let body = tcx.optimized_mir(def_id);
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        if matches!(data.rapx_terminator().kind, TerminatorKind::Return) {
            blocks.push(bb);
        }
    }
    blocks
}

/// Whether `block` ends in a `Return` terminator (a normal exit point).
pub fn is_return_block(tcx: TyCtxt<'_>, def_id: DefId, block: BasicBlock) -> bool {
    if !tcx.is_mir_available(def_id) {
        return false;
    }
    let body = tcx.optimized_mir(def_id);
    body.basic_blocks
        .get(block)
        .is_some_and(|data| matches!(data.rapx_terminator().kind, TerminatorKind::Return))
}

/// Return the callee argument index represented by a MIR local.
///
/// Contract annotations written with parameter names are parsed in the callee's
/// local namespace.  MIR local `_0` is the return place and argument locals are
/// `_1..=_arg_count`, so callee local `_1` denotes checkpoint argument `0`.
pub fn callee_param_index_for_local(tcx: TyCtxt<'_>, callee: DefId, local: usize) -> Option<usize> {
    let arg_count = if tcx.is_mir_available(callee) {
        tcx.optimized_mir(callee).arg_count
    } else {
        tcx.fn_sig(callee)
            .skip_binder()
            .inputs()
            .skip_binder()
            .len()
    };
    arg_of_local(Local::from_usize(local), arg_count)
}

pub fn is_std_crate_def_id(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    matches!(
        tcx.crate_name(def_id.krate).as_str(),
        "core" | "std" | "alloc"
    )
}

pub fn is_trait_unsafe(tcx: TyCtxt<'_>, trait_def_id: DefId) -> bool {
    let Some(local_id) = trait_def_id.as_local() else {
        return false;
    };
    let item = tcx.hir_expect_item(local_id);

    if let ItemKind::Trait { safety, .. } = &item.kind {
        return matches!(safety, rustc_hir::Safety::Unsafe);
    }

    false
}

pub fn resolve_impl_self_ty_def_id(item: &rustc_hir::Item<'_>) -> Option<DefId> {
    let ItemKind::Impl(rustc_hir::Impl { self_ty, .. }) = &item.kind else {
        return None;
    };
    match &self_ty.kind {
        rustc_hir::TyKind::Path(rustc_hir::QPath::Resolved(_, path)) => match path.res {
            rustc_hir::def::Res::Def(
                rustc_hir::def::DefKind::Struct
                | rustc_hir::def::DefKind::Enum
                | rustc_hir::def::DefKind::Union,
                def_id,
            ) => Some(def_id),
            _ => None,
        },
        _ => None,
    }
}

/// Whether a local item carries a `#[rapx::<name>(...)]` attribute.
pub(crate) fn has_rapx_attr(tcx: TyCtxt<'_>, def_id: LocalDefId, name: Symbol) -> bool {
    let hir_id = tcx.local_def_id_to_hir_id(def_id);

    let rapx = Symbol::intern("rapx");
    let attrs = tcx.hir_attrs(hir_id);

    attrs
        .iter()
        .any(|attr| crate::compat::attribute_path_matches(attr, &[rapx, name]))
}

pub fn has_rapx_verify_attr(tcx: TyCtxt<'_>, def_id: LocalDefId) -> bool {
    has_rapx_attr(tcx, def_id, Symbol::intern("verify"))
}

/// True when a type transitively contains a const-generic parameter or
/// an associated type alias (which may be layout-ambiguous).
fn ty_has_param_const(ty: Ty<'_>) -> bool {
    for arg in ty.walk() {
        match arg.kind() {
            GenericArgKind::Const(c) if matches!(c.kind(), ConstKind::Param(_)) => return true,
            GenericArgKind::Type(inner_ty) if matches!(inner_ty.kind(), TyKind::Alias(..)) => {
                return true;
            }
            _ => {}
        }
    }
    false
}

/// Run `f` inside `catch_unwind`, returning either the result or the
/// downcasted panic message.
pub(crate) fn catch_panic<T>(f: impl FnOnce() -> T) -> Result<T, String> {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).map_err(|e| {
        e.downcast_ref::<String>()
            .cloned()
            .or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string()))
            .unwrap_or_else(|| "<rustc ICE>".to_string())
    })
}

/// Return a stable, human-readable name for a MIR call operand.
pub fn call_name(tcx: TyCtxt<'_>, func: &Operand<'_>) -> String {
    dep_callee_def_id(func)
        .map(|def_id| tcx.def_path_str(def_id))
        .unwrap_or_else(|| format!("{func:?}"))
}

/// Return the zero-based argument index of `local`, if it is a MIR argument.
///
/// MIR local `_0` is the return place; argument locals start at `_1`.
pub fn arg_of_local(local: Local, arg_count: usize) -> Option<usize> {
    let i = local.as_usize();
    if i >= 1 && i <= arg_count {
        Some(i - 1)
    } else {
        None
    }
}

pub fn has_crate(tcx: TyCtxt<'_>, name: &str) -> bool {
    for num in tcx.crates(()) {
        if tcx.crate_name(*num) == Symbol::intern(name) {
            return true;
        }
    }
    false
}

/// Extracts the source `Place` from an rvalue for simple forwarding operations
/// (copy, move, cast, reference, raw-pointer, copy-for-deref).
pub fn rvalue_source_place<'a, 'tcx>(
    rvalue: &'a Rvalue<'tcx>,
) -> Option<&'a rustc_middle::mir::Place<'tcx>> {
    match rvalue {
        Rvalue::Use(Operand::Copy(place), ..)
        | Rvalue::Use(Operand::Move(place), ..)
        | Rvalue::Cast(_, Operand::Copy(place), _)
        | Rvalue::Cast(_, Operand::Move(place), _)
        | Rvalue::Ref(_, _, place)
        | Rvalue::RawPtr(_, place)
        | Rvalue::CopyForDeref(place) => Some(place),
        _ => None,
    }
}

// ── PlaceKey / operand utilities ─────────────────────────────────

pub(crate) struct LocalBindings {
    definitions: Vec<u8>,
    modified_fields: FxHashMap<Local, Vec<Vec<FieldIdx>>>,
}

impl LocalBindings {
    /// Find locals and field paths whose values come from a single binding.
    pub(crate) fn collect(body: &Body<'_>) -> Self {
        let mut uses = Self::new(body);
        uses.visit_body(body);
        uses
    }

    pub(crate) fn collect_on_path(body: &Body<'_>, path: &[BasicBlock]) -> Self {
        let mut uses = Self::new(body);
        for &block in path {
            uses.visit_basic_block_data(block, &body.basic_blocks[block]);
        }
        uses
    }

    fn new(body: &Body<'_>) -> Self {
        let mut uses = Self {
            definitions: vec![0; body.local_decls.len()],
            modified_fields: FxHashMap::default(),
        };
        for arg in body.args_iter() {
            uses.definitions[arg.as_usize()] = 1;
        }
        uses
    }

    pub(crate) fn is_stable(&self, local: Local, fields: &[FieldIdx]) -> bool {
        self.definitions[local.as_usize()] == 1
            && !self.modified_fields.get(&local).is_some_and(|writes| {
                writes
                    .iter()
                    .any(|write| fields.starts_with(write) || write.starts_with(fields))
            })
    }

    /// Check that the listed assignments account for all writes to a local.
    pub(crate) fn has_only_whole_assignments(&self, local: Local, count: u8) -> bool {
        count < u8::MAX
            && self.definitions[local.as_usize()] == count
            && !self.modified_fields.contains_key(&local)
    }
}

impl<'tcx> Visitor<'tcx> for LocalBindings {
    fn visit_place(&mut self, place: &Place<'tcx>, context: PlaceContext, _: Location) {
        // Accessing a pointee does not modify the pointer binding.
        if place.is_indirect() {
            return;
        }
        let definitions = &mut self.definitions[place.local.as_usize()];
        if place.as_local().is_some()
            && matches!(
                context,
                PlaceContext::MutatingUse(MutatingUseContext::Store | MutatingUseContext::Call)
            )
        {
            *definitions = definitions.saturating_add(1);
        } else if context.may_observe_address() || context.is_mutating_use() {
            if !place.projection.is_empty()
                && let Some(fields) = direct_fields(place.as_ref())
            {
                self.modified_fields
                    .entry(place.local)
                    .or_default()
                    .push(fields);
            } else {
                *definitions = u8::MAX;
            }
        }
    }
}

/// Return the full field path when the place selects fields without dereferencing.
pub(crate) fn direct_fields(place: rustc_middle::mir::PlaceRef<'_>) -> Option<Vec<FieldIdx>> {
    place
        .projection
        .iter()
        .map(|projection| match projection {
            rustc_middle::mir::ProjectionElem::Field(field, _) => Some(*field),
            _ => None,
        })
        .collect()
}

/// Extract a PlaceKey from a MIR operand.
pub fn operand_place(operand: &Operand<'_>) -> Option<PlaceKey> {
    operand_mir_place(operand).map(PlaceKey::from_mir_place)
}

/// Extract the MIR Place from an operand.
pub fn operand_mir_place<'a, 'tcx>(operand: &'a Operand<'tcx>) -> Option<&'a Place<'tcx>> {
    match operand {
        Operand::Copy(place) | Operand::Move(place) => Some(place),
        _ => None,
    }
}

// ── Place resolution utilities ───────────────────────────────────

// ── Block reachability ───────────────────────────────────────────

/// Collect all basic blocks reachable after a call block's normal return, or —
/// for a non-call block such as a raw-pointer deref statement — after the block
/// itself (all of its successors).
pub fn blocks_reachable_after_call(
    tcx: TyCtxt<'_>,
    caller: DefId,
    call_block: BasicBlock,
) -> HashSet<BasicBlock> {
    let body = tcx.optimized_mir(caller);
    let mut starts = Vec::new();
    if let TerminatorKind::Call { target, .. } =
        &body.basic_blocks[call_block].rapx_terminator().kind
        && let Some(target) = target
    {
        starts.push(*target);
    } else {
        starts.extend(body.basic_blocks[call_block].rapx_terminator().successors());
    }

    let mut seen = HashSet::new();
    let mut stack = starts;
    while let Some(block) = stack.pop() {
        if !seen.insert(block) {
            continue;
        }
        let terminator = &body.basic_blocks[block].rapx_terminator();
        for successor in terminator.successors() {
            stack.push(successor);
        }
    }
    seen
}

// ── MIR place alias mapping ──────────────────────────────────────

// ── Rvalue place scanning ────────────────────────────────────────

/// Check whether any MIR place used in an rvalue matches a predicate.
pub fn rvalue_any_place_matching<'tcx>(
    rvalue: &Rvalue<'tcx>,
    pred: &mut impl FnMut(&Place<'tcx>) -> bool,
) -> bool {
    match rvalue {
        Rvalue::Aggregate(_, operands) => operands.iter().any(|operand| match operand {
            Operand::Copy(place) | Operand::Move(place) => pred(place),
            Operand::Constant(_) => false,
            Operand::RuntimeChecks(_) => false,
        }),
        _ => rvalue_source_place(rvalue).is_some_and(pred),
    }
}

// ── Pointer arithmetic origin tracing ────────────────────────────

/// Resolve a `const` item (e.g. `const CAPACITY: usize = 2 * B - 1`) by name in
/// the local crate to its evaluated unsigned-integer value, for use in the
/// contract DSL (`ValidNum(len <= CAPACITY)`).
pub(crate) fn resolve_const_item_value<'tcx>(tcx: TyCtxt<'tcx>, name: &str) -> Option<u128> {
    for item_id in tcx.hir_crate_items(()).free_items() {
        let def_id = item_id.owner_id.to_def_id();
        let Some(item_name) = tcx.opt_item_name(def_id) else {
            continue;
        };
        if item_name.as_str() != name {
            continue;
        }
        if !matches!(tcx.def_kind(def_id), rustc_hir::def::DefKind::Const) {
            continue;
        }
        let instance = rustc_middle::ty::Instance::mono(tcx, def_id);
        let cid = rustc_middle::mir::interpret::GlobalId {
            instance,
            promoted: None,
        };
        let Ok(val) = tcx.const_eval_global_id(TypingEnv::fully_monomorphized(), cid, DUMMY_SP)
        else {
            continue;
        };
        let Some(scalar) = val.try_to_scalar_int() else {
            continue;
        };
        return Some(scalar.to_bits(scalar.size()));
    }
    None
}

/// Extract exactly the byte range represented by a typed constant reference.
/// Offsets and slice metadata belong to the value, not its backing allocation.
fn const_value_bytes<'tcx>(
    tcx: TyCtxt<'tcx>,
    value: ConstValue,
    ty: Ty<'tcx>,
    depth: usize,
) -> Option<Vec<u8>> {
    if depth > 4 {
        return None;
    }
    let TyKind::Ref(_, inner, _) = ty.kind_ref() else {
        if let ConstValue::Indirect { alloc_id, offset } = value {
            return const_referent_bytes(tcx, alloc_id, offset, ty, None, depth);
        }
        return None;
    };
    let (pointer, metadata) = match value {
        ConstValue::Slice { alloc_id, meta } => {
            return const_referent_bytes(tcx, alloc_id, Size::ZERO, *inner, Some(meta), depth);
        }
        ConstValue::Scalar(pointer) => (pointer, None),
        ConstValue::Indirect { alloc_id, offset } => {
            let pointer_size = tcx.data_layout.pointer_size();
            let pointer = const_scalar_at(tcx, alloc_id, offset, true)?;
            let metadata = if matches!(inner.kind(), TyKind::Slice(_)) {
                let meta_offset =
                    Size::from_bytes(offset.bytes().checked_add(pointer_size.bytes())?);
                Some(
                    const_scalar_at(tcx, alloc_id, meta_offset, false)?
                        .to_target_usize(&tcx)
                        .discard_err()?,
                )
            } else {
                None
            };
            (pointer, metadata)
        }
        _ => return None,
    };
    if metadata == Some(0) {
        return Some(Vec::new());
    }
    let (provenance, offset) = pointer
        .to_pointer(&tcx)
        .into_pointer_or_addr()
        .ok()?
        .prov_and_relative_offset();
    const_referent_bytes(tcx, provenance.alloc_id(), offset, *inner, metadata, depth)
}

fn const_allocation<'tcx>(tcx: TyCtxt<'tcx>, id: AllocId) -> Option<&'tcx Allocation> {
    Some(
        match tcx.global_alloc(id) {
            GlobalAlloc::Memory(alloc) => alloc,
            GlobalAlloc::Static(def_id) => tcx.eval_static_initializer(def_id).ok()?,
            _ => return None,
        }
        .inner(),
    )
}

/// Read one pointer-sized component after checking the storage range.
fn const_scalar_at(tcx: TyCtxt<'_>, id: AllocId, offset: Size, provenance: bool) -> Option<Scalar> {
    let alloc = const_allocation(tcx, id)?;
    let size = tcx.data_layout.pointer_size();
    if offset.bytes().checked_add(size.bytes())? > alloc.size().bytes() {
        return None;
    }
    alloc
        .read_scalar(&tcx, alloc_range(offset, size), provenance)
        .ok()
}

fn const_referent_bytes<'tcx>(
    tcx: TyCtxt<'tcx>,
    id: AllocId,
    offset: Size,
    ty: Ty<'tcx>,
    metadata: Option<u64>,
    depth: usize,
) -> Option<Vec<u8>> {
    let (element, len) = match ty.kind_ref() {
        TyKind::Array(element, count) => (*element, count.try_to_target_usize(tcx)?),
        TyKind::Slice(element) => (*element, metadata?),
        TyKind::Ref(..) => {
            return const_value_bytes(
                tcx,
                ConstValue::Indirect {
                    alloc_id: id,
                    offset,
                },
                ty,
                depth + 1,
            );
        }
        _ => return None,
    };
    if !matches!(
        element.kind(),
        TyKind::Uint(rustc_middle::ty::UintTy::U8) | TyKind::Int(rustc_middle::ty::IntTy::I8)
    ) {
        return None;
    }
    if len == 0 {
        return Some(Vec::new());
    }
    let alloc = const_allocation(tcx, id)?;
    if offset.bytes().checked_add(len)? > alloc.size().bytes() {
        return None;
    }
    // Reject uninitialized bytes and pointer representations instead of
    // inspecting them as ordinary byte values for a proof.
    Some(
        alloc
            .get_bytes_strip_provenance(&tcx, alloc_range(offset, Size::from_bytes(len)))
            .ok()?
            .to_vec(),
    )
}

// ── Type layout helpers ───────────────────────────────────────────

/// If `constant` is a promoted `offset_of!(Container, field)` constant (an
/// unevaluated `Const` whose body is a call to the `offset_of` intrinsic),
/// return the container type.
///
/// Used by the verifier to recognise `byte_add(offset_of!(Container, ..))` and
/// prove the resulting pointer stays within the container allocation.
pub(crate) fn offset_of_container<'tcx>(
    tcx: TyCtxt<'tcx>,
    constant: &rustc_middle::mir::Const<'tcx>,
) -> Option<Ty<'tcx>> {
    let rustc_middle::mir::Const::Unevaluated(uneval, _) = constant else {
        return None;
    };
    // `mir_for_ctfe` only accepts const-like defs; unevaluated consts may also
    // reference plain functions, so gate on the def kind first.
    // `mir_for_ctfe` panics for cross-crate constants (e.g. `char::MAX` from
    // `core`), since it only serves local, CTFE-able definitions. `offset_of!`
    // always expands to a local `AnonConst`, so rejecting external defs loses
    // nothing but avoids the ICE.
    if !ctfe_mir_available(tcx, uneval.def) {
        return None;
    }
    let body = tcx.mir_for_ctfe(uneval.def);
    for bb in body.basic_blocks.iter() {
        let term = &bb.rapx_terminator();
        if let TerminatorKind::Call { func, .. } = &term.kind
            && let Some(ty) = offset_of_ty_from_func(tcx, func)
        {
            return Some(ty);
        }
    }
    None
}

/// Whether `def` is a `SizedTypeProperties::<ASSOC>` associated const — a
/// compiler-internal layout constant (`SIZE`, `ALIGN`, `IS_ZST`) that has no
/// lang/diagnostic item, so it is matched by its def-path suffix.
pub(crate) fn is_sized_type_property(tcx: TyCtxt<'_>, def: DefId, assoc: &str) -> bool {
    tcx.def_path_str(def)
        .ends_with(&format!("SizedTypeProperties::{assoc}"))
}

/// Whether `mir_for_ctfe` can query this locally available const-like definition.
pub(crate) fn ctfe_mir_available(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    is_const_def_kind(tcx, def_id) && def_id.is_local() && tcx.is_mir_available(def_id)
}

fn is_const_def_kind(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    let base = matches!(
        tcx.def_kind(def_id),
        DefKind::Const | DefKind::Static { .. } | DefKind::AssocConst | DefKind::AnonConst
    );
    base
}

/// Extract the first `Type` generic argument of an `FnDef` call operand.
///
/// Many monomorphized std APIs have the interesting type (the receiver or
/// container element) as their first generic argument.
pub(crate) fn fn_def_first_type_arg<'tcx>(func: &Operand<'tcx>) -> Option<Ty<'tcx>> {
    let Operand::Constant(c) = func else {
        return None;
    };
    let TyKind::FnDef(_, args) = c.const_.ty().kind() else {
        return None;
    };
    args.iter().find_map(|a| {
        let a = a.skip_binder();
        match a.kind() {
            GenericArgKind::Type(t) => Some(t),
            _ => None,
        }
    })
}

fn offset_of_ty_from_func<'tcx>(tcx: TyCtxt<'tcx>, func: &Operand<'tcx>) -> Option<Ty<'tcx>> {
    let Operand::Constant(c) = func else {
        return None;
    };
    let TyKind::FnDef(def_id, _) = c.const_.ty().kind_ref() else {
        return None;
    };
    if !lang_api::matches(tcx, *def_id, LangItem::OffsetOf) {
        return None;
    }
    fn_def_first_type_arg(func)
}

pub fn type_layout<'tcx>(tcx: TyCtxt<'tcx>, caller: DefId, ty: Ty<'tcx>) -> Option<(u64, u64)> {
    if ty_has_param_const(ty) {
        return None;
    }
    match layout_of_ty(tcx, caller, ty) {
        Some(l) => Some((layout_align_bytes(&l), l.size.bytes())),
        None if matches!(ty.kind(), TyKind::Param(_)) => Some((0, 0)),
        None => None,
    }
}

/// Compute the full type layout, catching rustc panics and layout errors.
/// Shared by `type_layout` and the symbolic VM's size/align/field-offset
/// queries so the `layout_of` call and its panic-guard live in one place.
pub fn layout_of_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    ty: Ty<'tcx>,
) -> Option<rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>> {
    // A direct type parameter has no fixed layout, even if rustc supplies a placeholder here.
    if matches!(ty.kind(), TyKind::Param(_)) || ty.has_escaping_bound_vars() {
        return None;
    }
    let env = crate::compat::typing_env_post_analysis(tcx, caller);
    catch_panic(|| {
        tcx.layout_of(PseudoCanonicalInput {
            typing_env: env,
            value: ty,
        })
    })
    .ok()
    .and_then(|r| r.ok())
}

/// ABI alignment in bytes.
pub fn layout_align_bytes(layout: &rustc_abi::TyAndLayout<'_, Ty<'_>>) -> u64 {
    layout.align.bytes()
}

/// Byte offset of a struct field within its container type (0 on failure).
pub fn field_offset_in_bytes<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    ty: Ty<'tcx>,
    field_idx: usize,
) -> u64 {
    let Some(layout) = layout_of_ty(tcx, caller, ty) else {
        return 0;
    };
    if let rustc_abi::FieldsShape::Arbitrary { ref offsets, .. } = layout.fields {
        let idx = rustc_abi::FieldIdx::from_usize(field_idx);
        if idx.as_usize() < offsets.len() {
            return offsets[idx].bytes();
        }
    }
    0
}

/// Whether `ty` mentions a (type) generic parameter anywhere in its structure,
/// e.g. `T`, `*mut T`, `Option<T>`.
pub(crate) fn ty_has_type_param(ty: Ty<'_>) -> bool {
    ty.walk().any(|t| {
        matches!(
            t.kind(),
            GenericArgKind::Type(inner) if matches!(inner.kind(), TyKind::Param(_))
        )
    })
}

// ── Constant scalar / byte-string extraction ───────────────────

/// Keep the original bit pattern so the consumer can apply the signedness
/// and width of the destination. Unresolved constants remain symbolic.
pub(crate) fn eval_const_bits<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    constant: rustc_middle::mir::Const<'tcx>,
) -> Option<u128> {
    let scalar = constant.try_to_scalar_int().or_else(|| {
        constant.try_eval_scalar_int(tcx, crate::compat::typing_env_post_analysis(tcx, caller))
    })?;
    Some(scalar.to_bits(scalar.size()))
}

pub(crate) fn const_destructure<'tcx>(
    tcx: TyCtxt<'tcx>,
    constant: &rustc_middle::mir::Const<'tcx>,
) -> Option<(Option<u64>, Vec<(ConstValue, Ty<'tcx>)>)> {
    let ty = constant.ty();
    match ty.kind() {
        TyKind::Tuple(_) => {}
        TyKind::Adt(adt_def, _) if !adt_def.is_union() => {}
        _ => return None,
    }
    let val = constant
        .eval(tcx, TypingEnv::fully_monomorphized(), DUMMY_SP)
        .ok()?;
    let destructured = tcx.try_destructure_mir_constant_for_user_output(val, ty)?;
    Some((
        destructured.variant.map(|v| v.as_u32() as u64),
        destructured.fields.to_vec(),
    ))
}

pub(crate) fn scalar_int_value<'tcx>(scalar: ScalarInt, ty: Ty<'tcx>) -> i128 {
    let bits = scalar.size().bits() as u32;
    let raw = scalar.to_bits(scalar.size()) as i128;
    if let TyKind::Int(_) = ty.kind() {
        let sign = 1i128 << (bits - 1);
        if raw >= sign {
            raw - (1i128 << bits)
        } else {
            raw
        }
    } else {
        raw
    }
}

/// Resolve an array length const (`ty::Const`) to a concrete `u64`. Unlike
/// `try_to_target_usize`, this also evaluates unevaluated const expressions
/// (e.g. `[MaybeUninit<K>; CAPACITY]` where `CAPACITY = 2 * B - 1`), so the
/// VM can allocate the array with its true element count instead of a
/// collapsed zero-size fallback.
pub(crate) fn eval_array_len<'tcx>(
    tcx: TyCtxt<'tcx>,
    c: &rustc_middle::ty::Const<'tcx>,
) -> Option<u64> {
    if let Some(v) = c.try_to_target_usize(tcx) {
        return Some(v);
    }
    // An unevaluated array length (`[MaybeUninit<K>; CAPACITY]` where
    // `CAPACITY = 2 * B - 1`) is an anonymous const represented as an alias.
    let def_id = {
        let ConstKind::Alias(_, alias_const) = c.kind() else {
            return None;
        };
        let def_id = {
            match alias_const.kind {
                AliasConstKind::Projection { def_id } => def_id,
                AliasConstKind::InherentSelf { def_id } => def_id,
                AliasConstKind::InherentImpl { def_id } => def_id,
                AliasConstKind::Free { def_id } => def_id,
                AliasConstKind::Anon { def_id } => def_id,
            }
        };
        def_id
    };
    let instance = rustc_middle::ty::Instance::mono(tcx, def_id);
    let cid = rustc_middle::mir::interpret::GlobalId {
        instance,
        promoted: None,
    };
    if let Ok(val) = tcx.const_eval_global_id(TypingEnv::fully_monomorphized(), cid, DUMMY_SP)
        && let Some(scalar) = val.try_to_scalar_int()
    {
        return Some(scalar.to_target_usize(tcx));
    }
    None
}

/// Whether an array nested in this type has a const-generic length.
pub(crate) fn has_symbolic_array_length(ty: Ty<'_>) -> bool {
    match ty.kind_ref() {
        TyKind::Array(element, len) => {
            len.has_type_flags(TypeFlags::HAS_CT_PARAM) || has_symbolic_array_length(*element)
        }
        TyKind::Slice(element) | TyKind::Ref(_, element, _) | TyKind::RawPtr(element, _) => {
            has_symbolic_array_length(*element)
        }
        TyKind::Tuple(fields) => fields.iter().any(has_symbolic_array_length),
        _ => false,
    }
}

/// Try to extract raw bytes from a MIR constant operand that is a reference
/// to a byte array/slice (e.g. `b"hello\0"`). Returns the byte values.
/// Used by the VM to populate byte-level tracking for constant C strings.
pub fn const_operand_bytes<'tcx>(tcx: TyCtxt<'tcx>, operand: &Operand<'tcx>) -> Option<Vec<u8>> {
    let constant = match operand {
        Operand::Constant(c) => c,
        _ => return None,
    };
    let ty = constant.const_.ty();
    let inner_ty = match ty.kind_ref() {
        TyKind::Ref(_, inner, _) => *inner,
        _ => return None,
    };
    // Peel through nested references (e.g. &&[u8])
    let inner_ty = if let TyKind::Ref(_, innermost, _) = inner_ty.kind_ref() {
        *innermost
    } else {
        inner_ty
    };
    if !matches!(inner_ty.kind(), TyKind::Array(..) | TyKind::Slice(..)) {
        return None;
    }

    // Evaluate the MIR constant to get a ConstValue
    let typing_env = TypingEnv::fully_monomorphized();
    let value = constant
        .const_
        .eval(tcx, typing_env, rustc_span::DUMMY_SP)
        .ok()?;

    const_value_bytes(tcx, value, constant.const_.ty(), 0)
}

/// Extract the bare local from a Copy/Move operand with no projection.
pub fn extract_local(operand: &Operand<'_>) -> Option<Local> {
    operand_mir_place(operand)
        .filter(|place| place.projection.is_empty())
        .map(|place| place.local)
}

/// Extract a constant u64 value from an operand, if it's a known constant.
pub fn operand_const_u64(operand: &Operand<'_>) -> Option<u64> {
    operand_scalar_int(operand).and_then(|v| u64::try_from(v).ok())
}

/// Whether a type is a `u8` array (`[u8; N]`) or `u8` slice (`[u8]`).
pub fn is_u8_array_or_slice(ty: Ty<'_>) -> bool {
    match ty.kind() {
        TyKind::Array(elem_ty, _) => {
            matches!(elem_ty.kind(), TyKind::Uint(rustc_middle::ty::UintTy::U8))
        }
        TyKind::Slice(elem_ty) => {
            matches!(elem_ty.kind(), TyKind::Uint(rustc_middle::ty::UintTy::U8))
        }
        _ => false,
    }
}

/// Whether a type transitively contains a reference.
///
/// This is a shallow check: it recurses only through `Adt` generic arguments,
/// not through tuple elements or `Adt` fields. See [`type_contains_raw_ptr`]
/// for a deeper check that also matches raw pointers.
pub fn type_contains_reference(ty: Ty<'_>) -> bool {
    match ty.kind() {
        TyKind::Ref(..) => true,
        TyKind::Adt(_, substs) => substs.types().any(type_contains_reference),
        _ => false,
    }
}

/// Whether a type transitively contains a raw pointer, recursing through tuple
/// elements and `Adt` fields. Unlike [`type_contains_reference`], this does not
/// match references — a method returning `&*self.raw` re-borrows the pointee
/// (safe) rather than leaking the raw pointer value itself (unsafe).
pub fn type_contains_raw_ptr<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    match ty.kind() {
        TyKind::RawPtr(_, _) => true,
        TyKind::Tuple(elems) => elems.iter().any(|t| type_contains_raw_ptr(tcx, t)),
        TyKind::Adt(def, args) => {
            if args.iter().any(|arg| {
                if let Some(t) = arg.as_type() {
                    type_contains_raw_ptr(tcx, t)
                } else {
                    false
                }
            }) {
                return true;
            }
            let adt = tcx.adt_def(def.did());
            adt.all_fields()
                .any(|field| type_contains_raw_ptr(tcx, field_ty(tcx, field, args)))
        }
        _ => false,
    }
}

/// Resolve and normalize a struct field's type.
pub fn field_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    field: &FieldDef,
    args: impl std::borrow::Borrow<GenericArgsRef<'tcx>>,
) -> Ty<'tcx> {
    field.ty(tcx, *args.borrow()).skip_norm_wip()
}

/// The type of one part of a value: an element of a tuple or an array, or a
/// field of a struct or of an enum variant. Only an enum uses `variant`.
pub(crate) fn part_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
    variant: VariantIdx,
    field: FieldIdx,
) -> Option<Ty<'tcx>> {
    match ty.kind_ref() {
        TyKind::Tuple(fields) => fields.get(field.as_usize()).copied(),
        TyKind::Array(elem_ty, _) => Some(*elem_ty),
        TyKind::Adt(adt, args) => Some(field_ty(
            tcx,
            adt.variants().get(variant)?.fields.get(field)?,
            args,
        )),
        _ => None,
    }
}

/// Resolve a field-index path against its root type, including `Some`/`Ok` wrappers.
pub(crate) fn projected_field_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    mut ty: Ty<'tcx>,
    path: &[usize],
) -> Option<Ty<'tcx>> {
    for &index in path {
        ty = match ty.peel_refs().kind() {
            TyKind::Adt(adt, args) => {
                let variant = if adt.is_enum() {
                    adt.variants().iter().find(|variant| {
                        matches!(variant.name.as_str(), "Some" | "Ok")
                            && variant.fields.len() > index
                    })?
                } else {
                    adt.non_enum_variant()
                };
                field_ty(
                    tcx,
                    variant.fields.get(rustc_abi::FieldIdx::from_usize(index))?,
                    args,
                )
            }
            TyKind::Tuple(fields) => *fields.get(index)?,
            _ => return None,
        };
    }
    Some(ty)
}

/// Collect the layouts of every concrete implementor of a generic type
/// parameter's trait bounds (empty for non-param types).
fn generic_param_impl_layouts<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    ty: Ty<'tcx>,
) -> Vec<rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>> {
    if !matches!(ty.kind(), TyKind::Param(_)) {
        return Vec::new();
    }
    let typing_env = crate::compat::typing_env_post_analysis(tcx, caller);
    let clauses = std::iter::successors(Some(caller), |&did| tcx.clauses_of(did).parent)
        .flat_map(|did| tcx.clauses_of(did).clauses.iter().map(|(clause, _)| clause));
    for clause in clauses {
        let Some(trait_clause) = clause.as_trait_clause() else {
            continue;
        };
        let self_ty = trait_clause.self_ty().skip_binder();
        if self_ty != ty {
            continue;
        }
        let mut layouts = Vec::new();
        for impl_def_id in tcx.all_impls(trait_clause.def_id()) {
            let impl_ty = tcx.type_of(impl_def_id).skip_binder();
            if ty_has_param_const(impl_ty) {
                continue;
            }
            let Ok(Ok(layout)) = catch_panic(|| {
                tcx.layout_of(PseudoCanonicalInput {
                    typing_env,
                    value: impl_ty,
                })
            }) else {
                continue;
            };
            layouts.push(layout);
        }
        if !layouts.is_empty() {
            return layouts;
        }
    }
    Vec::new()
}

/// Min `align_of` over all implementors of a generic type parameter's trait
/// bounds (0 for non-param types).
pub fn min_align_of_generic_param<'tcx>(tcx: TyCtxt<'tcx>, caller: DefId, ty: Ty<'tcx>) -> u64 {
    generic_param_impl_layouts(tcx, caller, ty)
        .into_iter()
        .map(|l| layout_align_bytes(&l))
        .min()
        .unwrap_or(0)
}

/// Max `align_of` over all implementors of a generic type parameter's trait
/// bounds (0 for non-param types or a parameter without a bounded set of
/// implementors).
pub fn max_align_of_generic_param<'tcx>(tcx: TyCtxt<'tcx>, caller: DefId, ty: Ty<'tcx>) -> u64 {
    generic_param_impl_layouts(tcx, caller, ty)
        .into_iter()
        .map(|l| layout_align_bytes(&l))
        .max()
        .unwrap_or(0)
}

/// Follow a `parents` map (built by `proof::checker::cstr`'s
/// `body_parents`) from `start` to its root local, guarding against cycles.
pub fn follow_parents(parents: &FxHashMap<Local, Local>, start: Local) -> Local {
    let mut current = start;
    let mut seen = std::collections::HashSet::new();
    while seen.insert(current) {
        let Some(next) = parents.get(&current) else {
            break;
        };
        current = *next;
    }
    current
}

/// Resolve a local through `Cast` assignments back to its non-cast source.
pub fn resolve_through_casts<'tcx>(body: &Body<'tcx>, local: Local) -> Local {
    let mut current = local;
    let mut seen = std::collections::HashSet::new();
    while seen.insert(current) {
        let found = body.basic_blocks.iter().any(|data| {
            data.statements.iter().any(|stmt| {
                let StatementKind::Assign(assign) = &stmt.kind else {
                    return false;
                };
                let (target, rvalue) = assign.as_ref();
                if target.local != current || !target.projection.is_empty() {
                    return false;
                }
                if let Rvalue::Cast(_, operand, _) = rvalue {
                    #[allow(unreachable_patterns)]
                    match operand {
                        Operand::Copy(p) | Operand::Move(p) if p.projection.is_empty() => {
                            current = p.local;
                            return true;
                        }
                        _ => {}
                    }
                }
                false
            })
        });
        if !found {
            break;
        }
    }
    current
}

// ── Constant byte recovery from MIR ─────────────────────────────

fn operand_scalar_int(operand: &Operand<'_>) -> Option<u128> {
    let constant = match operand {
        Operand::Constant(c) => c,
        _ => return None,
    };
    constant
        .const_
        .try_to_scalar_int()
        .map(|s| s.to_uint(s.size()))
}

fn rvalue_const_bytes<'tcx>(tcx: TyCtxt<'tcx>, rvalue: &Rvalue<'tcx>) -> Option<Vec<u8>> {
    let constant = match rvalue {
        Rvalue::Use(Operand::Constant(constant), ..)
        | Rvalue::Cast(_, Operand::Constant(constant), _) => constant,
        _ => return None,
    };
    let value = constant
        .const_
        .eval(tcx, TypingEnv::fully_monomorphized(), DUMMY_SP)
        .ok()?;
    const_value_bytes(tcx, value, constant.const_.ty(), 0)
}

pub fn collect_all_const_bytes_worklist<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    root: Local,
) -> Vec<Vec<u8>> {
    let mut results: Vec<Vec<u8>> = Vec::new();
    let mut worklist: Vec<Local> = vec![root];
    let mut visited: std::collections::HashSet<Local> = std::collections::HashSet::new();

    while let Some(local) = worklist.pop() {
        if !visited.insert(local) {
            continue;
        }

        for data in body.basic_blocks.iter() {
            for statement in &data.statements {
                let StatementKind::Assign(assign) = &statement.kind else {
                    continue;
                };
                let (target, rvalue) = assign.as_ref();
                if target.local != local || !target.projection.is_empty() {
                    continue;
                }

                if let Rvalue::Ref(_, _, place) = rvalue {
                    if let Some(bytes) = const_bytes_for_local(tcx, body, place.local) {
                        results.push(bytes);
                    }
                    continue;
                }

                if let Rvalue::Use(operand, ..) = rvalue {
                    #[allow(unreachable_patterns)]
                    match operand {
                        Operand::Copy(p) | Operand::Move(p) => {
                            worklist.push(p.local);
                            if let Some(bytes) = const_bytes_for_local(tcx, body, p.local) {
                                results.push(bytes);
                            }
                            continue;
                        }
                        Operand::Constant(_) => {}
                        _ => continue,
                    }
                }

                if let Some(bytes) = rvalue_const_bytes(tcx, rvalue) {
                    results.push(bytes);
                }
            }
        }

        for data in body.basic_blocks.iter() {
            let terminator = &data.rapx_terminator();
            if let TerminatorKind::Call {
                destination,
                func,
                args,
                ..
            } = &terminator.kind
            {
                let dlocal = destination.local;
                if dlocal != local {
                    continue;
                }
                if !destination.projection.is_empty() {
                    continue;
                }
                if dep_callee_def_id(func).is_some_and(|d| {
                    tcx.is_diagnostic_item(Symbol::intern("box_assume_init_into_vec_unsafe"), d)
                }) && let Some(box_op) = args.first()
                    && let Operand::Copy(p) | Operand::Move(p) = &box_op.node
                    && p.projection.is_empty()
                {
                    worklist.push(p.local);
                }
            }
        }
    }

    collect_aggregate_const_bytes(tcx, body, &mut results);

    results
}

fn collect_aggregate_const_bytes<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    results: &mut Vec<Vec<u8>>,
) {
    for data in body.basic_blocks.iter() {
        for statement in &data.statements {
            let StatementKind::Assign(assign) = &statement.kind else {
                continue;
            };
            let (_, rvalue) = assign.as_ref();
            let Rvalue::Aggregate(_, operands) = rvalue else {
                continue;
            };
            if operands.len() < 2 {
                continue;
            }
            let last_op = operands.iter().last().unwrap();
            if !is_constant_zero(last_op) {
                continue;
            }
            let mut all_nonzero = true;
            for op in operands.iter().take(operands.len() - 1) {
                if !aggregate_op_is_nonzero(tcx, body, op) {
                    all_nonzero = false;
                    break;
                }
            }
            if all_nonzero {
                let len = operands.len();
                let mut bytes = vec![b'x'; len - 1];
                bytes.push(0);
                results.push(bytes);
            }
        }
    }
}

pub fn const_bytes_for_local<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    root: Local,
) -> Option<Vec<u8>> {
    for data in body.basic_blocks.iter() {
        for statement in &data.statements {
            let StatementKind::Assign(assign) = &statement.kind else {
                continue;
            };
            let (target, rvalue) = assign.as_ref();
            if target.local != root || !target.projection.is_empty() {
                continue;
            }
            if let Rvalue::Ref(_, _, place) = rvalue {
                let deref_local = place.local;
                if let Some(bytes) = const_bytes_for_local(tcx, body, deref_local) {
                    return Some(bytes);
                }
                continue;
            }
            if let Rvalue::Use(operand, ..) = rvalue {
                #[allow(unreachable_patterns)]
                match operand {
                    Operand::Copy(p) | Operand::Move(p) => {
                        if let Some(bytes) = const_bytes_for_local(tcx, body, p.local) {
                            return Some(bytes);
                        }
                        continue;
                    }
                    Operand::Constant(_) => {}
                    _ => continue,
                }
            }
            if let Rvalue::Cast(_, operand, _) = rvalue {
                if let Operand::Copy(p) | Operand::Move(p) = operand
                    && p.projection.is_empty()
                    && let Some(bytes) = const_bytes_for_local(tcx, body, p.local)
                {
                    return Some(bytes);
                }
                continue;
            }
            return rvalue_const_bytes(tcx, rvalue);
        }
    }
    None
}

fn aggregate_op_is_nonzero<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    operand: &Operand<'tcx>,
) -> bool {
    if is_constant_zero(operand) {
        return false;
    }
    if const_operand_bytes(tcx, operand).is_some() {
        return true;
    }
    match operand {
        Operand::Copy(p) | Operand::Move(p) if p.projection.is_empty() => {
            for data in body.basic_blocks.iter() {
                let terminator = &data.rapx_terminator();
                if let TerminatorKind::Call {
                    destination, func, ..
                } = &terminator.kind
                    && destination.local == p.local
                    && destination.projection.is_empty()
                {
                    return fn_always_returns_nonzero(tcx, func);
                }
            }
            false
        }
        Operand::Constant(_) => operand_scalar_int(operand).is_some_and(|v| v != 0),
        _ => false,
    }
}

fn is_constant_zero(operand: &Operand<'_>) -> bool {
    operand_scalar_int(operand) == Some(0)
}

fn fn_always_returns_nonzero<'tcx>(tcx: TyCtxt<'tcx>, func: &Operand<'tcx>) -> bool {
    let Some(fn_def_id) = dep_callee_def_id(func) else {
        return false;
    };
    if !tcx.is_mir_available(fn_def_id) {
        return false;
    }
    let callee_body = tcx.optimized_mir(fn_def_id);

    let mut has_return = false;
    for bb_data in callee_body.basic_blocks.iter() {
        let terminator = &bb_data.rapx_terminator();
        if matches!(terminator.kind, TerminatorKind::Return) {
            has_return = true;
        }
        for stmt in &bb_data.statements {
            let StatementKind::Assign(assign) = &stmt.kind else {
                continue;
            };
            let (target, rvalue) = assign.as_ref();
            if target.local != Local::from_usize(0) || !target.projection.is_empty() {
                continue;
            }
            if !rvalue_is_nonzero(rvalue) {
                return false;
            }
        }
    }

    has_return
}

fn rvalue_is_nonzero(rvalue: &Rvalue<'_>) -> bool {
    match rvalue {
        #[allow(unreachable_patterns)]
        Rvalue::Use(operand, ..) => match operand {
            Operand::Constant(_) => operand_scalar_int(operand).is_some_and(|v| v != 0),
            Operand::Copy(_) | Operand::Move(_) => true,
            _ => false,
        },
        _ => false,
    }
}
