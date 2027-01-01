//! Conservative effect inspection over concrete MIR and compiler primitives.

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use rustc_hir::def_id::DefId;
use rustc_middle::{
    middle::codegen_fn_attrs::CodegenFnAttrFlags,
    mir::{
        BasicBlock, BinOp, Body, BorrowKind, CastKind, ConstOperand, Local, Location,
        NonDivergingIntrinsic, Operand, Place, ProjectionElem, RETURN_PLACE, RawPtrKind, Rvalue,
        START_BLOCK, Statement, StatementKind, Terminator, TerminatorKind, UnOp, UnwindAction,
        visit::Visitor,
    },
    ty::{
        EarlyBinder, Instance, InstanceKind, ShimKind, Ty, TyCtxt, TyKind, TypeFlags,
        TypeVisitableExt, TypingEnv,
    },
};

use crate::{
    analysis::dataflow::call_write,
    compat::{FxHashMap, FxHashSet, MirTerminatorExt as _, Spanned, typing_env_post_analysis},
    def_ids::{diagnostic_api, intrinsic_api, lang_api, other_api, type_ids},
    util::mir_utils,
};

/// Only scalar operations with local destinations. Callers decide which
/// operands are readable and whether they can prove remainder defined.
pub(crate) fn pure_scalar_statement<'tcx>(
    stmt: &Statement<'tcx>,
    allow_remainder: bool,
    readable: impl Fn(&Operand<'tcx>) -> bool,
) -> bool {
    let rv = match &stmt.kind {
        StatementKind::Assign(a) if a.0.projection.is_empty() => &a.1,
        StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop => {
            return true;
        }
        _ => return false,
    };
    match rv {
        Rvalue::Use(op, ..) | Rvalue::UnaryOp(UnOp::Not, op) => readable(op),
        Rvalue::BinaryOp(op, operands) => {
            (matches!(
                op,
                BinOp::Eq
                    | BinOp::Ne
                    | BinOp::Lt
                    | BinOp::Le
                    | BinOp::Gt
                    | BinOp::Ge
                    | BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul
                    | BinOp::BitAnd
                    | BinOp::BitOr
                    | BinOp::BitXor
            ) || (allow_remainder && *op == BinOp::Rem))
                && readable(&operands.0)
                && readable(&operands.1)
        }
        _ => false,
    }
}

/// Where a standard write API guarantees an initialized pointee on normal
/// return. The VM still executes the call; consumers use this only to relate
/// its write to a caller-owned location.
#[derive(Clone, Copy)]
pub(crate) enum InitializedWriteLocation {
    ReturnedRef,
    PointerArg(usize),
}

/// Normal-return effects of private, owning iterators. After exhaustion
/// their drop glue cannot call an element destructor or a custom allocator.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum OwnedIteratorCall {
    IntoIter,
    /// Static capacity, if known. This is not a remaining item count.
    Next(Option<u64>),
}

fn owned_next<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<OwnedIteratorCall> {
    let TyKind::Adt(adt, args) = ty.kind() else {
        return None;
    };
    if type_ids::is_array_into_iter(tcx, adt.did()) {
        return Some(OwnedIteratorCall::Next(
            args.const_at(1).try_to_target_usize(tcx),
        ));
    }
    (type_ids::is_std_vec_into_iter(adt.did())
        && type_ids::is_global_allocator(tcx, args.type_at(1)))
    .then_some(OwnedIteratorCall::Next(None))
}

pub(crate) fn owned_iterator_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    func: &Operand<'tcx>,
    args: &[Spanned<Operand<'tcx>>],
) -> Option<OwnedIteratorCall> {
    let (callee, _) = func.const_fn_def()?;
    let [receiver] = args else { return None };
    let ty = receiver.node.ty(&body.local_decls, tcx);
    if lang_api::is_iterator_next(tcx, callee) {
        let TyKind::Ref(_, iter, rustc_middle::ty::Mutability::Mut) = ty.kind_ref() else {
            return None;
        };
        return owned_next(tcx, *iter);
    }
    if !lang_api::matches(tcx, callee, lang_api::LangItem::IntoIterIntoIter) {
        return None;
    }
    let supported = match ty.kind() {
        TyKind::Array(..) => true,
        TyKind::Adt(adt, args) if type_ids::is_std_vec(adt.did()) => {
            type_ids::is_global_allocator(tcx, args.type_at(1))
        }
        TyKind::Adt(adt, args) if type_ids::is_std_box(adt.did()) => {
            matches!(args.type_at(0).kind(), TyKind::Slice(_))
                && type_ids::is_global_allocator(tcx, args.type_at(1))
        }
        _ => owned_next(tcx, ty).is_some(),
    };
    supported.then_some(OwnedIteratorCall::IntoIter)
}

pub(crate) fn is_std_slice_iterator_next<'tcx>(tcx: TyCtxt<'tcx>, func: &Operand<'tcx>) -> bool {
    func.const_fn_def().is_some_and(|(callee, args)| {
        other_api::is_slice_iterator_next(tcx, callee, args.types().next())
    })
}

pub(crate) fn initialized_write_location<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    body: &Body<'tcx>,
    func: &Operand<'tcx>,
    args: &[Spanned<Operand<'tcx>>],
) -> Option<InitializedWriteLocation> {
    let (callee, _) = func.const_fn_def()?;
    if other_api::is_maybe_uninit_write(tcx, callee) {
        Some(InitializedWriteLocation::ReturnedRef)
    } else if diagnostic_api::is_plain_ptr_write(tcx, callee)
        || other_api::raw_pointer_method(tcx, callee) == Some(other_api::RawPointerMethod::Write)
    {
        Some(InitializedWriteLocation::PointerArg(0))
    } else {
        // The existing MIR write analysis can establish a whole-element
        // write through a wrapper. Restrict this transfer to integer pointees
        // (every bit pattern is valid) and calls whose other effects are
        // confined to that receiver.
        let first = args.first()?;
        let TyKind::RawPtr(element, rustc_middle::ty::Mutability::Mut) =
            first.node.ty(body, tcx).kind_ref()
        else {
            return None;
        };
        if !matches!(element.kind(), TyKind::Int(_) | TyKind::Uint(_))
            || !call_writes_only_receiver_on_return(tcx, caller, func)
        {
            return None;
        }
        let size = mir_utils::layout_of_ty(tcx, caller, *element)?.size.bytes() as i128;
        (size > 0
            && call_write::nonempty_call_writes(tcx, caller, body, func, args, |_| None)
                .get(&0)
                .is_some_and(|written| *written >= size))
        .then_some(InitializedWriteLocation::PointerArg(0))
    }
}

fn resolve<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    func: &Operand<'tcx>,
) -> Option<Instance<'tcx>> {
    let (callee, args) = func.const_fn_def()?;
    Instance::try_resolve(tcx, env, callee, args).ok().flatten()
}

/// The compiler calls Box's own Drop implementation after moving the
/// payload out. This only covers freeing global storage. Any payload drop
/// or allocator callback must still pass its own effect check.
pub(crate) fn global_box_deallocation<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    func: &Operand<'tcx>,
    args: &[Spanned<Operand<'tcx>>],
) -> bool {
    let [arg] = args else { return false };
    let ty = arg.node.ty(&body.local_decls, tcx);
    resolve(
        tcx,
        typing_env_post_analysis(tcx, body.source.def_id()),
        func,
    )
    .is_some_and(|inst| {
        other_api::is_global_box_destructor(tcx, inst.def_id(), ty)
            && other_api::uses_default_global_allocator(tcx)
    })
}

pub(crate) fn instantiated_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    instance: Instance<'tcx>,
) -> Option<Body<'tcx>> {
    if !matches!(instance.def, InstanceKind::Item(_)) || !tcx.is_mir_available(instance.def_id()) {
        return None;
    }
    instance
        .try_instantiate_mir_and_normalize_erasing_regions(
            tcx,
            env,
            EarlyBinder::bind(tcx, tcx.optimized_mir(instance.def_id()).clone()),
        )
        .ok()
}

/// Add a call edge only when it cannot close a cycle in the inspected graph.
pub(crate) fn insert_acyclic_call(
    calls: &mut FxHashMap<DefId, FxHashSet<DefId>>,
    caller: DefId,
    callee: DefId,
) -> bool {
    let mut reachable = vec![callee];
    let mut seen = FxHashSet::default();
    while let Some(next) = reachable.pop() {
        if next == caller {
            return false;
        }
        if seen.insert(next)
            && let Some(children) = calls.get(&next)
        {
            reachable.extend(children.iter().copied());
        }
    }
    calls.entry(caller).or_default().insert(callee);
    true
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum StoragePolicy {
    Preserve,
    Reborrow,
    ReborrowPreserve,
    LocalReborrow,
    RawAddress,
    ReferentAccess,
    Private,
}

/// Check the receiver binding and all reachable storage, including cleanup.
/// A mutable receiver is fine when the body only reads through it. Pointer
/// reads still have separate verification obligations at their call sites.
pub(crate) fn reads_receiver_without_writing(tcx: TyCtxt<'_>, target: DefId) -> bool {
    let body = tcx.optimized_mir(target);
    let receiver = Local::from_usize(1);
    if body.arg_count == 0
        || !body.local_decls[receiver].ty.is_ref()
        || moves_from_indirect_place(body)
    {
        return false;
    }
    let private = |place: &Place<'_>| place.local != receiver && !place.is_indirect();
    body.basic_blocks.iter().all(|block| {
        block.statements.iter().all(|stmt| match &stmt.kind {
            StatementKind::Assign(pair) => {
                private(&pair.0)
                    && matches!(
                        &pair.1,
                        Rvalue::Use(..)
                            | Rvalue::CopyForDeref(..)
                            | Rvalue::Discriminant(..)
                            | Rvalue::Ref(_, BorrowKind::Shared, _)
                            | Rvalue::RawPtr(RawPtrKind::Const, _)
                            | Rvalue::Aggregate(..)
                            | Rvalue::UnaryOp(..)
                            | Rvalue::BinaryOp(..)
                            | Rvalue::Cast(..)
                    )
            }
            StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => *l != receiver,
            StatementKind::Nop => true,
            _ => false,
        }) && match &block.rapx_terminator().kind {
            TerminatorKind::Goto { .. }
            | TerminatorKind::SwitchInt { .. }
            | TerminatorKind::Return
            | TerminatorKind::Unreachable
            | TerminatorKind::UnwindResume
            | TerminatorKind::UnwindTerminate(_) => true,
            TerminatorKind::Call {
                func, destination, ..
            } if private(destination) => func.const_fn_def().is_some_and(|(id, _)| {
                diagnostic_api::is_ptr_is_null(tcx, id)
                    || matches!(
                        diagnostic_api::memory_api(tcx, id),
                        Some(
                            diagnostic_api::MemoryApi::Read
                                | diagnostic_api::MemoryApi::ReadUnaligned
                        )
                    ) && tcx.type_is_copy_modulo_regions(
                        typing_env_post_analysis(tcx, target),
                        destination.ty(body, tcx).ty,
                    )
            }),
            _ => false,
        }
    })
}

/// Inspect the blocks that can reach a normal or unwind exit. Unsafe calls
/// still require their own checkpoint proofs.
pub(crate) fn call_preserves_storage<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    func: &Operand<'tcx>,
) -> bool {
    let env = typing_env_post_analysis(tcx, caller);
    inspect_call(
        tcx,
        env,
        func,
        &[],
        StoragePolicy::Preserve,
        true,
        &[],
        &mut FxHashSet::default(),
    ) || scalar_call_uses_only_local_storage(tcx, caller, func)
}

/// Inspect only effects that can reach the call's normal continuation.
pub(crate) fn call_preserves_storage_on_return<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    func: &Operand<'tcx>,
) -> bool {
    let env = typing_env_post_analysis(tcx, caller);
    if let Some((callee, args)) = func.const_fn_def()
        && diagnostic_api::is_drop(tcx, callee)
        && let Some(ty) = args.types().next()
    {
        return drop_preserves_other_storage(tcx, env, ty);
    }
    // A postcondition alone says nothing about writes. For a closed trait,
    // require every possible implementation to preserve storage on return.
    if let Some((callee, args)) = func.const_fn_def()
        && args.len() == 1
        && args
            .types()
            .next()
            .is_some_and(|ty| matches!(ty.kind(), TyKind::Param(_)))
        && let Some(id) = tcx.trait_of_assoc(callee)
        && let Some(types) = mir_utils::closed_trait_types(tcx, id)
    {
        return types.into_iter().all(|ty| {
            let args = tcx.mk_args(&[ty.into()]);
            Instance::try_resolve(tcx, env, callee, args)
                .ok()
                .flatten()
                .is_some_and(|instance| instance_preserves_storage(tcx, env, instance))
        });
    }
    inspect_call(
        tcx,
        env,
        func,
        &[],
        StoragePolicy::Preserve,
        false,
        &[],
        &mut FxHashSet::default(),
    ) || scalar_call_uses_only_local_storage(tcx, caller, func)
}

/// Allow normal-return writes rooted in the first argument. The caller must
/// separately prove that this argument borrows its private storage.
pub(crate) fn call_writes_only_receiver_on_return<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    func: &Operand<'tcx>,
) -> bool {
    inspect_call(
        tcx,
        typing_env_post_analysis(tcx, caller),
        func,
        &[],
        StoragePolicy::Private,
        false,
        &[Local::from_usize(1)],
        &mut FxHashSet::default(),
    )
}

/// Inspect a known method body when the caller has already resolved its
/// implementation. Only writes through the receiver are allowed to return.
pub(crate) fn body_writes_only_receiver_on_return<'tcx>(
    tcx: TyCtxt<'tcx>,
    method: DefId,
    body: &Body<'tcx>,
) -> bool {
    inspect_body(
        tcx,
        typing_env_post_analysis(tcx, method),
        body,
        StoragePolicy::Private,
        false,
        &[Local::from_usize(1)],
        &mut FxHashSet::default(),
        None,
    )
}

// A closed bound on a caller parameter lets us inspect a generic call
// exhaustively, including supertrait calls and inherent slice methods.
fn inspect_closed_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    func: &Operand<'tcx>,
    policy: StoragePolicy,
    may_unwind: bool,
) -> bool {
    let Some((callee, args)) = func.const_fn_def() else {
        return false;
    };
    let env = typing_env_post_analysis(tcx, caller);
    args.types().any(|ty| {
        mir_utils::all_param_instances(tcx, caller, ty, |_, subst| {
            let args = EarlyBinder::bind(tcx, args)
                .instantiate(tcx, subst)
                .skip_norm_wip();
            Instance::try_resolve(tcx, env, callee, args)
                .ok()
                .flatten()
                .is_some_and(|instance| {
                    inspect_instance(
                        tcx,
                        env,
                        instance,
                        policy,
                        may_unwind,
                        &[],
                        &mut FxHashSet::default(),
                    )
                })
        })
    })
}

/// A call may derive mutable references without writing through them.
pub(crate) fn call_reborrows_without_writing<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    func: &Operand<'tcx>,
    args: &[Spanned<Operand<'tcx>>],
    may_unwind: bool,
) -> bool {
    let policy = if may_unwind {
        StoragePolicy::ReborrowPreserve
    } else {
        StoragePolicy::Reborrow
    };
    inspect_call(
        tcx,
        typing_env_post_analysis(tcx, caller),
        func,
        args,
        policy,
        may_unwind,
        &[],
        &mut FxHashSet::default(),
    ) || scalar_call_uses_only_local_storage(tcx, caller, func)
        || inspect_closed_call(tcx, caller, func, policy, may_unwind)
}

/// Check that a call uses only storage reachable from its arguments or locals.
/// With a raw address argument, allow address arithmetic and metadata reads only.
pub(crate) fn call_uses_only_argument_storage<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    func: &Operand<'tcx>,
    args: &[Spanned<Operand<'tcx>>],
    raw_address: bool,
) -> bool {
    let policy = if raw_address {
        StoragePolicy::RawAddress
    } else {
        StoragePolicy::LocalReborrow
    };
    inspect_call(
        tcx,
        typing_env_post_analysis(tcx, caller),
        func,
        args,
        policy,
        true,
        &[],
        &mut FxHashSet::default(),
    ) || inspect_closed_call(tcx, caller, func, policy, true)
}

/// Prove that a call only forwards addresses or metadata and leaves referents untouched.
pub(crate) fn call_avoids_referent_access<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    func: &Operand<'tcx>,
    args: &[Spanned<Operand<'tcx>>],
) -> bool {
    inspect_call(
        tcx,
        typing_env_post_analysis(tcx, caller),
        func,
        args,
        StoragePolicy::ReferentAccess,
        true,
        &[],
        &mut FxHashSet::default(),
    )
}

/// Prove that every referent access in this body is among the inspected statements.
pub(crate) fn referent_access_is_covered<'tcx>(
    tcx: TyCtxt<'tcx>,
    callee: DefId,
    body: &Body<'tcx>,
    covered: &dyn Fn(&Statement<'tcx>) -> bool,
) -> bool {
    inspect_body(
        tcx,
        typing_env_post_analysis(tcx, callee),
        body,
        StoragePolicy::ReferentAccess,
        true,
        &[],
        &mut FxHashSet::default(),
        Some(covered),
    )
}

pub(crate) fn scalar_call_uses_only_local_storage<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    func: &Operand<'tcx>,
) -> bool {
    let env = typing_env_post_analysis(tcx, caller);
    let Some(instance) = resolve(tcx, env, func) else {
        return false;
    };
    let Some(body) = instantiated_body(tcx, env, instance) else {
        return false;
    };
    let scalar = |ty: Ty<'_>| ty.is_bool() || ty.is_integral() || ty.is_unit();
    scalar(body.return_ty())
        && body.args_iter().all(|arg| scalar(body.local_decls[arg].ty))
        && inspect_body(
            tcx,
            env,
            &body,
            StoragePolicy::Private,
            true,
            &[],
            &mut [instance].into_iter().collect(),
            None,
        )
}

/// Check that dropping a value cannot change other storage on its normal continuation.
pub(crate) fn drop_preserves_other_storage<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    ty: Ty<'tcx>,
) -> bool {
    !ty.needs_drop(tcx, env)
        || !mir_utils::ty_has_type_param(ty)
            && inspect_drop(tcx, env, ty, false, &mut FxHashSet::default())
}

fn inspect_drop<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    ty: Ty<'tcx>,
    may_unwind: bool,
    stack: &mut FxHashSet<Instance<'tcx>>,
) -> bool {
    let Some(callee) = lang_api::get(tcx, lang_api::LangItem::DropGlue) else {
        return false;
    };
    Instance::try_resolve(tcx, env, callee, tcx.mk_args(&[ty.into()]))
        .ok()
        .flatten()
        .is_some_and(|drop| {
            // The first argument points at the consumed object. Pointer values
            // loaded from the object do not inherit its private provenance.
            inspect_instance(
                tcx,
                env,
                drop,
                StoragePolicy::Private,
                may_unwind,
                &[Local::from_usize(1)],
                stack,
            )
        })
}

fn inspect_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    func: &Operand<'tcx>,
    args: &[Spanned<Operand<'tcx>>],
    policy: StoragePolicy,
    may_unwind: bool,
    private_args: &[Local],
    stack: &mut FxHashSet<Instance<'tcx>>,
) -> bool {
    let Some((callee, _)) = func.const_fn_def() else {
        return false;
    };
    // Slice `next` only moves the receiver's cursor and yields a borrow of
    // the element. Its element storage is not written on normal return.
    if policy == StoragePolicy::Private
        && private_args.contains(&Local::from_usize(1))
        && args.len() == 1
        && is_std_slice_iterator_next(tcx, func)
    {
        return true;
    }
    if lang_api::is_panic_family(tcx, callee)
        || lang_api::matches(tcx, callee, lang_api::LangItem::PanicImpl)
    {
        return true;
    }
    if policy == StoragePolicy::ReferentAccess
        && args.len() == 1
        && other_api::is_box_new(tcx, callee)
    {
        return true;
    }
    if let Some(intrinsic) = intrinsic_api::identify(tcx, Some(callee)) {
        use intrinsic_api::Intrinsic::*;
        return match intrinsic {
            Assume
            | UbChecks
            | PtrMetadata
            | PtrOffsetFrom
            | PtrOffsetFromUnsigned
            | Abort
            | AbortImmediate
            | AssertInhabited
            | SaturatingAdd
            | SaturatingSub
            | SelectUnpredictable => true,
            CallerLocation => policy != StoragePolicy::Private,
            BlackBox => policy == StoragePolicy::ReferentAccess,
            Offset | ArithOffset | UncheckedAdd | UncheckedSub | UncheckedMul => {
                policy != StoragePolicy::Preserve && policy != StoragePolicy::Private
            }
            // Runtime verification follows the runtime callback of the intrinsic.
            ConstEvalSelect => args.get(2).is_some_and(|runtime| {
                inspect_call(tcx, env, &runtime.node, &[], policy, may_unwind, &[], stack)
            }),
            _ => false,
        };
    }
    let Some(instance) = resolve(tcx, env, func) else {
        return false;
    };
    inspect_instance(tcx, env, instance, policy, may_unwind, private_args, stack)
}

pub(crate) fn instance_preserves_storage<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    instance: Instance<'tcx>,
) -> bool {
    inspect_instance(
        tcx,
        env,
        instance,
        StoragePolicy::Preserve,
        false,
        &[],
        &mut FxHashSet::default(),
    )
}

fn inspect_instance<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    instance: Instance<'tcx>,
    policy: StoragePolicy,
    may_unwind: bool,
    private_args: &[Local],
    stack: &mut FxHashSet<Instance<'tcx>>,
) -> bool {
    if policy == StoragePolicy::Private
        && matches!(
            instance.def,
            InstanceKind::Shim(ShimKind::DropGlue(_, None))
        )
    {
        return true;
    }
    if !stack.insert(instance) {
        return false;
    }
    let body = if policy == StoragePolicy::Private
        && matches!(instance.def, InstanceKind::Shim(ShimKind::DropGlue(..)))
    {
        instance
            .try_instantiate_mir_and_normalize_erasing_regions(
                tcx,
                env,
                EarlyBinder::bind(tcx, tcx.instance_mir(instance.def).clone()),
            )
            .ok()
    } else {
        instantiated_body(tcx, env, instance)
    };
    let proved = body.as_ref().is_some_and(|body| {
        inspect_body(
            tcx,
            env,
            body,
            policy,
            may_unwind,
            private_args,
            stack,
            None,
        )
    });
    stack.remove(&instance);
    proved
}

fn inspect_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    policy: StoragePolicy,
    may_unwind: bool,
    private_args: &[Local],
    stack: &mut FxHashSet<Instance<'tcx>>,
    covered: Option<&dyn Fn(&Statement<'tcx>) -> bool>,
) -> bool {
    let local_storage = matches!(
        policy,
        StoragePolicy::LocalReborrow | StoragePolicy::RawAddress | StoragePolicy::ReferentAccess
    );
    if local_storage && has_external_storage_constants(body) {
        return false;
    }
    if matches!(
        policy,
        StoragePolicy::ReborrowPreserve | StoragePolicy::Private
    ) && moves_from_indirect_place(body)
    {
        return false;
    }
    if policy == StoragePolicy::Private {
        let mut external = ExternalConstant(false);
        external.visit_body(body);
        if external.0 {
            return false;
        }
    }
    let can_write_referent = policy == StoragePolicy::ReborrowPreserve
        || policy == StoragePolicy::Private && !private_args.is_empty();
    let exits = if local_storage {
        runtime_reachable_blocks(tcx, body)
    } else {
        blocks_reaching_exit(body, may_unwind)
    };
    exits.into_iter().all(|block| {
        let data = &body.basic_blocks[block];
        // Debug UB checks construct fmt::Arguments using pointer transmutes
        // on their abort edge. Those temporaries cannot reach a returning path.
        let panic_message = if matches!(
            policy,
            StoragePolicy::RawAddress | StoragePolicy::LocalReborrow
        ) && let TerminatorKind::Call {
            func,
            target: None,
            unwind: UnwindAction::Unreachable,
            ..
        } = &data.rapx_terminator().kind
            && func
                .const_fn_def()
                .is_some_and(|(id, _)| other_api::is_panic_nounwind_fmt(tcx, id))
        {
            other_api::is_ub_check(tcx, body.source.def_id())
                && !has_indirect_access(data, block, false, None)
        } else {
            false
        };
        if matches!(
            policy,
            StoragePolicy::RawAddress | StoragePolicy::ReferentAccess
        ) && has_indirect_access(
            data,
            block,
            policy == StoragePolicy::ReferentAccess,
            covered,
        ) {
            return false;
        }
        data.statements
            .iter()
            .all(|statement| match &statement.kind {
                StatementKind::Assign(assign) => {
                    (!assign
                        .0
                        .projection
                        .iter()
                        .any(|projection| matches!(projection, ProjectionElem::Deref))
                        || (can_write_referent
                            && private_place(
                                body,
                                &assign.0,
                                private_args,
                                &mut FxHashSet::default(),
                            )))
                        && match &assign.1 {
                            Rvalue::Ref(_, BorrowKind::Mut { .. }, place) => {
                                policy != StoragePolicy::Preserve
                                    || !place.projection.iter().any(|projection| {
                                        matches!(projection, ProjectionElem::Deref)
                                    })
                            }
                            Rvalue::Use(..)
                            | Rvalue::CopyForDeref(..)
                            | Rvalue::Ref(..)
                            | Rvalue::RawPtr(..)
                            | Rvalue::Aggregate(..)
                            | Rvalue::Discriminant(..)
                            | Rvalue::UnaryOp(..)
                            | Rvalue::BinaryOp(..)
                            | Rvalue::Repeat(..)
                            | Rvalue::Cast(
                                CastKind::IntToInt
                                | CastKind::PtrToPtr
                                | CastKind::PointerCoercion(..),
                                ..,
                            ) => true,
                            Rvalue::Cast(CastKind::Transmute, _, ty) => {
                                (!local_storage && policy != StoragePolicy::Private)
                                    || policy == StoragePolicy::ReferentAccess
                                    || panic_message
                                    || ty.is_integral()
                                    || ty.is_bool()
                            }
                            _ => false,
                        }
                }
                StatementKind::Intrinsic(intrinsic) => {
                    matches!(**intrinsic, NonDivergingIntrinsic::Assume(_))
                }
                StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::Nop => true,
                #[cfg(rapx_mir_storage_alloc)]
                StatementKind::StorageAlloc(_) => true,
                _ => false,
            })
            && match &data.rapx_terminator().kind {
                TerminatorKind::Goto { .. }
                | TerminatorKind::SwitchInt { .. }
                | TerminatorKind::Return
                | TerminatorKind::Unreachable
                | TerminatorKind::UnwindResume
                | TerminatorKind::UnwindTerminate(_)
                | TerminatorKind::Assert { .. } => true,
                TerminatorKind::Call {
                    func,
                    args,
                    destination,
                    unwind,
                    ..
                } => {
                    let private = if can_write_referent {
                        args.iter()
                            .enumerate()
                            .filter_map(|(index, arg)| {
                                let local = arg.node.place()?.as_local()?;
                                let ty = body.local_decls[local].ty;
                                ((ty.is_ref() || ty.is_raw_ptr())
                                    && private_pointer(
                                        body,
                                        local,
                                        private_args,
                                        &mut FxHashSet::default(),
                                    ))
                                .then_some(Local::from_usize(index + 1))
                            })
                            .collect()
                    } else {
                        Vec::new()
                    };
                    destination.as_local().is_some()
                        && (panic_message
                            || inspect_call(
                                tcx,
                                env,
                                func,
                                args,
                                policy,
                                call_may_unwind(*unwind, may_unwind),
                                &private,
                                stack,
                            ))
                }
                TerminatorKind::Drop { place, unwind, .. } => {
                    let ty = place.ty(&body.local_decls, tcx).ty;
                    if !ty.needs_drop(tcx, env) {
                        policy == StoragePolicy::Private || place.as_local().is_some()
                    } else {
                        policy == StoragePolicy::Private
                            && private_place(body, place, private_args, &mut FxHashSet::default())
                            && inspect_drop(
                                tcx,
                                env,
                                ty,
                                call_may_unwind(*unwind, may_unwind),
                                stack,
                            )
                    }
                }
                _ => false,
            }
    })
}

/// Respect the compiler's runtime-check flags without dropping an executed panic path.
fn runtime_reachable_blocks(tcx: TyCtxt<'_>, body: &Body<'_>) -> FxHashSet<BasicBlock> {
    let mut pending = vec![START_BLOCK];
    let mut reachable = FxHashSet::default();
    while let Some(block) = pending.pop() {
        if !reachable.insert(block) {
            continue;
        }
        let data = &body.basic_blocks[block];
        let term = data.rapx_terminator();
        if let TerminatorKind::SwitchInt { discr, targets } = &term.kind {
            let checks = match discr {
                Operand::RuntimeChecks(checks) => Some(*checks),
                Operand::Move(place) | Operand::Copy(place) if place.as_local().is_some() => {
                    data.statements.last().and_then(|statement| {
                        let StatementKind::Assign(assign) = &statement.kind else {
                            return None;
                        };
                        if let Rvalue::Use(Operand::RuntimeChecks(checks), ..) = &assign.1
                            && assign.0 == *place
                        {
                            Some(*checks)
                        } else {
                            None
                        }
                    })
                }
                _ => None,
            };
            if let Some(checks) = checks {
                pending.push(targets.target_for_value(u128::from(checks.value(tcx.sess))));
                continue;
            }
        }
        pending.extend(term.successors());
    }
    reachable
}

/// An indirect place may name a local slot through a single private pointer.
/// A pointer loaded from that slot carries no such guarantee.
fn private_place(
    body: &Body<'_>,
    place: &Place<'_>,
    private_args: &[Local],
    visited: &mut FxHashSet<Local>,
) -> bool {
    match place.projection.split_first() {
        Some((ProjectionElem::Deref, rest)) => {
            !rest
                .iter()
                .any(|projection| matches!(projection, ProjectionElem::Deref))
                && private_pointer(body, place.local, private_args, visited)
        }
        _ => !place
            .projection
            .iter()
            .any(|projection| matches!(projection, ProjectionElem::Deref)),
    }
}

fn private_pointer(
    body: &Body<'_>,
    local: Local,
    private_args: &[Local],
    visited: &mut FxHashSet<Local>,
) -> bool {
    if !visited.insert(local)
        || (local.as_usize() <= body.arg_count && !private_args.contains(&local))
    {
        return false;
    }
    let mut definition = None;
    for data in body.basic_blocks.iter() {
        for statement in &data.statements {
            let StatementKind::Assign(assign) = &statement.kind else {
                continue;
            };
            if let Rvalue::Ref(_, _, place) | Rvalue::RawPtr(_, place) = &assign.1
                && place.local == local
                && !matches!(place.projection.first(), Some(ProjectionElem::Deref))
            {
                // A call with access to the pointer slot could replace its value.
                return false;
            }
            if assign.0.local == local
                && !matches!(assign.0.projection.first(), Some(ProjectionElem::Deref))
                && (assign.0.as_local().is_none() || definition.replace(&assign.1).is_some())
            {
                return false;
            }
        }
        if matches!(&data.rapx_terminator().kind, TerminatorKind::Call { destination, .. } if destination.local == local)
        {
            return false;
        }
    }
    match definition {
        Some(Rvalue::Ref(_, _, place) | Rvalue::RawPtr(_, place)) => {
            private_place(body, place, private_args, visited)
        }
        Some(Rvalue::Use(Operand::Copy(place) | Operand::Move(place), ..)) => place
            .as_local()
            .is_some_and(|source| private_pointer(body, source, private_args, visited)),
        None => private_args.contains(&local),
        _ => false,
    }
}

fn has_indirect_access<'tcx>(
    data: &rustc_middle::mir::BasicBlockData<'tcx>,
    block: BasicBlock,
    address_only_reborrows: bool,
    covered: Option<&dyn Fn(&Statement<'tcx>) -> bool>,
) -> bool {
    use rustc_middle::mir::visit::PlaceContext;

    struct IndirectAccess {
        accesses: bool,
        address_only_reborrows: bool,
    }
    impl<'tcx> Visitor<'tcx> for IndirectAccess {
        fn visit_place(&mut self, place: &Place<'tcx>, _: PlaceContext, _: Location) {
            self.accesses |= place
                .projection
                .iter()
                .any(|p| matches!(p, ProjectionElem::Deref));
        }

        fn visit_rvalue(&mut self, value: &Rvalue<'tcx>, location: Location) {
            if let Rvalue::RawPtr(_, place) | Rvalue::Ref(_, _, place) = value
                && (self.address_only_reborrows || matches!(value, Rvalue::RawPtr(..)))
            {
                // Taking an address through the input pointer need not load its referent.
                self.accesses |= place
                    .projection
                    .iter()
                    .skip(1)
                    .any(|p| matches!(p, ProjectionElem::Deref));
            } else {
                self.super_rvalue(value, location);
            }
        }
    }
    let mut access = IndirectAccess {
        accesses: false,
        address_only_reborrows,
    };
    for (statement_index, statement) in data.statements.iter().enumerate() {
        if !covered.is_some_and(|covered| covered(statement)) {
            access.visit_statement(
                statement,
                Location {
                    block,
                    statement_index,
                },
            );
        }
    }
    access.visit_terminator(
        data.rapx_terminator(),
        Location {
            block,
            statement_index: data.statements.len(),
        },
    );
    access.accesses
}

pub(crate) fn has_external_storage_constants(body: &Body<'_>) -> bool {
    struct ExternalStorage(bool);
    impl<'tcx> Visitor<'tcx> for ExternalStorage {
        fn visit_const_operand(&mut self, operand: &ConstOperand<'tcx>, _: Location) {
            let ty = operand.const_.ty();
            self.0 |= !(ty.is_integral()
                || ty.is_bool()
                || ty.is_unit()
                || matches!(ty.kind(), TyKind::FnDef(..))
                || matches!(ty.kind_ref(), TyKind::Ref(_, referent, rustc_middle::ty::Mutability::Not) if referent.is_str()));
        }
    }
    let mut check = ExternalStorage(false);
    check.visit_body(body);
    check.0
}

pub(crate) fn moves_from_indirect_place(body: &Body<'_>) -> bool {
    use rustc_middle::mir::visit::{NonMutatingUseContext, PlaceContext};

    struct IndirectMove(bool);

    impl<'tcx> Visitor<'tcx> for IndirectMove {
        fn visit_place(&mut self, place: &Place<'tcx>, context: PlaceContext, _: Location) {
            self.0 |= matches!(
                context,
                PlaceContext::NonMutatingUse(NonMutatingUseContext::Move)
            ) && place
                .projection
                .iter()
                .any(|projection| matches!(projection, ProjectionElem::Deref));
        }
    }

    let mut visitor = IndirectMove(false);
    visitor.visit_body(body);
    visitor.0
}

pub(crate) fn may_need_drop<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, ty: Ty<'tcx>) -> bool {
    needs_drop(tcx, typing_env_post_analysis(tcx, def_id), ty)
}

fn needs_drop<'tcx>(tcx: TyCtxt<'tcx>, env: TypingEnv<'tcx>, ty: Ty<'tcx>) -> bool {
    // Generic consts and placeholders can make rustc's `needs_drop` query fail.
    ty.has_type_flags(TypeFlags::HAS_CT_PARAM)
        || ty.has_non_region_placeholders()
        || ty.has_escaping_bound_vars()
        || ty.needs_drop(tcx, env)
}

/// A direct Box drop is only a deallocation when no payload glue runs
/// and the allocator cannot invoke user code.
pub(crate) fn only_deallocates_box<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    ty: Ty<'tcx>,
) -> bool {
    matches!(ty.kind(), TyKind::Adt(adt, args)
        if type_ids::is_std_box(adt.did())
            && type_ids::is_global_allocator(tcx, args.type_at(1))
            && !needs_drop(tcx, env, args.type_at(0))
            && other_api::uses_default_global_allocator(tcx))
}

fn drop_cannot_unwind<'tcx>(tcx: TyCtxt<'tcx>, env: TypingEnv<'tcx>, ty: Ty<'tcx>) -> bool {
    !needs_drop(tcx, env, ty) || only_deallocates_box(tcx, env, ty)
}

/// Whether `successor` is a cleanup block that cannot be reached.
pub(crate) fn is_dead_cleanup<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    terminator: &Terminator<'tcx>,
    successor: Option<BasicBlock>,
) -> bool {
    let caller = body.source.def_id();
    if let TerminatorKind::Drop {
        place,
        unwind: UnwindAction::Cleanup(target),
        ..
    } = &terminator.kind
    {
        return successor == Some(*target)
            && drop_cannot_unwind(
                tcx,
                typing_env_post_analysis(tcx, caller),
                place.ty(body, tcx).ty,
            );
    }
    matches!(
        &terminator.kind,
        TerminatorKind::Call { func, unwind: UnwindAction::Cleanup(target), .. }
            if successor == Some(*target)
                && never_unwinds(
                    tcx,
                    typing_env_post_analysis(tcx, caller),
                    func,
                    &mut FxHashSet::default(),
                )
    )
}

/// Whether a call of `func` cannot unwind.
fn never_unwinds<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    func: &Operand<'tcx>,
    stack: &mut FxHashSet<Instance<'tcx>>,
) -> bool {
    let Some((callee, _)) = func.const_fn_def() else {
        return false;
    };
    let flags = tcx.codegen_fn_attrs(callee).flags;
    if flags.contains(CodegenFnAttrFlags::NEVER_UNWIND) {
        return true;
    }
    let Some(instance) = resolve(tcx, env, func) else {
        return false;
    };
    if !stack.insert(instance) {
        return false;
    }
    let aborts = |unwind: &UnwindAction| {
        matches!(
            unwind,
            UnwindAction::Unreachable | UnwindAction::Terminate(_)
        )
    };
    let proved = instantiated_body(tcx, env, instance).is_some_and(|body| {
        body.basic_blocks
            .iter()
            .all(|data| match &data.rapx_terminator().kind {
                TerminatorKind::Goto { .. }
                | TerminatorKind::SwitchInt { .. }
                | TerminatorKind::Return
                | TerminatorKind::Unreachable
                | TerminatorKind::UnwindResume
                | TerminatorKind::UnwindTerminate(_) => true,
                TerminatorKind::Assert { unwind, .. } => aborts(unwind),
                TerminatorKind::Drop { place, unwind, .. } => {
                    aborts(unwind) || drop_cannot_unwind(tcx, env, place.ty(&body, tcx).ty)
                }
                TerminatorKind::Call { func, unwind, .. } => {
                    aborts(unwind) || never_unwinds(tcx, env, func, stack)
                }
                _ => false,
            })
    });
    stack.remove(&instance);
    proved
}

fn call_may_unwind(action: UnwindAction, may_unwind: bool) -> bool {
    matches!(action, UnwindAction::Cleanup(_))
        || may_unwind && matches!(action, UnwindAction::Continue)
}

/// Only returning or unwinding executions can affect the caller's exit state.
/// A diverging call with an aborting unwind action contributes neither exit.
fn blocks_reaching_exit(body: &Body<'_>, may_unwind: bool) -> FxHashSet<BasicBlock> {
    let predecessors = body.basic_blocks.predecessors();
    let mut pending = Vec::new();
    for (block, data) in body.basic_blocks.iter_enumerated() {
        let term = data.rapx_terminator();
        if matches!(
            term.kind,
            TerminatorKind::Return
                | TerminatorKind::TailCall { .. }
                | TerminatorKind::InlineAsm { .. }
                | TerminatorKind::Yield { .. }
        ) || may_unwind
            && (matches!(term.kind, TerminatorKind::UnwindResume)
                || matches!(term.unwind(), Some(UnwindAction::Continue)))
        {
            pending.push(block);
        }
    }
    let mut exits = FxHashSet::default();
    while let Some(block) = pending.pop() {
        if exits.insert(block) {
            pending.extend(predecessors[block].iter().copied());
        }
    }
    exits
}

// A private inspection starts with pointer-free arguments. References and raw
// pointers may then only originate in those calls' own storage.
struct ExternalConstant(bool);

impl<'tcx> Visitor<'tcx> for ExternalConstant {
    fn visit_const_operand(&mut self, operand: &ConstOperand<'tcx>, _: Location) {
        let ty = operand.const_.ty();
        self.0 |= !(ty.is_integral()
            || ty.is_bool()
            || ty.is_unit()
            || matches!(ty.kind(), TyKind::FnDef(..)));
    }
}

#[derive(Clone, Copy)]
enum LengthValue {
    Slice,
    Length,
}

fn is_slice_pointer(ty: Ty<'_>) -> bool {
    matches!(ty.kind(), TyKind::Ref(_, elem, _) | TyKind::RawPtr(elem, _) if matches!(elem.kind(), TyKind::Slice(_)))
}

/// Recognize a forwarder of its sole slice argument's metadata, including
/// copies, reborrows, and calls to other proven metadata forwarders.
pub(crate) fn returns_slice_metadata(tcx: TyCtxt<'_>, callee: DefId) -> bool {
    if !tcx.is_mir_available(callee) {
        return false;
    }
    let env = typing_env_post_analysis(tcx, callee);
    let mut pending = vec![(callee, tcx.optimized_mir(callee).clone())];
    let mut seen_instances = FxHashSet::default();
    let mut calls = FxHashMap::default();
    while let Some((owner, body)) = pending.pop() {
        let Some(callees) = metadata_body(tcx, env, &body) else {
            return false;
        };
        for instance in callees {
            if !insert_acyclic_call(&mut calls, owner, instance.def_id()) {
                return false;
            }
            if seen_instances.insert(instance) {
                let Some(body) = instantiated_body(tcx, env, instance) else {
                    return false;
                };
                pending.push((instance.def_id(), body));
            }
        }
    }
    true
}

fn metadata_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
) -> Option<Vec<Instance<'tcx>>> {
    use LengthValue::{Length, Slice};
    if body.arg_count != 1 || body.return_ty() != tcx.types.usize {
        return None;
    }
    let Some(arg) = body.args_iter().next() else {
        return None;
    };
    if !is_slice_pointer(body.local_decls[arg].ty) {
        return None;
    }
    let mut values = vec![None; body.local_decls.len()];
    values[arg.as_usize()] = Some(Slice);
    let value = |values: &[Option<LengthValue>], operand: &Operand<'_>| {
        values[operand.place()?.as_local()?.as_usize()]
    };
    let mut seen = FxHashSet::<BasicBlock>::default();
    let mut block = START_BLOCK;
    let mut callees = Vec::new();
    while seen.insert(block) {
        let data = &body.basic_blocks[block];
        for statement in &data.statements {
            match &statement.kind {
                StatementKind::Assign(assign) => {
                    let Some(dest) = assign.0.as_local() else {
                        return None;
                    };
                    values[dest.as_usize()] = match &assign.1 {
                        Rvalue::Use(operand, ..) => value(&values, operand),
                        Rvalue::Ref(_, BorrowKind::Shared, place)
                        | Rvalue::RawPtr(
                            RawPtrKind::Const | RawPtrKind::FakeForPtrMetadata,
                            place,
                        ) if matches!(&place.projection[..], [ProjectionElem::Deref])
                            && is_slice_pointer(body.local_decls[dest].ty) =>
                        {
                            values[place.local.as_usize()]
                        }
                        Rvalue::UnaryOp(UnOp::PtrMetadata, operand) => {
                            matches!(value(&values, operand), Some(Slice)).then_some(Length)
                        }
                        _ => return None,
                    };
                }
                StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                    values[local.as_usize()] = None
                }
                #[cfg(rapx_mir_storage_alloc)]
                StatementKind::StorageAlloc(_) => {}
                StatementKind::Nop => {}
                _ => return None,
            }
        }
        match &data.rapx_terminator().kind {
            TerminatorKind::Return => {
                return matches!(values[RETURN_PLACE.as_usize()], Some(Length)).then_some(callees);
            }
            TerminatorKind::Goto { target, .. } => block = *target,
            TerminatorKind::Call {
                func,
                args,
                destination,
                target: Some(next),
                unwind,
                ..
            } if !matches!(unwind, rustc_middle::mir::UnwindAction::Cleanup(_)) => {
                let [arg] = &args[..] else { return None };
                let Some(dest) = destination.as_local() else {
                    return None;
                };
                if !matches!(value(&values, &arg.node), Some(Slice)) {
                    return None;
                }
                callees.push(resolve(tcx, env, func)?);
                values[dest.as_usize()] = Some(Length);
                block = *next;
            }
            _ => return None,
        }
    }
    None
}
