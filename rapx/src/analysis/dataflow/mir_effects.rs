//! Conservative effect inspection over concrete MIR and compiler primitives.

use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{
        BasicBlock, Body, BorrowKind, CastKind, ConstOperand, Location, NonDivergingIntrinsic,
        Operand, ProjectionElem, RETURN_PLACE, RawPtrKind, Rvalue, START_BLOCK, StatementKind,
        TerminatorKind, UnOp, UnwindAction, visit::Visitor,
    },
    ty::{EarlyBinder, Instance, InstanceKind, ShimKind, Ty, TyCtxt, TyKind, TypingEnv},
};

use crate::{
    compat::{FxHashSet, MirTerminatorExt as _, Spanned, typing_env_post_analysis},
    def_ids::{intrinsic_api, lang_api},
};

const MAX_CALL_DEPTH: usize = 12;

fn resolve<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    func: &Operand<'tcx>,
) -> Option<Instance<'tcx>> {
    let (callee, args) = func.const_fn_def()?;
    Instance::try_resolve(tcx, env, callee, args).ok().flatten()
}

fn instantiated_body<'tcx>(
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum StoragePolicy {
    Preserve,
    Reborrow,
    Private,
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
    inspect_call(
        tcx,
        env,
        func,
        &[],
        StoragePolicy::Preserve,
        false,
        &mut FxHashSet::default(),
    ) || scalar_call_uses_only_local_storage(tcx, caller, func)
}

/// A normal-returning call may derive mutable references without writing
/// through them. This checks storage effects, not borrow validity.
pub(crate) fn call_reborrows_without_writing<'tcx>(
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
        StoragePolicy::Reborrow,
        false,
        &mut FxHashSet::default(),
    ) || scalar_call_uses_only_local_storage(tcx, caller, func)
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
            &mut [instance].into_iter().collect(),
        )
}

fn inspect_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    func: &Operand<'tcx>,
    args: &[Spanned<Operand<'tcx>>],
    policy: StoragePolicy,
    may_unwind: bool,
    stack: &mut FxHashSet<Instance<'tcx>>,
) -> bool {
    let Some((callee, _)) = func.const_fn_def() else {
        return false;
    };
    if lang_api::is_panic_family(tcx, callee)
        || lang_api::matches(tcx, callee, lang_api::LangItem::PanicImpl)
    {
        return true;
    }
    if let Some(intrinsic) = intrinsic_api::intrinsic_name(tcx, Some(callee)) {
        return match intrinsic.as_str() {
            "assume"
            | "ub_checks"
            | "ptr_metadata"
            | "abort"
            | "abort_immediate"
            | "assert_inhabited"
            | "select_unpredictable" => true,
            "caller_location" => policy != StoragePolicy::Private,
            "offset" | "arith_offset" | "unchecked_add" | "unchecked_sub" | "unchecked_mul" => {
                policy == StoragePolicy::Reborrow
            }
            // Runtime verification follows the runtime callback of the intrinsic.
            "const_eval_select" => args.get(2).is_some_and(|runtime| {
                inspect_call(tcx, env, &runtime.node, &[], policy, may_unwind, stack)
            }),
            _ => false,
        };
    }
    let Some(instance) = resolve(tcx, env, func) else {
        return false;
    };
    inspect_instance(tcx, env, instance, policy, may_unwind, stack)
}

fn inspect_instance<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    instance: Instance<'tcx>,
    policy: StoragePolicy,
    may_unwind: bool,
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
    if stack.len() == MAX_CALL_DEPTH || !stack.insert(instance) {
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
    let proved = body
        .as_ref()
        .is_some_and(|body| inspect_body(tcx, env, body, policy, may_unwind, stack));
    stack.remove(&instance);
    proved
}

fn inspect_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    policy: StoragePolicy,
    may_unwind: bool,
    stack: &mut FxHashSet<Instance<'tcx>>,
) -> bool {
    if policy == StoragePolicy::Private {
        let mut external = ExternalConstant(false);
        external.visit_body(body);
        if external.0 {
            return false;
        }
    }
    let exits = blocks_reaching_exit(body, may_unwind);
    exits.into_iter().all(|block| {
        let data = &body.basic_blocks[block];
        data.statements
            .iter()
            .all(|statement| match &statement.kind {
                StatementKind::Assign(assign) => {
                    !assign
                        .0
                        .projection
                        .iter()
                        .any(|projection| matches!(projection, ProjectionElem::Deref))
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
                                policy != StoragePolicy::Private || ty.is_integral() || ty.is_bool()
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
                    destination.as_local().is_some()
                        && inspect_call(
                            tcx,
                            env,
                            func,
                            args,
                            policy,
                            call_may_unwind(*unwind, may_unwind),
                            stack,
                        )
                }
                TerminatorKind::Drop { place, unwind, .. } => {
                    let ty = place.ty(&body.local_decls, tcx).ty;
                    if !ty.needs_drop(tcx, env) {
                        policy == StoragePolicy::Private || place.as_local().is_some()
                    } else {
                        let drop =
                            tcx.lang_items()
                                .get(lang_api::LangItem::DropGlue)
                                .and_then(|callee| {
                                    Instance::try_resolve(
                                        tcx,
                                        env,
                                        callee,
                                        tcx.mk_args(&[ty.into()]),
                                    )
                                    .ok()
                                    .flatten()
                                });
                        policy == StoragePolicy::Private
                            && drop.is_some_and(|drop| {
                                inspect_instance(
                                    tcx,
                                    env,
                                    drop,
                                    StoragePolicy::Private,
                                    call_may_unwind(*unwind, may_unwind),
                                    stack,
                                )
                            })
                    }
                }
                _ => false,
            }
    })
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
    tcx.is_mir_available(callee)
        && metadata_body(
            tcx,
            typing_env_post_analysis(tcx, callee),
            tcx.optimized_mir(callee),
            0,
        )
}

fn metadata_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    depth: usize,
) -> bool {
    use LengthValue::{Length, Slice};
    if depth == MAX_CALL_DEPTH || body.arg_count != 1 || body.return_ty() != tcx.types.usize {
        return false;
    }
    let Some(arg) = body.args_iter().next() else {
        return false;
    };
    if !is_slice_pointer(body.local_decls[arg].ty) {
        return false;
    }
    let mut values = vec![None; body.local_decls.len()];
    values[arg.as_usize()] = Some(Slice);
    let value = |values: &[Option<LengthValue>], operand: &Operand<'_>| {
        values[operand.place()?.as_local()?.as_usize()]
    };
    let mut seen = FxHashSet::<BasicBlock>::default();
    let mut block = START_BLOCK;
    while seen.insert(block) {
        let data = &body.basic_blocks[block];
        for statement in &data.statements {
            match &statement.kind {
                StatementKind::Assign(assign) => {
                    let Some(dest) = assign.0.as_local() else {
                        return false;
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
                        _ => return false,
                    };
                }
                StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                    values[local.as_usize()] = None
                }
                #[cfg(rapx_mir_storage_alloc)]
                StatementKind::StorageAlloc(_) => {}
                StatementKind::Nop => {}
                _ => return false,
            }
        }
        match &data.rapx_terminator().kind {
            TerminatorKind::Return => {
                return matches!(values[RETURN_PLACE.as_usize()], Some(Length));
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
                let [arg] = &args[..] else { return false };
                let Some(dest) = destination.as_local() else {
                    return false;
                };
                if !matches!(value(&values, &arg.node), Some(Slice))
                    || !resolve(tcx, env, func)
                        .and_then(|instance| instantiated_body(tcx, env, instance))
                        .is_some_and(|callee| metadata_body(tcx, env, &callee, depth + 1))
                {
                    return false;
                }
                values[dest.as_usize()] = Some(Length);
                block = *next;
            }
            _ => return false,
        }
    }
    false
}
