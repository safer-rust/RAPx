//! Write effects supported by the concrete call arguments and every surviving return path.

use std::{
    borrow::Cow,
    collections::{HashMap, HashSet},
};

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{
        BasicBlock, Body, CastKind, Local, NonDivergingIntrinsic, Operand, ProjectionElem, Rvalue,
        StatementKind, TerminatorKind,
    },
    ty::{Ty, TyCtxt, TyKind, TypingEnv},
};

use crate::{
    compat::{MirTerminatorExt as _, Spanned, typing_env_post_analysis},
    def_ids::{self, diagnostic_api::MemoryApi},
    util::mir_utils,
};

use super::{PathGraph, WriteBody, enumerate_write_paths, path_ends_in_return, pointer_copy};

/// The guaranteed byte count written from the address of each argument.
type WriteSizes = HashMap<usize, i128>;

#[derive(Clone, Copy)]
enum Value {
    Scalar(u128),
    Address(usize),
    Unknown,
}

impl Value {
    fn scalar(self) -> Option<u128> {
        match self {
            Self::Scalar(bits) => Some(bits),
            _ => None,
        }
    }
}

pub(crate) fn nonempty_call_writes<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    body: &Body<'tcx>,
    func: &Operand<'tcx>,
    args: &[Spanned<Operand<'tcx>>],
    known_count: impl Fn(&Operand<'tcx>) -> Option<u128>,
) -> WriteSizes {
    let env = typing_env_post_analysis(tcx, caller);
    let values: Vec<_> = args
        .iter()
        .enumerate()
        .map(|(index, arg)| {
            if arg.node.ty(body, tcx).is_raw_ptr() {
                Value::Address(index)
            } else if let Some(value) = known_count(&arg.node) {
                Value::Scalar(value)
            } else {
                operand_value(tcx, env, &[], &arg.node)
            }
        })
        .collect();
    call_writes(tcx, caller, body, func, args, &values, 4)
}

fn call_writes<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    body: &Body<'tcx>,
    func: &Operand<'tcx>,
    args: &[Spanned<Operand<'tcx>>],
    values: &[Value],
    depth: usize,
) -> WriteSizes {
    let Some(callee) = mir_utils::dep_callee_def_id(func) else {
        return WriteSizes::new();
    };
    let env = typing_env_post_analysis(tcx, caller);
    let count = values.get(2).and_then(|value| value.scalar());
    let result = if let Some(flow) = pointer_copy::direct_copy_flow(tcx, callee) {
        count.map(|count| (flow.destination_arg, count))
    } else if let Some(write) = def_ids::ptr_write(tcx, callee) {
        if write == MemoryApi::WriteBytes {
            count.map(|count| (0, count))
        } else {
            Some((0, 1))
        }
    } else {
        if depth == 0
            || !values
                .iter()
                .any(|value| matches!(value, Value::Address(_)))
        {
            return WriteSizes::new();
        }
        let Some(callee) = WriteBody::resolve(tcx, caller, func, false) else {
            return WriteSizes::new();
        };
        let body = match callee.mir(tcx) {
            Some(Cow::Borrowed(body)) => body,
            Some(Cow::Owned(body)) => tcx.arena.alloc(body),
            None => return WriteSizes::new(),
        };
        return body_writes(tcx, callee.def_id(), body, values, depth - 1);
    };

    let Some((index, count)) = result else {
        return WriteSizes::new();
    };
    let TyKind::RawPtr(element, _) = args[index].node.ty(body, tcx).kind_ref() else {
        return WriteSizes::new();
    };
    let mut writes = WriteSizes::new();
    record_write(tcx, env, *element, count, values[index], &mut writes);
    writes
}

fn record_write<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    ty: Ty<'tcx>,
    count: u128,
    address: Value,
    writes: &mut WriteSizes,
) {
    if let Value::Address(index) = address
        && let Ok(layout) = tcx.layout_of(env.as_query_input(ty))
        && let Ok(count) = i128::try_from(count)
        && let Some(size) = i128::from(layout.size.bytes()).checked_mul(count)
        && size > 0
    {
        record_size(writes, index, size);
    }
}

fn record_size(writes: &mut WriteSizes, index: usize, size: i128) {
    writes
        .entry(index)
        .and_modify(|old| *old = (*old).max(size))
        .or_insert(size);
}

fn body_writes<'tcx>(
    tcx: TyCtxt<'tcx>,
    callee: DefId,
    body: &'tcx Body<'tcx>,
    args: &[Value],
    depth: usize,
) -> WriteSizes {
    let Some(paths) = enumerate_write_paths(PathGraph::new_with_body(tcx, callee, body)) else {
        return WriteSizes::new();
    };
    if paths.is_loop_bounded() {
        return WriteSizes::new();
    }

    let mut writes = None::<WriteSizes>;
    for path in paths.iter().filter(|path| path_ends_in_return(body, path)) {
        let Some(path_writes) = path_writes(tcx, callee, body, &path, args, depth) else {
            continue;
        };
        if let Some(writes) = &mut writes {
            writes.retain(|arg, size| {
                let Some(other) = path_writes.get(arg) else {
                    return false;
                };
                *size = (*size).min(*other);
                true
            });
        } else {
            writes = Some(path_writes);
        }
        if writes.as_ref().is_some_and(HashMap::is_empty) {
            break;
        }
    }
    writes.unwrap_or_default()
}

fn path_writes<'tcx>(
    tcx: TyCtxt<'tcx>,
    callee: DefId,
    body: &Body<'tcx>,
    path: &[usize],
    args: &[Value],
    depth: usize,
) -> Option<WriteSizes> {
    let env = typing_env_post_analysis(tcx, callee);
    let mut locals = vec![Value::Unknown; body.local_decls.len()];
    for (local, value) in body.args_iter().zip(args) {
        locals[local.as_usize()] = *value;
    }
    // A slot whose address has been passed out may change without an MIR assignment.
    let mut exposed = HashSet::new();
    let mut writes = WriteSizes::new();
    for (index, &block) in path.iter().enumerate() {
        let data = &body.basic_blocks[BasicBlock::from_usize(block)];
        for stmt in &data.statements {
            match &stmt.kind {
                StatementKind::Assign(assign) => {
                    let (dest, value) = &**assign;
                    let slot = dest.local.as_usize();
                    if dest.projection.first() == Some(&ProjectionElem::Deref) {
                        if dest.projection.len() == 1 {
                            record_write(
                                tcx,
                                env,
                                dest.ty(body, tcx).ty,
                                1,
                                locals[slot],
                                &mut writes,
                            );
                        }
                    } else if dest.projection.is_empty() && !exposed.contains(&dest.local) {
                        locals[slot] = match value {
                            Rvalue::Use(operand, ..)
                            | Rvalue::Cast(CastKind::PtrToPtr, operand, _) => {
                                operand_value(tcx, env, &locals, operand)
                            }
                            Rvalue::RawPtr(_, place) | Rvalue::Ref(_, _, place)
                                if matches!(&place.projection[..], [ProjectionElem::Deref]) =>
                            {
                                locals[place.local.as_usize()]
                            }
                            _ => Value::Unknown,
                        };
                    } else {
                        locals[slot] = Value::Unknown;
                    }
                    if let Rvalue::RawPtr(_, place) | Rvalue::Ref(_, _, place) = value
                        && place.projection.first() != Some(&ProjectionElem::Deref)
                    {
                        exposed.insert(place.local);
                        locals[place.local.as_usize()] = Value::Unknown;
                    }
                }
                StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                    locals[local.as_usize()] = Value::Unknown;
                }
                StatementKind::Intrinsic(intrinsic) => {
                    if let NonDivergingIntrinsic::CopyNonOverlapping(copy) = &**intrinsic
                        && let Some(count) = operand_value(tcx, env, &locals, &copy.count).scalar()
                        && let TyKind::RawPtr(element, _) = copy.dst.ty(body, tcx).kind_ref()
                    {
                        record_write(
                            tcx,
                            env,
                            *element,
                            count,
                            operand_value(tcx, env, &locals, &copy.dst),
                            &mut writes,
                        );
                    }
                }
                _ => {}
            }
        }
        let (func, args, destination) = match &data.rapx_terminator().kind {
            TerminatorKind::SwitchInt { discr, targets } => {
                if let Some(bits) = operand_value(tcx, env, &locals, discr).scalar()
                    && path.get(index + 1).copied()
                        != Some(targets.target_for_value(bits).as_usize())
                {
                    return None;
                }
                continue;
            }
            TerminatorKind::Assert {
                cond,
                expected,
                target,
                ..
            } => {
                if let Some(bits) = operand_value(tcx, env, &locals, cond).scalar()
                    && (bits == u128::from(*expected))
                        != (path.get(index + 1).copied() == Some(target.as_usize()))
                {
                    return None;
                }
                continue;
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                target,
                ..
            } if target
                .is_some_and(|target| path.get(index + 1).copied() == Some(target.as_usize())) =>
            {
                (func, args, Some(destination.local))
            }
            TerminatorKind::TailCall { func, args, .. } => (func, args, None),
            TerminatorKind::InlineAsm { .. } => {
                locals.fill(Value::Unknown);
                continue;
            }
            _ => continue,
        };
        let values: Vec<_> = args
            .iter()
            .map(|arg| operand_value(tcx, env, &locals, &arg.node))
            .collect();
        for (argument, size) in call_writes(tcx, callee, body, func, args, &values, depth) {
            record_size(&mut writes, argument, size);
        }
        if let Some(dest) = destination {
            locals[dest.as_usize()] = Value::Unknown;
        }
    }
    Some(writes)
}

fn operand_value<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    locals: &[Value],
    operand: &Operand<'tcx>,
) -> Value {
    let bits = match operand {
        Operand::Constant(value) if value.const_.ty().is_bool() => {
            value.const_.try_eval_bool(tcx, env).map(u128::from)
        }
        Operand::Constant(value) if value.const_.ty().is_integral() => {
            value.const_.try_eval_bits(tcx, env)
        }
        Operand::RuntimeChecks(check) => Some(u128::from(check.value(tcx.sess))),
        _ => {
            return operand
                .place()
                .and_then(|place| place.as_local())
                .and_then(|local: Local| locals.get(local.as_usize()))
                .copied()
                .unwrap_or(Value::Unknown);
        }
    };
    bits.map_or(Value::Unknown, Value::Scalar)
}
