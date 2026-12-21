//! Write effects supported by the concrete call arguments and every surviving return path.

use std::{borrow::Cow, collections::HashSet};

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
    def_ids::diagnostic_api,
    util::mir_utils,
};

use super::{PathGraph, WriteBody, enumerate_write_paths, path_ends_in_return, pointer_copy};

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

    fn is_positive(self) -> bool {
        matches!(self, Self::Scalar(1..))
    }
}

pub(crate) fn nonempty_call_write_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    body: &Body<'tcx>,
    func: &Operand<'tcx>,
    args: &[Spanned<Operand<'tcx>>],
) -> HashSet<usize> {
    let env = typing_env_post_analysis(tcx, caller);
    let values: Vec<_> = args
        .iter()
        .enumerate()
        .map(|(index, arg)| {
            if arg.node.ty(body, tcx).is_raw_ptr() {
                Value::Address(index)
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
) -> HashSet<usize> {
    let Some(callee) = mir_utils::dep_callee_def_id(func) else {
        return HashSet::new();
    };
    let env = typing_env_post_analysis(tcx, caller);
    let positive_count = values.get(2).copied().is_some_and(Value::is_positive);
    let result = if let Some(flow) = pointer_copy::direct_copy_flow(tcx, callee) {
        positive_count.then_some(flow.destination_arg)
    } else if diagnostic_api::is_ptr_write(tcx, callee) {
        let byte_count = tcx
            .get_diagnostic_name(callee)
            .is_some_and(|name| name.as_str() == "ptr_write_bytes");
        (!byte_count || positive_count).then_some(0)
    } else {
        if depth == 0
            || !values
                .iter()
                .any(|value| matches!(value, Value::Address(_)))
        {
            return HashSet::new();
        }
        let Some(callee) = WriteBody::resolve(tcx, caller, func, false) else {
            return HashSet::new();
        };
        let body = match callee.mir(tcx) {
            Some(Cow::Borrowed(body)) => body,
            Some(Cow::Owned(body)) => tcx.arena.alloc(body),
            None => return HashSet::new(),
        };
        return body_writes(tcx, callee.def_id(), body, values, depth - 1);
    };

    let Some(index) = result else {
        return HashSet::new();
    };
    let TyKind::RawPtr(element, _) = args[index].node.ty(body, tcx).kind_ref() else {
        return HashSet::new();
    };
    let mut writes = HashSet::new();
    record_write(tcx, env, *element, values[index], &mut writes);
    writes
}

fn record_write<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    ty: Ty<'tcx>,
    address: Value,
    writes: &mut HashSet<usize>,
) {
    if let Value::Address(index) = address
        && tcx
            .layout_of(env.as_query_input(ty))
            .is_ok_and(|layout| layout.size.bytes() > 0)
    {
        writes.insert(index);
    }
}

fn body_writes<'tcx>(
    tcx: TyCtxt<'tcx>,
    callee: DefId,
    body: &'tcx Body<'tcx>,
    args: &[Value],
    depth: usize,
) -> HashSet<usize> {
    let Some(paths) = enumerate_write_paths(PathGraph::new_with_body(tcx, callee, body)) else {
        return HashSet::new();
    };
    if paths.is_loop_bounded() {
        return HashSet::new();
    }

    let mut writes = None::<HashSet<usize>>;
    for path in paths.iter().filter(|path| path_ends_in_return(body, path)) {
        let Some(path_writes) = path_writes(tcx, callee, body, &path, args, depth) else {
            continue;
        };
        if let Some(writes) = &mut writes {
            writes.retain(|arg| path_writes.contains(arg));
        } else {
            writes = Some(path_writes);
        }
        if writes.as_ref().is_some_and(HashSet::is_empty) {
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
) -> Option<HashSet<usize>> {
    let env = typing_env_post_analysis(tcx, callee);
    let mut locals = vec![Value::Unknown; body.local_decls.len()];
    for (local, value) in body.args_iter().zip(args) {
        locals[local.as_usize()] = *value;
    }
    // A slot whose address has been passed out may change without an MIR assignment.
    let mut exposed = HashSet::new();
    let mut writes = HashSet::new();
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
                        && operand_value(tcx, env, &locals, &copy.count).is_positive()
                        && let TyKind::RawPtr(element, _) = copy.dst.ty(body, tcx).kind_ref()
                    {
                        record_write(
                            tcx,
                            env,
                            *element,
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
        writes.extend(call_writes(tcx, callee, body, func, args, &values, depth));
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
