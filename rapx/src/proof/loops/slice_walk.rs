//! Induction for element borrows through a stable slice base. The loop
//! can observe private scalars and fresh callback results, never element
//! contents. Its only mutations of elements are through typed references.
//! These conditions are useful only together with a proof of every raw
//! borrow and offset at an arbitrary iteration.

use super::induction::scalar::{private_operand, scalar_storage_is_private};
use super::slice_origins::{SliceOrigins, is_mut_slice};
use super::{
    LoopAnnotationKind, LoopAnnotations, LoopContractStep, LoopPlan, LoopProofStatuses,
    LoopProofTarget, LoopRegion, LoopStepEffect, PathGraph, binding_is_live, numeric_fact,
    scalar_value, slice_bounds, supported_facts,
};
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::compat::{FxHashMap, FxHashSet, MirTerminatorExt as _};
use crate::def_ids::{diagnostic_api, lang_api, other_api};
use rustc_middle::mir::{AggregateKind, CastKind};
use rustc_middle::{
    mir::{BasicBlock, ProjectionElem, Rvalue, StatementKind, TerminatorKind},
    ty::{Mutability, TyKind},
};

pub(crate) fn prove_accesses<'tcx>(
    graph: &PathGraph<'tcx>,
    annotations: &LoopAnnotations<'tcx>,
    header: BasicBlock,
    mut offsets: FxHashSet<BasicBlock>,
    mut borrows: FxHashSet<(BasicBlock, usize)>,
) -> Option<()> {
    let body = graph.cfg.body();
    let tcx = graph.tcx();
    let region = LoopRegion::new(graph, header)?;
    let clauses = annotations.get(&header)?;
    if !clauses.iter().all(|c| {
        c.site.name == LoopAnnotationKind::Invariant
            && c.properties.iter().all(|p| numeric_fact(graph, p))
    }) {
        return None;
    }
    // The plan keeps every exit and continuation. Only checkpoints in
    // this single-entry SCC are eligible, so no loop result slot is needed.
    let origins = SliceOrigins::collect(graph)?;
    if !scalar_storage_is_private(body) {
        return None;
    }
    // Check non-scalar inputs against actual FnMut receiver types once
    // all blocks have been visited, independently of MIR block order.
    let mut callback_inputs: FxHashSet<_> = body
        .args_iter()
        .filter(|&arg| {
            !((is_mut_slice(body, arg) && binding_is_live(body, arg))
                || scalar_value(body.local_decls[arg].ty))
        })
        .collect();
    let mut callbacks = FxHashSet::default();
    if offsets
        .iter()
        .chain(borrows.iter().map(|(block, _)| block))
        .any(|block| *block == header || !region.blocks.contains(&block.as_usize()))
    {
        return None;
    }
    if offsets.is_empty() || borrows.is_empty() {
        return None;
    }
    let mut bases = FxHashSet::default();
    let mut inputs = FxHashSet::default();
    let mut temporary = FxHashSet::default();
    let mut written = FxHashSet::default();
    let mut sources = FxHashMap::default();
    let mut raw = FxHashSet::default();
    for (block, data) in body.basic_blocks.iter_enumerated() {
        let inside = region.blocks.contains(&block.as_usize());
        for (index, stmt) in data.statements.iter().enumerate() {
            let assign = match &stmt.kind {
                StatementKind::StorageLive(local) => {
                    if inside {
                        temporary.insert(*local);
                    }
                    continue;
                }
                StatementKind::StorageDead(_) | StatementKind::Nop => continue,
                StatementKind::Assign(assign) => assign,
                _ => return None,
            };
            let dest = assign.0.as_local()?;
            if inside && !scalar_value(body.local_decls[dest].ty) {
                written.insert(dest);
            }
            match &assign.1 {
                Rvalue::Ref(_, _, place) if place.as_local().is_some() => {
                    if !body.args_iter().any(|arg| arg == place.local) {
                        return None;
                    }
                    callback_inputs.insert(place.local);
                }
                Rvalue::Ref(_, _, place)
                    if matches!(&place.projection[..], [ProjectionElem::Deref]) =>
                {
                    if body.local_decls[place.local].ty.is_raw_ptr() {
                        if !borrows.remove(&(block, index)) {
                            return None;
                        }
                        raw.insert(place.local);
                    } else if !body.local_decls[place.local].ty.is_ref() {
                        return None;
                    }
                }
                Rvalue::Use(op, ..) if op.place().is_none_or(|p| p.as_local().is_some()) => {
                    if body.local_decls[dest].ty.is_raw_ptr() {
                        if !inside {
                            return None;
                        }
                        let source = op.place()?.as_local()?;
                        if sources.insert(dest, source).is_some() {
                            return None;
                        }
                    }
                }
                Rvalue::BinaryOp(_, pair)
                    if private_operand(body, &pair.0) && private_operand(body, &pair.1) => {}
                Rvalue::Aggregate(kind, args)
                    if matches!(&**kind, AggregateKind::Tuple)
                        && args.iter().all(|op| {
                            op.place().is_some_and(|p| {
                                p.as_local().is_some() && body.local_decls[p.local].ty.is_ref()
                            })
                        }) => {}
                Rvalue::Cast(CastKind::PointerCoercion(..), op, ty)
                    if !inside
                        && ty.is_ref()
                        && op
                            .place()?
                            .as_local()
                            .is_some_and(|l| body.local_decls[l].ty.is_ref()) => {}
                _ => return None,
            }
        }
        match &data.rapx_terminator().kind {
            TerminatorKind::Call {
                func,
                args,
                destination,
                ..
            } => {
                let dest = destination.as_local()?;
                let id = func.const_fn_def()?.0;
                if !args
                    .iter()
                    .all(|a| a.node.place().is_none_or(|p| p.as_local().is_some()))
                {
                    return None;
                }
                if !inside {
                    if other_api::is_slice_as_mut_ptr(tcx, id) {
                        let receiver = args.first()?.node.place()?.as_local()?;
                        let input = origins.direct_input(body, receiver)?;
                        if !inputs.insert(input)
                            || !bases.insert(dest)
                            || !body.basic_blocks.dominators().dominates(block, header)
                        {
                            return None;
                        }
                    } else if !other_api::is_slice_len(tcx, id)
                        && !other_api::is_slice_split_at_mut(tcx, id)
                    {
                        return None;
                    }
                } else if other_api::raw_pointer_method(tcx, id)
                    == Some(other_api::RawPointerMethod::Add)
                {
                    if !offsets.remove(&block) {
                        return None;
                    }
                    let source = args.first()?.node.place()?.as_local()?;
                    if sources.insert(dest, source).is_some() {
                        return None;
                    }
                    raw.insert(source);
                    written.insert(dest);
                } else if lang_api::is_call_mut(tcx, id) {
                    let [callback, arguments] = &args[..] else {
                        return None;
                    };
                    let callback_ty = body.local_decls[callback.node.place()?.as_local()?].ty;
                    let TyKind::Ref(_, inner, Mutability::Mut) = callback_ty.kind_ref() else {
                        return None;
                    };
                    if !body.local_decls[dest].ty.is_bool() {
                        return None;
                    }
                    callbacks.insert(*inner);
                    for &field in origins.tuple(arguments.node.place()?.as_local()?)? {
                        raw.insert(origins.borrowed_pointer(body, field)?);
                    }
                } else if diagnostic_api::is_mem_swap(tcx, id) && args.len() == 2 {
                    for arg in args {
                        raw.insert(origins.borrowed_pointer(body, arg.node.place()?.as_local()?)?);
                    }
                } else {
                    return None;
                }
            }
            TerminatorKind::Drop { place, .. }
                if !inside && callback_inputs.contains(&place.as_local()?) => {}
            TerminatorKind::SwitchInt { discr, .. } if private_operand(body, discr) => {}
            TerminatorKind::Return
            | TerminatorKind::UnwindResume
            | TerminatorKind::Goto { .. }
            | TerminatorKind::Unreachable => {}
            _ => return None,
        }
    }
    // A loop-carried pointer would require pointer induction of its own.
    // Every element borrow and add must trace through fresh copies and
    // offsets to an unmodified input base on each iteration.
    if callback_inputs
        .iter()
        .any(|&arg| !callbacks.contains(&body.local_decls[arg].ty))
        || bases.is_empty()
        || !written.is_disjoint(&bases)
        || !written.is_subset(&temporary)
        || !offsets.is_empty()
        || !borrows.is_empty()
    {
        return None;
    }
    for mut pointer in raw {
        let mut seen = FxHashSet::default();
        while !bases.contains(&pointer) {
            if !seen.insert(pointer) {
                return None;
            }
            pointer = *sources.get(&pointer)?;
        }
    }
    Some(())
}

impl<'tcx> LoopPlan<'tcx> {
    /// Replay entry, then one arbitrary iteration. Only remove edges back
    /// to the header. Keep the loop guard, all normal exits, cleanup paths,
    /// and continuations used by the alias checker.
    pub(crate) fn slice_iteration(
        graph: &PathGraph<'tcx>,
        annotations: &LoopAnnotations<'tcx>,
        proofs: &LoopProofStatuses,
    ) -> Option<(PathGraph<'tcx>, Self)> {
        let (&header, status) = proofs.iter().find(|(_, s)| s.slice_walk)?;
        if !status.invariant || status.refuted {
            return None;
        }
        let region = LoopRegion::new(graph, header)?;
        let step = LoopContractStep {
            target: LoopProofTarget {
                def_id: graph.def_id(),
                header,
            },
            frame_entry: 0,
            kind: LoopAnnotationKind::Invariant,
            proved: true,
            effect: LoopStepEffect::Facts {
                havoc: slice_bounds::loop_scalar_writes(graph, &region)?,
                buffers: Vec::new(),
                facts: supported_facts(graph, annotations.get(&header)?)?,
                range_start: None,
                valued_exits: Vec::new(),
            },
        };
        let mut cfg = graph.clone();
        for &block in &region.blocks {
            cfg.cfg_block_mut(block).next.remove(&region.header);
        }
        cfg.refresh_scc();
        Some((
            cfg,
            Self {
                entry: Some(step),
                preserve_entry: true,
                ..Self::default()
            },
        ))
    }
}
