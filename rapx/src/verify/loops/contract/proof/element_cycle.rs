//! A read transfers one element to a local. Replacing another initialized
//! element transfers ownership back to a local without moving the hole.
//! Only a write to the original slot closes the cycle. No ordering or
//! element values survive this summary.
use super::super::LoopPlan;
use super::*;
use crate::vm::{LoopRangeExchange, outcome::ExecutionStatus, session::CleanupPolicy};
use rustc_middle::mir::START_BLOCK;
use z3::ast::Int;

#[derive(Clone, Default)]
struct Elements {
    offsets: FxHashMap<Local, Int>,
    removed: Option<(Int, Local)>,
}

impl Elements {
    fn carries(&self, l: Local) -> bool {
        self.removed
            .as_ref()
            .is_some_and(|(_, holder)| *holder == l)
    }

    fn statement<'tcx>(&mut self, body: &Body<'tcx>, stmt: &StatementKind<'tcx>) -> Option<()> {
        match stmt {
            StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => {
                if self.carries(*l) {
                    return None;
                }
                self.offsets.remove(l);
            }
            StatementKind::Nop => (),
            StatementKind::Assign(a) => {
                let dest = a.0.as_local()?;
                if self.carries(dest) {
                    return None;
                }
                let ty = body.local_decls[dest].ty;
                match &a.1 {
                    Rvalue::Use(op, ..) if op.place().is_none_or(|p| p.as_local().is_some()) => {
                        let source = op.place().and_then(|p| p.as_local());
                        if ty.is_raw_ptr() {
                            let offset = self.offsets.get(&source?)?.clone();
                            self.offsets.insert(dest, offset);
                        } else if source.is_some_and(|l| self.carries(l)) {
                            self.removed.as_mut()?.1 = dest;
                        } else if !scalar_value(ty) {
                            return None;
                        }
                    }
                    Rvalue::BinaryOp(_, pair)
                        if scalar_value(ty)
                            && scalar::private_operand(body, &pair.0)
                            && scalar::private_operand(body, &pair.1) =>
                    {
                        ()
                    }
                    _ => return None,
                }
            }
            _ => return None,
        }
        Some(())
    }

    fn call<'tcx>(
        &mut self,
        graph: &PathGraph<'tcx>,
        block: BasicBlock,
        vm: &VmExecutor<'tcx>,
        len: &Int,
    ) -> Option<bool> {
        let TerminatorKind::Call {
            func,
            args,
            destination,
            ..
        } = &graph.cfg.body().basic_blocks[block].rapx_terminator().kind
        else {
            return None;
        };
        let method = other_api::raw_pointer_method_name(graph.tcx(), func.const_fn_def()?.0)?;
        let dest = destination.as_local()?;
        if self.carries(dest) {
            return None;
        }
        let arg = |i: usize| args.get(i)?.node.place()?.as_local();
        let pos = self.offsets.get(&arg(0)?)?.clone();
        let inside = || pos.ge(0) & pos.lt(len);
        match method.as_str() {
            "add" | "sub" => {
                let op = &args.get(1)?.node;
                if !scalar::private_operand(graph.cfg.body(), op) {
                    return None;
                }
                let n = vm.value_of_operand(op).z3_term;
                let index = if method.as_str() == "add" {
                    &pos + n
                } else {
                    &pos - n
                };
                if !vm.path_implies(&(pos.ge(0) & pos.le(len) & index.ge(0) & index.le(len))) {
                    return None;
                }
                self.offsets.insert(dest, index);
            }
            "read" => {
                if self.removed.is_some() || !vm.path_implies(&inside()) {
                    return None;
                }
                self.removed = Some((pos, dest));
            }
            "replace" | "write" => {
                let (hole, holder) = self.removed.take()?;
                if holder != arg(1)? {
                    return None;
                }
                if method.as_str() == "replace" {
                    if !vm.path_implies(&(inside() & pos.eq(&hole).not())) {
                        return None;
                    }
                    self.removed = Some((hole, dest));
                } else if !vm.path_implies(&pos.eq(&hole)) {
                    return None;
                }
            }
            _ => return None,
        }
        Some(method.as_str() == "read")
    }

    fn restored_at(&self, entry: &Self, vm: &VmExecutor<'_>) -> Option<()> {
        let mut conditions = Vec::new();
        match (&self.removed, &entry.removed) {
            (None, None) => (),
            (Some((x, a)), Some((y, b))) if a == b => conditions.push(x.eq(y)),
            _ => return None,
        }
        for (local, offset) in &entry.offsets {
            conditions.push(self.offsets.get(local)?.eq(offset));
        }
        vm.path_implies(&Bool::and(&conditions)).then_some(())
    }
}

#[derive(Clone)]
struct Visit<'tcx> {
    vm: VmExecutor<'tcx>,
    elements: Elements,
    entries: FxHashMap<BasicBlock, Elements>,
    path: Vec<BasicBlock>,
}

/// Project private scalar updates exactly as in numeric induction. A single
/// normal successor suffices here. Reject unsupported or split executions.
fn replay<'tcx>(
    vm: VmExecutor<'tcx>,
    items: &[RelevantItem<'tcx>],
    budget: TargetTimeBudget,
) -> Option<VmExecutor<'tcx>> {
    let mut states = VmExecutor::execute_items_with_budget(
        vec![vm],
        items,
        CleanupPolicy::NormalOnly,
        Some(budget),
    )
    .into_states();
    let state = states.pop()?;
    (states.is_empty()
        && state.execution_status() == ExecutionStatus::Complete
        && !budget.expired())
    .then_some(state)
}

impl<'tcx> LoopPlan<'tcx> {
    pub(in crate::verify) fn element_cycle_exits(
        graph: &PathGraph<'tcx>,
        annotations: &LoopAnnotations<'tcx>,
        proofs: &LoopProofStatuses,
        incoming: &[VmExecutor<'tcx>],
        limit: usize,
        budget: TargetTimeBudget,
    ) -> Option<(PathGraph<'tcx>, Self)> {
        let body = graph.cfg.body();
        if incoming.is_empty()
            || !body.return_ty().is_unit()
            || !annotations
                .keys()
                .all(|h| proofs.get(h).is_some_and(|s| s.invariant && !s.refuted))
        {
            return None;
        }
        let mut pointers = body
            .args_iter()
            .filter(|&l| !scalar_value(body.local_decls[l].ty));
        let cursor = pointers.next()?;
        if pointers.next().is_some()
            || !matches!(body.local_decls[cursor].ty.kind(),TyKind::RawPtr(t,Mutability::Mut) if !t.is_raw_ptr())
        {
            return None;
        }
        let exchange = LoopRangeExchange::RestoredElements {
            cursor,
            inputs: body.args_iter().collect(),
        };
        let (steps, _) = nested::induction_steps(graph, annotations)?;
        let dom = body.basic_blocks.dominators();
        let mut returns = FxHashSet::default();
        let mut visits = 0;
        let mut read = false;
        for initial in incoming {
            let (index, len) = initial.typed_slice_cursor(cursor)?;
            initial.clone().apply_range_exchange(&exchange).ok()?;
            let mut elements = Elements::default();
            elements.offsets.insert(cursor, index);
            let start = Visit {
                vm: initial.clone(),
                elements,
                entries: FxHashMap::default(),
                path: Vec::new(),
            };
            let mut pending = vec![(START_BLOCK, start)];
            while let Some((block, mut visit)) = pending.pop() {
                visits += 1;
                if visits > limit
                    || budget.expired()
                    || visit.path.len() >= WHOLE_CFG_PATH_DEPTH_LIMIT
                {
                    return None;
                }
                if visit.path.contains(&block) {
                    if !dom.dominates(block, *visit.path.last()?) {
                        return None;
                    }
                    visit
                        .elements
                        .restored_at(visit.entries.get(&block)?, &visit.vm)?;
                    continue;
                }
                visit.path.push(block);
                if let Some(step) = steps.get(&block) {
                    visit.entries.insert(block, visit.elements.clone());
                    visit.vm = replay(
                        visit.vm,
                        &[RelevantItem::LoopContract(step.clone())],
                        budget,
                    )?;
                }
                let data = &body.basic_blocks[block];
                if data.is_cleanup {
                    return None;
                }
                for stmt in &data.statements {
                    visit.elements.statement(body, &stmt.kind)?;
                }
                let term = &data.rapx_terminator().kind;
                let next = match term {
                    TerminatorKind::Return => {
                        // Replay the original return block after the summary.
                        // It may only finish storage and produce constants.
                        if visit.elements.removed.is_some()
                            || block == START_BLOCK
                            || !data.statements.iter().all(|s| match &s.kind {
                                StatementKind::StorageLive(_)
                                | StatementKind::StorageDead(_)
                                | StatementKind::Nop => true,
                                StatementKind::Assign(a) => {
                                    matches!(a.1, Rvalue::Use(Operand::Constant(_), ..))
                                }
                                _ => false,
                            })
                        {
                            return None;
                        }
                        returns.insert(block.as_usize());
                        continue;
                    }
                    TerminatorKind::Call {
                        target: Some(t), ..
                    } => vec![*t],
                    TerminatorKind::Goto { .. } | TerminatorKind::SwitchInt { .. } => {
                        data.rapx_terminator().successors().collect()
                    }
                    _ => return None,
                };
                for succ in next {
                    let mut branch = visit.clone();
                    let items = scalar::items(graph, &[block.as_usize(), succ.as_usize()], None)?;
                    branch.vm = replay(branch.vm, &items, budget)?;
                    if matches!(term, TerminatorKind::Call { .. }) {
                        read |= branch.elements.call(graph, block, &branch.vm, &len)?;
                    }
                    pending.push((succ, branch));
                }
            }
        }
        if !read || returns.is_empty() {
            return None;
        }
        Some(Self::permutation_exits(
            graph,
            START_BLOCK,
            returns,
            exchange,
        ))
    }
}
