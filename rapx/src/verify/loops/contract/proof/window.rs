//! Induct on a mutable interval measured in elements relative to a cursor.
//! Each segment between proved loop heads may exchange disjoint subranges.
//! Its outgoing interval must be contained in its incoming interval. The
//! transitive closure therefore preserves initialization in the entry slice.
use super::super::LoopPlan;
use super::*;
use crate::analysis::dataflow::mir_effects::scalar_call_uses_only_local_storage;
use crate::vm::LoopRangeExchange;
use rustc_middle::mir::{BinOp, START_BLOCK};
use z3::ast::Int;

#[derive(Clone, Copy)]
struct Window {
    cursor: Local,
    before: Local,
    after: Local,
}

impl<'tcx> LoopPlan<'tcx> {
    pub(in crate::verify) fn window_exits(
        graph: &PathGraph<'tcx>,
        annotations: &LoopAnnotations<'tcx>,
        proofs: &LoopProofStatuses,
        incoming: &[VmExecutor<'tcx>],
        limit: usize,
        budget: TargetTimeBudget,
    ) -> Option<(PathGraph<'tcx>, Self)> {
        let body = graph.cfg.body();
        if !body.return_ty().is_unit()
            || !annotations
                .keys()
                .all(|h| proofs.get(h).is_some_and(|s| s.invariant && !s.refuted))
        {
            return None;
        }
        let mut pointers = body.args_iter().filter(|&l| {
            matches!(
                body.local_decls[l].ty.kind(),
                TyKind::RawPtr(_, Mutability::Mut)
            )
        });
        let cursor = pointers.next()?;
        if pointers.next().is_some() {
            return None;
        }
        let counts: Vec<_> = body
            .args_iter()
            .filter(|&l| body.local_decls[l].ty.is_usize())
            .collect();
        let [a, b] = counts[..] else { return None };
        // The actual argument values must still be available at the outer head.
        let mut header = START_BLOCK;
        let mut prefix = FxHashSet::default();
        while !annotations.contains_key(&header) {
            let data = &body.basic_blocks[header];
            if !data
                .statements
                .iter()
                .all(|s| matches!(s.kind, StatementKind::StorageLive(_) | StatementKind::Nop))
            {
                return None;
            }
            let TerminatorKind::Goto { target, .. } = data.rapx_terminator().kind else {
                return None;
            };
            if !prefix.insert(header) {
                return None;
            }
            header = target;
        }
        let region = LoopRegion::new(graph, header)?;
        if !annotations
            .keys()
            .all(|h| region.blocks.contains(&h.as_usize()))
        {
            return None;
        }
        // Don't export stale temporaries to any continuation.
        let mut outside = UsedLocals::default();
        for (block, data) in body.basic_blocks.iter_enumerated() {
            if !region.blocks.contains(&block.as_usize()) {
                outside.visit_basic_block_data(block, data);
            }
        }
        let mut exits = FxHashSet::default();
        for &i in &region.blocks {
            let data = &body.basic_blocks[BasicBlock::from(i)];
            for next in data.rapx_terminator().successors() {
                if !region.blocks.contains(&next.as_usize()) {
                    exits.insert(next.as_usize());
                }
            }
        }
        if exits.is_empty() {
            return None;
        }
        for (before, after) in [(a, b), (b, a)] {
            let win = Window {
                cursor,
                before,
                after,
            };
            let exchange = LoopRangeExchange::ShrinkingWindow {
                cursor,
                before,
                after,
            };
            if win
                .prove(
                    graph,
                    annotations,
                    &region,
                    &outside,
                    incoming.first()?,
                    limit,
                    budget,
                )
                .is_none()
                || !incoming
                    .iter()
                    .all(|vm| vm.clone().apply_range_exchange(&exchange).is_ok())
            {
                continue;
            }
            if let Some((cfg, starts)) = exit_guards(graph, &region, &exits) {
                return Some(Self::permutation_exits(&cfg, header, starts, exchange));
            }
            return Some(Self::permutation_exits(graph, header, exits, exchange));
        }
        None
    }

    pub(super) fn permutation_exits(
        graph: &PathGraph<'tcx>,
        header: BasicBlock,
        exits: FxHashSet<usize>,
        exchange: LoopRangeExchange,
    ) -> (PathGraph<'tcx>, Self) {
        let mut cfg = graph.clone();
        cfg.cfg_block_mut(header.as_usize()).next = exits.clone();
        cfg.refresh_scc();
        let mut plan = Self::default();
        let step = LoopContractStep {
            target: LoopProofTarget {
                def_id: graph.def_id(),
                header,
            },
            frame_entry: 0,
            kind: LoopAnnotationKind::Exit,
            proved: true,
            havoc: Vec::new(),
            buffers: Vec::new(),
            facts: Vec::new(),
            initialized_array: None,
            range_start: None,
            exchange: Some(exchange),
            valued_exits: Vec::new(),
        };
        for exit in exits {
            plan.exits.insert((header.as_usize(), exit), step.clone());
        }
        (cfg, plan)
    }
}

/// Keep the scalar suffix after the last exchange or cursor update.
/// Its branches can impose additional requirements on a continuation
/// (for example a buffer capacity). Backedges into the summarized part
/// correspond to earlier iterations and are already covered by induction.
fn exit_guards<'tcx>(
    graph: &PathGraph<'tcx>,
    region: &LoopRegion,
    exits: &FxHashSet<usize>,
) -> Option<(PathGraph<'tcx>, FxHashSet<usize>)> {
    let body = graph.cfg.body();
    let preds = body.basic_blocks.predecessors();
    let mut suffix = FxHashSet::default();
    let mut pending: Vec<_> = exits.iter().copied().collect();
    while let Some(next) = pending.pop() {
        for &block in &preds[BasicBlock::from(next)] {
            let i = block.as_usize();
            if i == region.header || !region.blocks.contains(&i) || suffix.contains(&i) {
                continue;
            }
            let data = &body.basic_blocks[block];
            let private =
                |l: Local| l.as_usize() > body.arg_count && scalar_value(body.local_decls[l].ty);
            if data
                .statements
                .iter()
                .any(|s| matches!(&s.kind,StatementKind::Assign(a) if !private(a.0.local)))
                || matches!(&data.rapx_terminator().kind,TerminatorKind::Call{destination,args,..} if !private(destination.local) || args.iter().any(|a|!scalar::private_operand(body,&a.node)))
            {
                continue;
            }
            suffix.insert(i);
            pending.push(i);
        }
    }
    if suffix.is_empty() {
        return None;
    }
    let mut retained = UsedLocals::default();
    let mut skipped = UsedLocals::default();
    let mut starts = FxHashSet::default();
    let mut cfg = graph.clone();
    for &i in &region.blocks {
        let block = BasicBlock::from(i);
        let data = &body.basic_blocks[block];
        let keep = |j: &usize| suffix.contains(j) || exits.contains(j);
        if suffix.contains(&i) {
            retained.visit_basic_block_data(block, data);
            cfg.cfg_block_mut(i).next.retain(keep);
        } else {
            skipped.visit_basic_block_data(block, data);
            starts.extend(
                data.rapx_terminator()
                    .successors()
                    .map(|b| b.as_usize())
                    .filter(keep),
            );
        }
    }
    if starts.is_empty()
        || retained
            .0
            .intersection(&skipped.0)
            .any(|l| l.as_usize() > body.arg_count && !body.local_decls[*l].ty.is_unit())
    {
        return None;
    }
    Some((cfg, starts))
}

#[derive(Default)]
struct UsedLocals(FxHashSet<Local>);
impl<'tcx> Visitor<'tcx> for UsedLocals {
    fn visit_local(&mut self, local: Local, context: PlaceContext, _: Location) {
        if matches!(context, PlaceContext::NonUse(_)) {
            return;
        }
        self.0.insert(local);
    }
}

impl Window {
    fn prove<'tcx>(
        self,
        graph: &PathGraph<'tcx>,
        annotations: &LoopAnnotations<'tcx>,
        region: &LoopRegion,
        outside: &UsedLocals,
        vm: &VmExecutor<'tcx>,
        limit: usize,
        budget: TargetTimeBudget,
    ) -> Option<()> {
        let body = graph.cfg.body();
        let mut swapped = false;
        let mut visits = 0;
        for (&head, clauses) in annotations {
            // No path constraints from a concrete iteration enter this solver.
            let mut state = vm.clone();
            let solver = z3::Solver::new();
            let mut values = FxHashMap::default();
            for l in [self.before, self.after] {
                state.havoc_loop_value(l, &[], body.local_decls[l].ty);
                let term = state.local_value(l)?.z3_term.clone();
                solver.assert(term.ge(0));
                values.insert(l, term);
            }
            for fact in clauses.iter().flat_map(|c| &c.properties) {
                let [PropertyArg::Predicates(preds)] = fact.args() else {
                    return None;
                };
                for pred in preds {
                    for expr in [&pred.lhs, &pred.rhs] {
                        match expr {
                            ContractExpr::Const(_) => (),
                            ContractExpr::Place(p)
                                if p.projections.is_empty()
                                    && [self.before, self.after]
                                        .contains(&Local::from_usize(p.local_base()?)) =>
                            {
                                ()
                            }
                            _ => return None,
                        }
                    }
                }
                solver.assert(state.loop_numeric_condition(fact)?);
            }
            let mut segment = Segment {
                lo: -values[&self.before].clone(),
                hi: values[&self.after].clone(),
                obligations: Vec::new(),
                swapped: false,
            };
            values.insert(self.cursor, Int::from_i64(0));
            let mut pending = vec![(head, values, Vec::new())];

            while let Some((block, mut vars, mut path)) = pending.pop() {
                visits += 1;
                if visits > limit
                    || budget.expired()
                    || path.contains(&block)
                    || path.len() >= WHOLE_CFG_PATH_DEPTH_LIMIT
                {
                    return None;
                }
                path.push(block);
                let data = &body.basic_blocks[block];
                segment.visit(graph, block, self, outside, &mut vars)?;
                for next in data.rapx_terminator().successors() {
                    if annotations.contains_key(&next) || !region.blocks.contains(&next.as_usize())
                    {
                        let pos = vars.get(&self.cursor)?;
                        segment.obligations.extend([
                            (pos - vars.get(&self.before)?).ge(&segment.lo),
                            (pos + vars.get(&self.after)?).le(&segment.hi),
                        ]);
                    } else {
                        pending.push((next, vars.clone(), path.clone()));
                    }
                }
            }
            swapped |= segment.swapped;
            solver.assert(Bool::and(&segment.obligations).not());
            if crate::solver::check(&solver) != z3::SatResult::Unsat {
                return None;
            }
        }
        swapped.then_some(())
    }
}

/// Variables carry mathematical counts or signed element offsets relative
/// to the current head. Unknown values are discarded and cannot be used
/// for an address, exchange length, or outgoing window. Check both arms
/// of each branch, without depending on guard simplifications.
struct Segment {
    lo: Int,
    hi: Int,
    obligations: Vec<Bool>,
    swapped: bool,
}

impl Segment {
    fn visit(
        &mut self,
        graph: &PathGraph<'_>,
        block: BasicBlock,
        window: Window,
        outside: &UsedLocals,
        vars: &mut FxHashMap<Local, Int>,
    ) -> Option<()> {
        let body = graph.cfg.body();
        let Self {
            lo,
            hi,
            obligations,
            swapped,
        } = self;
        let data = &body.basic_blocks[block];
        let allowed = |l: Local| {
            [window.before, window.after, window.cursor].contains(&l)
                || (l.as_usize() > body.arg_count
                    && !outside.0.contains(&l)
                    && (scalar_value(body.local_decls[l].ty)
                        || body.local_decls[l].ty.is_raw_ptr()))
        };
        for stmt in &data.statements {
            let assign = match &stmt.kind {
                StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => {
                    if l.as_usize() <= body.arg_count {
                        return None;
                    }
                    vars.remove(l);
                    continue;
                }
                StatementKind::Nop => continue,
                StatementKind::Assign(a) => a,
                _ => return None,
            };
            let dest = assign.0.as_local()?;
            if !allowed(dest) {
                return None;
            }
            let read = |op: &Operand<'_>| vars.get(&op.place()?.as_local()?).cloned();
            let result = match &assign.1 {
                Rvalue::Use(op, ..) if op.place().is_none_or(|p| p.as_local().is_some()) => {
                    read(op)
                }
                Rvalue::BinaryOp(op, pair)
                    if scalar::private_operand(body, &pair.0)
                        && scalar::private_operand(body, &pair.1) =>
                {
                    if *op == BinOp::Sub && body.local_decls[dest].ty.is_usize() {
                        let x = read(&pair.0)?;
                        let y = read(&pair.1)?;
                        obligations.push(x.ge(&y));
                        Some(x - y)
                    } else {
                        None
                    }
                }
                _ => return None,
            };
            if let Some(v) = result {
                vars.insert(dest, v);
            } else {
                vars.remove(&dest);
            }
        }
        match &data.rapx_terminator().kind {
            TerminatorKind::Goto { .. } => (),
            TerminatorKind::SwitchInt { discr, .. }
            | TerminatorKind::Assert {
                cond: discr,
                unwind: UnwindAction::Continue | UnwindAction::Unreachable,
                ..
            } if scalar::private_operand(body, discr) => (),
            TerminatorKind::Call {
                func,
                args,
                destination,
                target: Some(_),
                unwind: UnwindAction::Continue | UnwindAction::Unreachable,
                ..
            } => {
                let dest = destination.as_local()?;
                if !allowed(dest)
                    || args
                        .iter()
                        .any(|a| a.node.place().is_some_and(|p| p.as_local().is_none()))
                {
                    return None;
                }
                let tcx = graph.tcx();
                let id = func.const_fn_def()?.0;
                let arg = |i: usize| vars.get(&args.get(i)?.node.place()?.as_local()?).cloned();
                let result = if diagnostic_api::is_ptr_swap_nonoverlapping(tcx, id) {
                    let (x, y, n) = (arg(0)?, arg(1)?, arg(2)?);
                    obligations.extend([
                        x.ge(&*lo),
                        y.ge(&*lo),
                        (&x + &n).le(&*hi),
                        (&y + &n).le(&*hi),
                        (&x + &n).le(&y) | (&y + &n).le(&x),
                    ]);
                    *swapped = true;
                    None
                } else if let Some(method) = other_api::raw_pointer_method_name(tcx, id) {
                    let offset = match method.as_str() {
                        "add" => arg(0)? + arg(1)?,
                        "sub" => arg(0)? - arg(1)?,
                        _ => return None,
                    };
                    obligations.extend([offset.ge(&*lo), offset.le(&*hi)]);
                    Some(offset)
                } else if diagnostic_api::is_mem_size_of(tcx, id)
                    || scalar_call_uses_only_local_storage(tcx, graph.def_id(), func)
                {
                    None
                } else {
                    return None;
                };
                if let Some(v) = result {
                    vars.insert(dest, v);
                } else {
                    vars.remove(&dest);
                }
            }
            _ => return None,
        }

        Some(())
    }
}
