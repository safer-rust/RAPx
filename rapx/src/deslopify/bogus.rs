//! Prove MIR branches unreachable and map them back to source annotations.

use crate::analysis::path::graph::{PathEnumerator, PathGraph};
use crate::compat::MirTerminatorExt as _;
use crate::compat::{FxHashMap, FxHashSet};
use crate::limit::{
    DESLOPIFY_BOGUS_ENUMERATION_SECS, DESLOPIFY_BOGUS_PATH_LIMIT,
    DESLOPIFY_BOGUS_PREFIX_CACHE_LIMIT, DESLOPIFY_BOGUS_Z3_TIMEOUT_MS, TargetTimeBudget,
};
use crate::util::span::{relative_pos_range, span_to_filename, span_to_line_number};
use crate::vm::{
    RelevantItem, VmExecutor,
    constructor_policy::ConstructorMirMode,
    outcome::ExecutionStatus,
    session::{CleanupPolicy, ExecutionPolicy, VmSession},
};
use annotate_snippets::{Level, Renderer, Snippet};
use rustc_ast::ast::{BinOpKind, LitKind, UnOp};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_hir::intravisit::{self, Visitor};
use rustc_hir::{Expr, ExprKind};
use rustc_middle::mir::{
    BasicBlock, BinOp, Body, ConstValue, Operand, Rvalue, StatementKind, TerminatorKind,
};
use rustc_middle::ty::{TyCtxt, TyKind};
use rustc_span::{ExpnKind, MacroKind, Span, sym};
use z3::{SatResult, Solver};

fn block_items<'tcx>(
    def_id: DefId,
    body: &Body<'tcx>,
    block: usize,
    next: usize,
) -> Vec<RelevantItem<'tcx>> {
    let bb = BasicBlock::from_usize(block);
    let mut items = Vec::with_capacity(body.basic_blocks[bb].statements.len() + 1);
    for stmt_index in 0..body.basic_blocks[bb].statements.len() {
        items.push(RelevantItem::Statement {
            def_id,
            block: bb,
            global_block: None,
            stmt_index,
        });
    }
    items.push(RelevantItem::Terminator {
        def_id,
        block: bb,
        global_block: None,
        switch_succ: Some(BasicBlock::from_usize(next)),
    });
    items
}

/// Replay shared path prefixes once, stopping before the last block.
fn states_before_block<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    body: &'tcx Body<'tcx>,
    path: &[usize],
    cache: &mut FxHashMap<Vec<usize>, Vec<VmExecutor<'tcx>>>,
) -> Vec<VmExecutor<'tcx>> {
    let cached_len = (1..=path.len())
        .rev()
        .find(|&len| cache.contains_key(&path[..len]));
    let (mut states, start) = if let Some(len) = cached_len {
        (cache[&path[..len]].clone(), len - 1)
    } else {
        let vm = VmSession::new(
            tcx,
            def_id,
            None,
            ExecutionPolicy {
                constructors: ConstructorMirMode::Expand,
                memory_events: false,
                recursive_summaries: false,
            },
        )
        .initial_state(&[]);
        let initial = vec![vm];
        cache.insert(path[..1].to_vec(), initial.clone());
        (initial, 0)
    };
    for index in start..path.len() - 1 {
        let items = block_items(def_id, body, path[index], path[index + 1]);
        states =
            VmExecutor::execute_items(states, &items, CleanupPolicy::RetainSelected).into_states();
        if cache.len() >= DESLOPIFY_BOGUS_PREFIX_CACHE_LIMIT {
            cache.clear();
        }
        cache.insert(path[..=index + 1].to_vec(), states.clone());
    }
    states
}

/// Prove a CFG edge infeasible under every enumerated prefix reaching its source.
fn edge_is_unreachable<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    body: &'tcx Body<'tcx>,
    prefixes: &[Vec<usize>],
    from: usize,
    to: usize,
    cache: &mut FxHashMap<Vec<usize>, Vec<VmExecutor<'tcx>>>,
) -> bool {
    let mut examined = false;
    for path in prefixes {
        for (position, &block) in path.iter().enumerate() {
            if block != from {
                continue;
            }
            // Calls can expand into arbitrarily large VM traces; leave their edges unproved.
            if path[..=position].iter().any(|&bb| {
                matches!(
                    body.basic_blocks[BasicBlock::from_usize(bb)]
                        .rapx_terminator()
                        .kind,
                    TerminatorKind::Call { .. } | TerminatorKind::TailCall { .. }
                )
            }) {
                return false;
            }
            examined = true;
            let states = states_before_block(tcx, def_id, body, &path[..=position], cache);
            if states.is_empty() {
                return false;
            }
            let items = block_items(def_id, body, from, to);
            let outcome = VmExecutor::execute_items(states, &items, CleanupPolicy::RetainSelected);
            let states = outcome.states();
            // A macro-expanded branch may lose its value relation in the VM.
            let span = body.basic_blocks[BasicBlock::from_usize(from)]
                .rapx_terminator()
                .source_info
                .span;
            if states.is_empty() && span.from_expansion() {
                return false;
            }
            for state in states {
                let diagnostics = state.diagnostics();
                if state.execution_status() != ExecutionStatus::Complete
                    || !diagnostics.unsupported_effects().is_empty()
                    || !diagnostics.missing_mir().is_empty()
                {
                    return false;
                }
                let solver = Solver::new();
                state.assert_path_constraints(&solver);
                if crate::solver::check(&solver) != SatResult::Unsat {
                    return false;
                }
            }
        }
    }
    examined
}

#[derive(Clone, Copy)]
enum Definition<'a, 'tcx> {
    Missing,
    Unique(&'a Rvalue<'tcx>),
    Invalid,
}

/// Index unique MIR assignments and reject locals whose address escapes or whose value changes.
fn constant_definitions<'a, 'tcx>(body: &'a Body<'tcx>) -> Option<Vec<Definition<'a, 'tcx>>> {
    let mut definitions = vec![Definition::Missing; body.local_decls.len()];
    for data in body.basic_blocks.iter() {
        for stmt in &data.statements {
            if let StatementKind::Assign(assign) = &stmt.kind {
                let (target, value) = &**assign;
                if let Rvalue::Ref(_, _, source) | Rvalue::RawPtr(_, source) = value {
                    definitions[source.local.as_usize()] = Definition::Invalid;
                }
                let slot = &mut definitions[target.local.as_usize()];
                let previous = std::mem::replace(slot, Definition::Invalid);
                if target.projection.is_empty() && matches!(previous, Definition::Missing) {
                    *slot = Definition::Unique(value);
                }
            }
        }
        match &data.rapx_terminator().kind {
            TerminatorKind::Call { destination, .. } => {
                definitions[destination.local.as_usize()] = Definition::Invalid
            }
            TerminatorKind::InlineAsm { .. } => return None,
            _ => {}
        }
    }
    Some(definitions)
}

/// Evaluate only MIR values whose unique, pure definition holds on every loop iteration.
fn constant_operand<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    body: &Body<'tcx>,
    definitions: &[Definition<'_, 'tcx>],
    operand: &Operand<'tcx>,
    seen: &mut FxHashSet<usize>,
) -> Option<u128> {
    match operand {
        Operand::Constant(c) => {
            let env = crate::compat::typing_env_post_analysis(tcx, def_id);
            match c.const_.ty().kind() {
                TyKind::Bool => c.const_.try_eval_bool(tcx, env).map(u128::from),
                TyKind::Int(_) | TyKind::Uint(_) | TyKind::Char => c.const_.try_eval_bits(tcx, env),
                _ => None,
            }
        }
        Operand::Copy(place) | Operand::Move(place) if place.projection.is_empty() => {
            let local = place.local;
            if !matches!(
                body.local_decls[local].ty.kind(),
                TyKind::Bool | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Char
            ) {
                return None;
            }
            if !seen.insert(local.as_usize()) {
                return None;
            }
            let Definition::Unique(value) = definitions.get(local.as_usize())? else {
                return None;
            };
            let result = match value {
                Rvalue::Use(source, ..) => {
                    constant_operand(tcx, def_id, body, definitions, source, seen)
                }
                Rvalue::BinaryOp(op, operands) if matches!(op, BinOp::Eq | BinOp::Ne) => {
                    let lhs = constant_operand(tcx, def_id, body, definitions, &operands.0, seen)?;
                    let rhs = constant_operand(tcx, def_id, body, definitions, &operands.1, seen)?;
                    Some(u128::from(if *op == BinOp::Eq {
                        lhs == rhs
                    } else {
                        lhs != rhs
                    }))
                }
                _ => None,
            };
            seen.remove(&local.as_usize());
            result
        }
        _ => None,
    }
}

fn constant_switch_target<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    body: &Body<'tcx>,
    definitions: &[Definition<'_, 'tcx>],
    from: usize,
) -> Option<usize> {
    let TerminatorKind::SwitchInt { discr, targets } = &body.basic_blocks
        [BasicBlock::from_usize(from)]
    .rapx_terminator()
    .kind
    else {
        return None;
    };
    let value = constant_operand(
        tcx,
        def_id,
        body,
        definitions,
        discr,
        &mut FxHashSet::default(),
    )?;
    let target = targets
        .iter()
        .find_map(|(case, target)| (case == value).then_some(target))
        .unwrap_or_else(|| targets.otherwise());
    Some(target.as_usize())
}

fn cfg_bool(expr: &Expr<'_>) -> Option<bool> {
    match expr.kind {
        ExprKind::Lit(lit) => match lit.node {
            LitKind::Bool(value)
                if expr.span.macro_backtrace().any(|expansion| {
                    matches!(expansion.kind, ExpnKind::Macro(MacroKind::Bang, sym::cfg))
                }) =>
            {
                Some(value)
            }
            _ => None,
        },
        ExprKind::Unary(UnOp::Not, inner) => cfg_bool(inner).map(|value| !value),
        ExprKind::Binary(op, left, right) => {
            let lhs = cfg_bool(left);
            let rhs = cfg_bool(right);
            match op.node {
                BinOpKind::And if lhs == Some(false) || rhs == Some(false) => Some(false),
                BinOpKind::And if lhs == Some(true) && rhs == Some(true) => Some(true),
                BinOpKind::Or if lhs == Some(true) || rhs == Some(true) => Some(true),
                BinOpKind::Or if lhs == Some(false) && rhs == Some(false) => Some(false),
                _ => None,
            }
        }
        ExprKind::DropTemps(inner) => cfg_bool(inner),
        _ => None,
    }
}

#[derive(Default)]
struct InactiveCfgArms(Vec<Span>);

impl<'tcx> Visitor<'tcx> for InactiveCfgArms {
    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        if let ExprKind::Binary(op, left, right) = expr.kind
            && matches!(
                (op.node, cfg_bool(left)),
                (BinOpKind::And, Some(false)) | (BinOpKind::Or, Some(true))
            )
        {
            self.0.push(right.span);
        }
        if let ExprKind::If(condition, then, otherwise) = expr.kind
            && let Some(value) = cfg_bool(condition)
        {
            if value {
                if let Some(otherwise) = otherwise {
                    self.0.push(otherwise.span);
                }
            } else {
                self.0.push(then.span);
            }
        }
        if let ExprKind::Match(_, arms, _) = expr.kind {
            for arm in arms {
                if arm
                    .guard
                    .is_some_and(|guard| cfg_bool(guard) == Some(false))
                {
                    self.0.push(arm.body.span);
                }
            }
        }
        intravisit::walk_expr(self, expr);
    }
}

fn inactive_cfg_arms(tcx: TyCtxt<'_>, def_id: DefId) -> Vec<Span> {
    let body = tcx.hir_body_owned_by(def_id.expect_local());
    let mut visitor = InactiveCfgArms::default();
    visitor.visit_body(body);
    visitor.0
}

pub(super) fn report(tcx: TyCtxt<'_>, def_id: DefId) -> usize {
    // Generic type-dependent values stay symbolic, so only universally impossible edges are reported.
    let body = tcx.optimized_mir(def_id);
    if !body.basic_blocks.iter().any(|data| {
        matches!(
            data.rapx_terminator().kind,
            TerminatorKind::SwitchInt { .. }
        )
    }) {
        return 0;
    }
    let mut graph = PathGraph::new(tcx, def_id);
    graph.find_scc();
    // VM proofs from bounded prefixes are excluded in and after loops.
    let mut loop_affected = FxHashSet::default();
    let mut pending = Vec::new();
    for block in &graph.cfg.blocks {
        if !block.scc.is_trivial() {
            pending.push(block.scc.enter);
            pending.extend(block.scc.nodes.iter().copied());
        }
    }
    while let Some(bb) = pending.pop() {
        if loop_affected.insert(bb) {
            pending.extend(graph.cfg.blocks[bb].next.iter().copied());
        }
    }
    let has_vm_candidate = body.basic_blocks.iter_enumerated().any(|(bb, data)| {
        matches!(
            data.rapx_terminator().kind,
            TerminatorKind::SwitchInt { .. }
        ) && !loop_affected.contains(&bb.as_usize())
    });
    let prefixes = if has_vm_candidate {
        let budget = TargetTimeBudget::new(DESLOPIFY_BOGUS_ENUMERATION_SECS);
        let tree = PathEnumerator::new(&graph, false)
            .with_path_limit(DESLOPIFY_BOGUS_PATH_LIMIT)
            .with_time_budget(Some(budget))
            .stop_on_truncation()
            .enumerate_paths_repeat(0);
        if tree.is_truncated() {
            if budget.expired() {
                rap_warn!(
                    "[deslopify] path enumeration timed out for {}; checking constant branches only",
                    tcx.def_path_str(def_id)
                );
            }
            Vec::new()
        } else {
            tree.to_vecs()
        }
    } else {
        Vec::new()
    };
    let mut reached = FxHashSet::default();
    for path in &prefixes {
        reached.extend(path.iter().copied());
    }

    crate::solver::with_solver_context(Some(DESLOPIFY_BOGUS_Z3_TIMEOUT_MS), || {
        let mut prefix_cache = FxHashMap::default();
        let mut incoming = vec![Vec::new(); graph.cfg.blocks.len()];
        let mut impossible_edges = FxHashSet::default();
        let definitions = constant_definitions(body);
        for (from, block) in graph.cfg.blocks.iter().enumerate() {
            let constant_target = definitions
                .as_ref()
                .and_then(|defs| constant_switch_target(tcx, def_id, body, defs, from));
            for &to in &block.next {
                incoming[to].push(from);
                if !block.is_cleanup
                    && !graph.cfg.blocks[to].is_cleanup
                    && block.next.len() > 1
                    && (constant_target.is_some_and(|target| target != to)
                        || (!loop_affected.contains(&from)
                            && reached.contains(&from)
                            && edge_is_unreachable(
                                tcx,
                                def_id,
                                body,
                                &prefixes,
                                from,
                                to,
                                &mut prefix_cache,
                            )))
                {
                    impossible_edges.insert((from, to));
                }
            }
        }
        // Require an incoming edge before propagating unreachability; optimized MIR
        // may retain isolated blocks that have no corresponding source branch.
        let mut unreachable = FxHashSet::default();
        loop {
            let mut changed = false;
            for bb in 1..incoming.len() {
                if graph.cfg.blocks[bb].is_cleanup || unreachable.contains(&bb) {
                    continue;
                }
                if !incoming[bb].is_empty()
                    && incoming[bb].iter().all(|&from| {
                        unreachable.contains(&from) || impossible_edges.contains(&(from, bb))
                    })
                {
                    unreachable.insert(bb);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let mut blocks: Vec<_> = unreachable.into_iter().collect();
        blocks.sort_unstable();
        if blocks.is_empty() {
            return 0;
        }
        let inactive_cfg = inactive_cfg_arms(tcx, def_id);
        if inactive_cfg.is_empty() {
            return report_unreachable_blocks(tcx, def_id, body, &blocks);
        }
        let mut cfg_blocks: FxHashSet<_> = blocks
            .iter()
            .copied()
            .filter(|&bb| {
                block_source_span(tcx, body, bb).is_some_and(|span| {
                    inactive_cfg
                        .iter()
                        .any(|arm| arm.lo() <= span.lo() && span.hi() <= arm.hi())
                })
            })
            .collect();
        // Join blocks inherit the inactive arm when all their predecessors do.
        loop {
            let mut changed = false;
            for &bb in &blocks {
                if cfg_blocks.contains(&bb) {
                    continue;
                }
                let follows_cfg_arm = !incoming[bb].is_empty()
                    && incoming[bb].iter().all(|from| cfg_blocks.contains(from));
                if follows_cfg_arm {
                    cfg_blocks.insert(bb);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        blocks.retain(|bb| !cfg_blocks.contains(bb));
        report_unreachable_blocks(tcx, def_id, body, &blocks)
    })
}

fn block_source_span(tcx: TyCtxt<'_>, body: &Body<'_>, bb: usize) -> Option<Span> {
    let data = &body.basic_blocks[BasicBlock::from_usize(bb)];
    if data.statements.is_empty()
        && matches!(data.rapx_terminator().kind, TerminatorKind::Unreachable)
    {
        return None;
    }
    let source_map = tcx.sess.source_map();
    let in_body = |span: Span| {
        span.lo() < span.hi() && span.lo() >= body.span.lo() && span.hi() <= body.span.hi()
    };
    let has_source = |span: Span| {
        in_body(span)
            && source_map
                .span_to_snippet(span)
                .is_ok_and(|code| code.chars().any(|c| c.is_alphanumeric()))
    };
    data.statements
        .iter()
        .rev()
        .map(|stmt| stmt.source_info.span)
        .find(|&span| has_source(span))
        .or_else(|| {
            has_source(data.rapx_terminator().source_info.span)
                .then_some(data.rapx_terminator().source_info.span)
        })
}

fn const_bool_expr(tcx: TyCtxt<'_>, expr: &Expr<'_>) -> Option<bool> {
    match expr.kind {
        ExprKind::Path(path) => {
            let did = tcx
                .typeck(expr.hir_id.owner.def_id)
                .qpath_res(&path, expr.hir_id)
                .opt_def_id()?;
            if tcx.def_kind(did) != DefKind::Const {
                return None;
            }
            let ConstValue::Scalar(value) = tcx.const_eval_poly(did).ok()? else {
                return None;
            };
            value.to_bool().discard_err()
        }
        ExprKind::Unary(UnOp::Not, inner) => const_bool_expr(tcx, inner).map(|value| !value),
        ExprKind::DropTemps(inner) => const_bool_expr(tcx, inner),
        _ => None,
    }
}

struct SourceBranches<'tcx> {
    tcx: TyCtxt<'tcx>,
    branches: Vec<(Span, bool)>,
}

impl<'tcx> Visitor<'tcx> for SourceBranches<'tcx> {
    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        match expr.kind {
            ExprKind::If(condition, then, otherwise) => {
                let condition = const_bool_expr(self.tcx, condition);
                self.branches.push((then.span, condition == Some(false)));
                if let Some(otherwise) = otherwise {
                    self.branches
                        .push((otherwise.span, condition == Some(true)));
                }
            }
            ExprKind::Match(_, arms, _) => self
                .branches
                .extend(arms.iter().map(|arm| (arm.body.span, false))),
            _ => {}
        }
        intravisit::walk_expr(self, expr);
    }
}

/// Report only MIR blocks that establish an unreachable source branch.
fn report_unreachable_blocks(
    tcx: TyCtxt<'_>,
    def_id: DefId,
    body: &Body<'_>,
    blocks: &[usize],
) -> usize {
    if blocks.is_empty() {
        return 0;
    }
    let source_map = tcx.sess.source_map();
    let Ok(source) = source_map.span_to_snippet(body.span) else {
        return 0;
    };
    let block_spans: Vec<_> = (0..body.basic_blocks.len())
        .map(|bb| block_source_span(tcx, body, bb))
        .collect();
    let unreachable: FxHashSet<_> = blocks.iter().copied().collect();
    let mut visitor = SourceBranches {
        tcx,
        branches: Vec::new(),
    };
    visitor.visit_body(tcx.hir_body_owned_by(def_id.expect_local()));
    visitor.branches.retain(|(branch, constant_dead)| {
        !branch.from_expansion()
            && branch.lo() >= body.span.lo()
            && branch.hi() <= body.span.hi()
            && block_spans.iter().enumerate().any(|(bb, span)| {
                unreachable.contains(&bb)
                    && span.is_some_and(|span| branch.lo() <= span.lo() && span.hi() <= branch.hi())
            })
            && (*constant_dead
                || !block_spans.iter().enumerate().any(|(bb, span)| {
                    !unreachable.contains(&bb)
                        && span.is_some_and(|span| {
                            branch.lo() <= span.lo() && span.hi() <= branch.hi()
                        })
                }))
    });
    visitor
        .branches
        .sort_by_key(|(span, _)| std::cmp::Reverse(span.hi() - span.lo()));
    let mut covered = FxHashSet::default();
    let mut annotations = Vec::new();
    for (branch, _) in visitor.branches {
        let branch_blocks: Vec<_> = blocks
            .iter()
            .copied()
            .filter(|&bb| {
                block_spans[bb]
                    .is_some_and(|span| branch.lo() <= span.lo() && span.hi() <= branch.hi())
            })
            .collect();
        if branch_blocks.iter().all(|bb| covered.contains(bb)) {
            continue;
        }
        covered.extend(branch_blocks);
        annotations.push(branch);
    }
    if annotations.is_empty() {
        return 0;
    }
    let filename = span_to_filename(body.span);
    let title = format!(
        "[deslopify] {} contains unreachable blocks",
        tcx.def_path_str(def_id)
    );
    let mut snippet = Snippet::source(&source)
        .line_start(span_to_line_number(body.span))
        .origin(&filename)
        .fold(true);
    for span in annotations {
        snippet = snippet.annotation(
            Level::Warning
                .span(relative_pos_range(body.span, span))
                .label("unreachable branch in this build"),
        );
    }
    rap_warn!(
        "{}",
        Renderer::styled().render(Level::Warning.title(&title).snippet(snippet))
    );
    covered.len()
}
