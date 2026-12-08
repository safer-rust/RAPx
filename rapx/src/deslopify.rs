//! Conservative local checks for code that has no observable use.

use crate::analysis::dataflow::access::{self, Access};
use crate::analysis::path::graph::{PathEnumerator, PathGraph};
use crate::cli::DeslopifyArgs;
use crate::compat::{FxHashMap, FxHashSet, MirTerminatorExt as _};
use crate::limit::DESLOPIFY_BOGUS_PATH_LIMIT;
use crate::util::span::{relative_pos_range, span_to_filename, span_to_line_number};
use crate::target_filter::TargetFilter;
use crate::vm::{RelevantItem, VmExecutor, constructor_policy::ConstructorMirMode};
use annotate_snippets::{Level, Renderer, Snippet};
use rustc_hir::{Expr, ExprKind, def::DefKind, def_id::{DefId, LOCAL_CRATE}, intravisit::{self, Visitor}};
use rustc_middle::{
    mir::{BasicBlock, Body, Local, TerminatorKind},
    ty::{TyCtxt, TypeckResults},
};
use rustc_span::{Span, Symbol};
use z3::{Config, Context, SatResult, Solver};

fn source_location(tcx: TyCtxt<'_>, span: Span) -> String {
    let pos = tcx.sess.source_map().lookup_char_pos(span.lo());
    format!("{}:{}", span_to_filename(span), pos.line)
}

fn redundant_reason(access: Access) -> &'static str {
    if access.written {
        "is written but never read"
    } else {
        "is not used"
    }
}

fn collect_fields(tcx: TyCtxt<'_>) -> FxHashMap<DefId, Vec<Access>> {
    let mut fields = FxHashMap::default();
    for local in tcx.iter_local_def_id() {
        if tcx.def_kind(local) != DefKind::Struct {
            continue;
        }
        let did = local.to_def_id();
        let adt = tcx.adt_def(did);
        fields.insert(
            did,
            vec![Access::default(); adt.non_enum_variant().fields.len()],
        );
    }
    fields
}

fn report_fields(tcx: TyCtxt<'_>, fields: &FxHashMap<DefId, Vec<Access>>, filter: TargetFilter<'_>) -> usize {
    let mut found = 0;
    let mut defs: Vec<_> = fields.keys().copied().collect();
    defs.sort_by_key(|did| tcx.def_path_str(*did));
    for did in defs {
        if !filter.matches(tcx, did) {
            continue;
        }
        let adt = tcx.adt_def(did);
        // External crates may read a public field without local MIR evidence.
        let redundant: Vec<_> = adt
            .non_enum_variant()
            .fields
            .iter()
            .zip(&fields[&did])
            .filter(|(field, usage)| {
                !tcx.def_span(field.did).from_expansion()
                    && !usage.read
                    && !tcx.visibility(field.did).is_public()
            })
            .collect();
        if redundant.is_empty() {
            continue;
        }
        rap_warn!(
            "[deslopify] {} contains redundant fields:",
            tcx.def_path_str(did)
        );
        for (field, usage) in redundant {
            rap_warn!(
                "  {} {} ({})",
                field.name,
                redundant_reason(*usage),
                source_location(tcx, tcx.def_span(field.did))
            );
            found += 1;
        }
    }
    found
}

fn report_params(tcx: TyCtxt<'_>, def_id: DefId, body: &Body<'_>, locals: &[Access]) -> usize {
    let mut found = 0;
    for (index, usage) in locals[1..=body.arg_count].iter().enumerate() {
        if usage.read {
            continue;
        }
        if found == 0 {
            rap_warn!(
                "[deslopify] {} contains redundant parameters:",
                tcx.def_path_str(def_id)
            );
        }
        let span = body.local_decls[Local::from_usize(index + 1)]
            .source_info
            .span;
        rap_warn!(
            "  argument #{} {} ({})",
            index + 1,
            redundant_reason(*usage),
            source_location(tcx, span)
        );
        found += 1;
    }
    found
}

/// Collect function references, including calls through method syntax and function values.
struct FunctionReferences<'tcx> {
    owner: DefId,
    typeck: &'tcx TypeckResults<'tcx>,
    used: FxHashSet<DefId>,
}

impl<'tcx> Visitor<'tcx> for FunctionReferences<'tcx> {
    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        let callee = match &expr.kind {
            ExprKind::Path(path) => self.typeck.qpath_res(path, expr.hir_id).opt_def_id(),
            ExprKind::MethodCall(..) => self.typeck.type_dependent_def_id(expr.hir_id),
            _ => None,
        };
        if let Some(callee) = callee && callee != self.owner {
            self.used.insert(callee);
        }
        intravisit::walk_expr(self, expr);
    }
}

fn collect_function_references(tcx: TyCtxt<'_>) -> FxHashSet<DefId> {
    let mut used = FxHashSet::default();
    for owner in tcx.hir_body_owners() {
        let body = tcx.hir_body_owned_by(owner);
        let mut visitor = FunctionReferences {
            owner: owner.to_def_id(),
            typeck: tcx.typeck_body(body.id()),
            used: FxHashSet::default(),
        };
        visitor.visit_body(body);
        used.extend(visitor.used);
    }
    used
}

/// A function may be used by generated code, trait dispatch, or another crate.
fn externally_used_function(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    let local = def_id.expect_local();
    if tcx.entry_fn(()).is_some_and(|(entry, _)| entry == def_id)
        || (tcx.entry_fn(()).is_none() && tcx.effective_visibilities(()).is_reachable(local))
        || tcx.trait_impl_of_assoc(def_id).is_some()
        || tcx.opt_associated_item(def_id).is_some_and(|item| item.trait_container(tcx).is_some())
    {
        return true;
    }
    ["test", "bench", "no_mangle", "export_name", "used"]
        .iter()
        .any(|name| crate::compat::get_all_attrs(tcx, def_id).iter().any(|attr| {
            crate::compat::attribute_path_matches(attr, &[Symbol::intern(name)])
        }))
}

fn report_unused_functions(tcx: TyCtxt<'_>, filter: TargetFilter<'_>) -> usize {
    let used = collect_function_references(tcx);
    let mut candidates: Vec<_> = tcx.iter_local_def_id()
        .filter(|&local| matches!(tcx.def_kind(local), DefKind::Fn | DefKind::AssocFn))
        .map(|local| local.to_def_id())
        .filter(|&did| {
            tcx.hir_maybe_body_owned_by(did.expect_local()).is_some()
                && !tcx.def_span(did).is_dummy()
                && !tcx.def_span(did).from_expansion()
                && filter.matches(tcx, did)
                && !used.contains(&did)
                && !externally_used_function(tcx, did)
        })
        .collect();
    candidates.sort_by_key(|&did| tcx.def_path_str(did));
    for did in &candidates {
        rap_warn!("[deslopify] {} is an unused function ({})", tcx.def_path_str(*did), source_location(tcx, tcx.def_span(*did)));
    }
    candidates.len()
}

/// Prove a CFG edge infeasible under every enumerated prefix reaching its source.
fn edge_is_unreachable<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    body: &'tcx Body<'tcx>,
    prefixes: &[Vec<usize>],
    from: usize,
    to: usize,
    context: &Context,
) -> bool {
    let mut examined = false;
    for path in prefixes {
        for (position, &block) in path.iter().enumerate() {
            if block != from {
                continue;
            }
            // Calls can expand into arbitrarily large VM traces; leave their edges unproved.
            if path[..=position].iter().any(|&bb| matches!(
                body.basic_blocks[BasicBlock::from_usize(bb)].rapx_terminator().kind,
                TerminatorKind::Call { .. } | TerminatorKind::TailCall { .. }
            )) {
                return false;
            }
            examined = true;
            let mut items = Vec::new();
            for (index, &bb_index) in path[..=position].iter().enumerate() {
                let bb = BasicBlock::from_usize(bb_index);
                for stmt_index in 0..body.basic_blocks[bb].statements.len() {
                    items.push(RelevantItem::Statement {
                        def_id,
                        block: bb,
                        global_block: None,
                        stmt_index,
                    });
                }
                let next = if index == position {
                    to
                } else {
                    path[index + 1]
                };
                items.push(RelevantItem::Terminator {
                    def_id,
                    block: bb,
                    global_block: None,
                    switch_succ: Some(BasicBlock::from_usize(next)),
                });
            }
            let mut vm = VmExecutor::new(context, tcx, def_id, None, ConstructorMirMode::Expand);
            vm.init_parameters();
            let states = VmExecutor::execute_items(vec![vm], &items, true);
            for state in states {
                let diagnostics = state.diagnostics();
                if diagnostics.is_unsupported()
                    || diagnostics.has_incomplete_inline_branch()
                    || !diagnostics.unsupported_effects().is_empty()
                    || !diagnostics.missing_mir().is_empty()
                    || state.inline_truncated()
                {
                    return false;
                }
                let solver = Solver::new(context);
                state.assert_path_constraints(&solver);
                if crate::vm::solver::check(&solver) != SatResult::Unsat {
                    return false;
                }
            }
        }
    }
    examined
}

fn report_bogus(tcx: TyCtxt<'_>, def_id: DefId) -> usize {
    // This pass does not enumerate generic instantiations.
    if tcx.generics_of(def_id).requires_monomorphization(tcx) {
        return 0;
    }
    let body = tcx.optimized_mir(def_id);
    if !body.basic_blocks.iter().any(|data| matches!(data.rapx_terminator().kind, TerminatorKind::SwitchInt { .. })) {
        return 0;
    }
    let mut graph = PathGraph::new(tcx, def_id);
    graph.conservative_origins = true;
    graph.find_scc();
    // A finite loop expansion cannot prove a block unreachable.
    if graph
        .cfg
        .blocks
        .iter()
        .any(|block| !block.scc.backedges.is_empty() || !block.scc.nodes.is_empty())
    {
        return 0;
    }
    let tree = PathEnumerator::new(&graph).with_path_limit(DESLOPIFY_BOGUS_PATH_LIMIT).enumerate_paths_repeat(0);
    if tree.is_truncated() || tree.is_empty() {
        return 0;
    }
    let prefixes = tree.to_vecs();
    let mut reached = FxHashSet::default();
    for path in &prefixes {
        reached.extend(path.iter().copied());
    }
    let mut config = Config::new();
    config.set_timeout_msec(1_000);
    let context = Context::new(&config);
    let mut incoming = vec![Vec::new(); graph.cfg.blocks.len()];
    let mut impossible_edges = FxHashSet::default();
    for (from, block) in graph.cfg.blocks.iter().enumerate() {
        for &to in &block.next {
            incoming[to].push(from);
            if !block.is_cleanup
                && !graph.cfg.blocks[to].is_cleanup
                && reached.contains(&from)
                && block.next.len() > 1
                && edge_is_unreachable(tcx, def_id, body, &prefixes, from, to, &context)
            {
                impossible_edges.insert((from, to));
            }
        }
    }
    // A block is unreachable only when every incoming edge is impossible or
    // comes from an already unreachable block.
    let mut unreachable = FxHashSet::default();
    loop {
        let mut changed = false;
        for bb in 1..incoming.len() {
            if graph.cfg.blocks[bb].is_cleanup || unreachable.contains(&bb) {
                continue;
            }
            if incoming[bb]
                .iter()
                .all(|&from| unreachable.contains(&from) || impossible_edges.contains(&(from, bb)))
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
    report_unreachable_blocks(tcx, def_id, body, &blocks);
    blocks.len()
}

/// Highlight the source locations represented by unreachable MIR blocks.
fn report_unreachable_blocks(tcx: TyCtxt<'_>, def_id: DefId, body: &Body<'_>, blocks: &[usize]) {
    if blocks.is_empty() {
        return;
    }
    let source_map = tcx.sess.source_map();
    let Ok(source) = source_map.span_to_snippet(body.span) else {
        rap_warn!(
            "[deslopify] {} contains unreachable blocks:",
            tcx.def_path_str(def_id)
        );
        for bb in blocks {
            rap_warn!("  bb{bb} is unreachable");
        }
        return;
    };
    let annotations: Vec<_> = blocks
        .iter()
        .filter_map(|&bb| {
            let data = &body.basic_blocks[BasicBlock::from_usize(bb)];
            let in_body = |span: Span| {
                span.lo() < span.hi() && span.lo() >= body.span.lo() && span.hi() <= body.span.hi()
            };
            let span = data
                .statements
                .iter()
                .rev()
                .map(|stmt| stmt.source_info.span)
                .find(|&span| {
                    in_body(span)
                        && source_map
                            .span_to_snippet(span)
                            .is_ok_and(|code| code.chars().any(|c| c.is_alphanumeric()))
                })
                .or_else(|| {
                    in_body(data.rapx_terminator().source_info.span)
                        .then_some(data.rapx_terminator().source_info.span)
                })?;
            Some((bb, span, format!("bb{bb}: unreachable code")))
        })
        .collect();
    if annotations.is_empty() {
        rap_warn!(
            "[deslopify] {} contains unreachable blocks:",
            tcx.def_path_str(def_id)
        );
        for bb in blocks {
            rap_warn!("  bb{bb} is unreachable (source span unavailable)");
        }
        return;
    }
    let filename = span_to_filename(body.span);
    let mut snippet = Snippet::source(&source)
        .line_start(span_to_line_number(body.span))
        .origin(&filename)
        .fold(false);
    for (_, span, label) in &annotations {
        snippet = snippet.annotation(
            Level::Warning
                .span(relative_pos_range(body.span, *span))
                .label(label),
        );
    }
    let title = format!(
        "[deslopify] {} contains unreachable blocks",
        tcx.def_path_str(def_id)
    );
    rap_warn!(
        "{}",
        Renderer::styled().render(Level::Warning.title(&title).snippet(snippet))
    );
    for bb in blocks {
        if !annotations.iter().any(|(annotated, _, _)| annotated == bb) {
            rap_warn!("  bb{bb} is unreachable (source span unavailable)");
        }
    }
}

pub(crate) fn run(tcx: TyCtxt<'_>, args: &DeslopifyArgs) {
    let filter = args.filter.as_filter();
    if let Some(name) = filter.crate_name && !filter.crate_matches(tcx, LOCAL_CRATE) {
        rap_warn!("[deslopify] --crate \"{name}\" matched no targets");
        return;
    }
    let all = !args.field && !args.function && !args.param && !args.bogus;
    let fields_enabled = all || args.field;
    let functions_enabled = all || args.function;
    let params_enabled = all || args.param;
    let bogus_enabled = all || args.bogus;
    let mut fields = if fields_enabled {
        collect_fields(tcx)
    } else {
        FxHashMap::default()
    };
    let mut param_count = 0;
    let mut bogus_count = 0;

    for local in tcx.mir_keys(()) {
        let def_id = local.to_def_id();
        let def_kind = tcx.def_kind(def_id);
        let is_function = matches!(def_kind, DefKind::Fn | DefKind::AssocFn);
        if fields_enabled || (params_enabled && is_function) {
            let body = match def_kind {
                DefKind::Fn | DefKind::AssocFn | DefKind::Closure => tcx.optimized_mir(def_id),
                DefKind::Const
                | DefKind::Static { .. }
                | DefKind::AssocConst
                | DefKind::AnonConst => tcx.mir_for_ctfe(def_id),
                _ => continue,
            };
            let summary = access::collect(tcx, body);
            for (did, accesses) in summary.fields {
                if let Some(merged) = fields.get_mut(&did) {
                    for (target, access) in merged.iter_mut().zip(accesses) {
                        target.merge(access);
                    }
                }
            }
            if params_enabled && is_function && filter.matches(tcx, def_id) {
                param_count += report_params(tcx, def_id, body, &summary.locals);
            }
        }
        if bogus_enabled && is_function && filter.matches(tcx, def_id) {
            bogus_count += report_bogus(tcx, def_id);
        }
    }
    let field_count = if fields_enabled {
        report_fields(tcx, &fields, filter)
    } else {
        0
    };
    let function_count = if functions_enabled { report_unused_functions(tcx, filter) } else { 0 };
    rap_info!(
        "[deslopify] {} redundant fields, {} unused functions, {} parameters, {} unreachable blocks",
        field_count,
        function_count,
        param_count,
        bogus_count
    );
}
