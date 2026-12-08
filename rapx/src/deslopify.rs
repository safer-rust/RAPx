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
use rustc_hir::{
    Expr, ExprKind, HirId, ItemKind,
    def::DefKind,
    def_id::{DefId, LOCAL_CRATE},
    intravisit::{self, Visitor},
};
use rustc_middle::{
    mir::{BasicBlock, Body, Local, TerminatorKind},
    ty::{AssocKind, Ty, TyCtxt, TyKind, TypeckResults},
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

fn report_params(tcx: TyCtxt<'_>, def_id: DefId, args: &[Access]) -> usize {
    let mut found = 0;
    let body = tcx.optimized_mir(def_id);
    let has_self = matches!(tcx.opt_associated_item(def_id).map(|item| item.kind), Some(AssocKind::Fn { has_self: true, .. }));
    for (index, usage) in args.iter().enumerate() {
        if usage.read || (index == 0 && has_self) {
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

/// Report unused parameter positions only when every local impl of a private trait ignores them.
fn report_trait_params(tcx: TyCtxt<'_>, params: &FxHashMap<DefId, Vec<Access>>, filter: TargetFilter<'_>) -> usize {
    let mut methods: FxHashMap<DefId, (Vec<bool>, bool)> = FxHashMap::default();
    for local in tcx.iter_local_def_id() {
        let impl_id = local.to_def_id();
        if !matches!(tcx.def_kind(impl_id), DefKind::Impl { .. }) {
            continue;
        }
        let ItemKind::Impl(impl_block) = &tcx.hir_expect_item(local).kind else { continue };
        if impl_block.of_trait.is_none() {
            continue;
        }
        let trait_id = tcx.impl_trait_id(impl_id);
        if !trait_id.is_local() || tcx.effective_visibilities(()).is_reachable(trait_id.expect_local()) {
            continue;
        }
        let impl_items = tcx.associated_items(impl_id);
        for item in tcx.associated_items(trait_id).in_definition_order() {
            let AssocKind::Fn { .. } = item.kind else { continue };
            let method_id = item.def_id;
            let selected = impl_items.in_definition_order()
                .find(|impl_item| impl_item.trait_item_def_id() == Some(method_id))
                .map_or(method_id, |impl_item| impl_item.def_id);
            let arg_count = tcx.fn_sig(method_id).skip_binder().inputs().skip_binder().len();
            let (read, complete) = methods.entry(method_id).or_insert_with(|| (vec![false; arg_count], true));
            let Some(accesses) = params.get(&selected) else {
                *complete = false;
                continue;
            };
            if accesses.len() != read.len() {
                *complete = false;
                continue;
            }
            for (seen, access) in read.iter_mut().zip(accesses) {
                *seen |= access.read;
            }
        }
    }

    let mut method_ids: Vec<_> = methods.keys().copied().collect();
    method_ids.sort_by_key(|did| tcx.def_path_str(*did));
    let mut found = 0;
    for method_id in method_ids {
        if !filter.matches(tcx, method_id) || tcx.def_span(method_id).from_expansion() {
            continue;
        }
        let (read, complete) = &methods[&method_id];
        if !complete {
            continue;
        }
        let has_self = matches!(tcx.opt_associated_item(method_id).map(|item| item.kind), Some(AssocKind::Fn { has_self: true, .. }));
        let mut reported = false;
        for (index, used) in read.iter().enumerate() {
            if *used || (index == 0 && has_self) {
                continue;
            }
            if !reported {
                rap_warn!("[deslopify] {} contains redundant parameters:", tcx.def_path_str(method_id));
                reported = true;
            }
            rap_warn!("  argument #{} is not used ({})", index + 1, source_location(tcx, tcx.def_span(method_id)));
            found += 1;
        }
    }
    found
}

/// Find functions coerced to a function pointer, including registry entries.
#[derive(Default)]
struct CallbackUses<'tcx> {
    by_signature: FxHashMap<Ty<'tcx>, FxHashSet<DefId>>,
    value_uses: FxHashSet<DefId>,
    untyped_uses: FxHashSet<DefId>,
}

struct CallbackReferences<'tcx> {
    typeck: &'tcx TypeckResults<'tcx>,
    uses: CallbackUses<'tcx>,
    direct_calls: FxHashSet<HirId>,
}

impl<'tcx> Visitor<'tcx> for CallbackReferences<'tcx> {
    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        if let ExprKind::Call(callee, _) = &expr.kind {
            self.direct_calls.insert(callee.hir_id);
        }
        if let ExprKind::Path(path) = &expr.kind
            && let Some(did) = self.typeck.qpath_res(path, expr.hir_id).opt_def_id()
            && matches!(self.typeck.expr_ty(expr).kind(), TyKind::FnDef(..))
            && !self.direct_calls.contains(&expr.hir_id)
        {
            self.uses.value_uses.insert(did);
            let signature = self.typeck.expr_ty_adjusted(expr);
            if matches!(signature.kind(), TyKind::FnPtr(..)) {
                self.uses.by_signature.entry(signature).or_default().insert(did);
            } else {
                self.uses.untyped_uses.insert(did);
            }
        }
        intravisit::walk_expr(self, expr);
    }
}

fn callback_references<'tcx>(tcx: TyCtxt<'tcx>) -> CallbackUses<'tcx> {
    let mut all = CallbackUses::default();
    for owner in tcx.hir_body_owners() {
        let body = tcx.hir_body_owned_by(owner);
        let mut visitor = CallbackReferences {
            typeck: tcx.typeck_body(body.id()),
            uses: CallbackUses::default(),
            direct_calls: FxHashSet::default(),
        };
        visitor.visit_body(body);
        for (signature, functions) in visitor.uses.by_signature {
            all.by_signature.entry(signature).or_default().extend(functions);
        }
        all.value_uses.extend(visitor.uses.value_uses);
        all.untyped_uses.extend(visitor.uses.untyped_uses);
    }
    all
}

fn callback_signature_is_open<'tcx>(tcx: TyCtxt<'tcx>, signature: Ty<'tcx>) -> bool {
    tcx.iter_local_def_id().any(|local| {
        if !matches!(tcx.def_kind(local), DefKind::Fn | DefKind::AssocFn) {
            return false;
        }
        let sig = tcx.fn_sig(local).skip_binder();
        sig.inputs().skip_binder().iter().any(|ty| *ty == signature)
            || sig.output().skip_binder() == signature
    })
}

/// A private function pointer alias is reportable only when every known callback ignores the position.
fn report_callback_params<'tcx>(
    tcx: TyCtxt<'tcx>,
    params: &FxHashMap<DefId, Vec<Access>>,
    callbacks: &CallbackUses<'tcx>,
    filter: TargetFilter<'_>,
) -> usize {
    let mut found = 0;
    let mut aliases: Vec<_> = tcx.iter_local_def_id().filter(|&local| tcx.def_kind(local) == DefKind::TyAlias).collect();
    aliases.sort_by_key(|&local| tcx.def_path_str(local.to_def_id()));
    let mut seen_signatures = FxHashSet::default();
    for local in aliases {
        if tcx.effective_visibilities(()).is_reachable(local) {
            continue;
        }
        let alias = local.to_def_id();
        if !filter.matches(tcx, alias) || tcx.def_span(alias).from_expansion() || tcx.generics_of(alias).count() != 0 {
            continue;
        }
        let signature = tcx.type_of(alias).instantiate_identity().skip_norm_wip();
        if !seen_signatures.insert(signature) || callback_signature_is_open(tcx, signature) {
            continue;
        }
        let Some(functions) = callbacks.by_signature.get(&signature) else { continue };
        if functions.is_empty() || functions.iter().any(|did| !params.contains_key(did) || callbacks.untyped_uses.contains(did)) {
            continue;
        }
        let count = tcx.fn_sig(*functions.iter().next().unwrap()).skip_binder().inputs().skip_binder().len();
        if functions.iter().any(|did| params[did].len() != count) {
            continue;
        }
        let mut reported = false;
        for index in 0..count {
            if functions.iter().any(|did| params[did][index].read) {
                continue;
            }
            if !reported {
                rap_warn!("[deslopify] {} contains redundant callback parameters:", tcx.def_path_str(alias));
                reported = true;
            }
            rap_warn!("  argument #{} is not used by any callback ({})", index + 1, source_location(tcx, tcx.def_span(alias)));
            found += 1;
        }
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
    report_unreachable_blocks(tcx, def_id, body, &blocks)
}

/// Highlight the source locations represented by unreachable MIR blocks.
fn report_unreachable_blocks(tcx: TyCtxt<'_>, def_id: DefId, body: &Body<'_>, blocks: &[usize]) -> usize {
    if blocks.is_empty() {
        return 0;
    }
    let source_map = tcx.sess.source_map();
    let Ok(source) = source_map.span_to_snippet(body.span) else {
        return 0;
    };
    let annotations: Vec<_> = blocks
        .iter()
        .filter_map(|&bb| {
            let data = &body.basic_blocks[BasicBlock::from_usize(bb)];
            if data.statements.is_empty() && matches!(data.rapx_terminator().kind, TerminatorKind::Unreachable) {
                return None;
            }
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
                    let span = data.rapx_terminator().source_info.span;
                    (in_body(span) && source_map.span_to_snippet(span).is_ok_and(|code| code.chars().any(|c| c.is_alphanumeric()))).then_some(span)
                })?;
            Some((bb, span, format!("bb{bb}: unreachable code")))
        })
        .collect();
    if annotations.is_empty() {
        return 0;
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
    annotations.len()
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
    let mut param_accesses = FxHashMap::default();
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
            if params_enabled && is_function {
                param_accesses.insert(def_id, summary.locals[1..=body.arg_count].to_vec());
            }
        }
        if bogus_enabled && is_function && filter.matches(tcx, def_id) {
            bogus_count += report_bogus(tcx, def_id);
        }
    }
    let mut param_count = 0;
    if params_enabled {
        let callbacks = callback_references(tcx);
        let mut param_ids: Vec<_> = param_accesses.keys().copied().collect();
        param_ids.sort_by_key(|&did| tcx.def_path_str(did));
        for def_id in param_ids {
            let args = &param_accesses[&def_id];
            if !filter.matches(tcx, def_id) || tcx.def_span(def_id).from_expansion() || args.iter().all(|access| access.read) || callbacks.value_uses.contains(&def_id) {
                continue;
            }
            if tcx.opt_associated_item(def_id).is_some_and(|item| {
                item.trait_container(tcx).is_some() || item.trait_item_def_id().is_some()
            }) {
                continue;
            }
            param_count += report_params(tcx, def_id, args);
        }
        param_count += report_trait_params(tcx, &param_accesses, filter);
        param_count += report_callback_params(tcx, &param_accesses, &callbacks, filter);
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
