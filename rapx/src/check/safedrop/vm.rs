use std::rc::Rc;

use crate::analysis::path::PathTree;
use crate::check::safedrop::bug_records::{BugRecords, BugType, LocalSpot, TyBug};
use crate::compat::MirTerminatorExt as _;
use crate::compat::{FxHashMap, FxHashSet};
use crate::def_ids::type_ids;
use crate::solver::with_solver_context;
use crate::util::source::{get_filename, get_name};
use crate::vm::{
    RelevantItem, VmExecutor,
    constructor_policy::ConstructorMirMode,
    diagnostics::{Diagnostics, UNRESOLVED_POINTEE_DROP},
    outcome::{ExecutionOutcome, ExecutionStatus},
    prefix_cache::{PrefixItemKey, PrefixStateCache},
    session::{CleanupPolicy, ExecutionPolicy, InlineBudget, VmSession},
    state::{AllocId, MemoryEvent, MemoryEventKind, VmValue},
};
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{BasicBlock, Local, TerminatorKind},
    ty::{TyCtxt, TyKind},
};
use rustc_span::{Span, Symbol};
use z3::{Params, SatResult, Solver, ast::Int};

#[derive(Clone, Copy)]
enum SafeDropEventKind {
    Drop,
    DoubleFree,
    UseAfterFree,
    UseAfterDrop(LocalSpot),
    DanglingPointer,
}

struct SafeDropEvent {
    alloc_id: AllocId,
    kind: SafeDropEventKind,
    block: Option<usize>,
    local: usize,
    span: Span,
}

fn classify_event(event: &MemoryEvent, target: DefId) -> Option<SafeDropEvent> {
    let kind = match (event.kind, event.was_dead) {
        (MemoryEventKind::Drop, false) => SafeDropEventKind::Drop,
        (MemoryEventKind::Drop, true) => SafeDropEventKind::DoubleFree,
        (MemoryEventKind::Use, true) => SafeDropEventKind::UseAfterFree,
        (MemoryEventKind::Use, false) => return None,
        (MemoryEventKind::UseAfterDrop { drop, local }, false)
            if drop.def_id == target && event.site.is_some_and(|site| site.def_id == target) =>
        {
            SafeDropEventKind::UseAfterDrop(LocalSpot::new(drop.block, local))
        }
        (MemoryEventKind::UseAfterDrop { .. }, _) => return None,
    };
    Some(SafeDropEvent {
        alloc_id: event.alloc_id,
        kind,
        block: event.site.map(|site| site.block),
        local: event.local,
        span: event.site.map_or(rustc_span::DUMMY_SP, |site| site.span),
    })
}

/// Execute one MIR item and recover only the opaque calls SafeDrop can safely continue past.
fn execute_item<'tcx>(
    states: Vec<VmExecutor<'tcx>>,
    item: &RelevantItem<'tcx>,
) -> Vec<VmExecutor<'tcx>> {
    let mut next = Vec::new();
    for state in states {
        let recovery = if let RelevantItem::Terminator { def_id, block, .. } = item {
            let terminator = &state.body_for(*def_id).basic_blocks[*block].rapx_terminator();
            if let TerminatorKind::Call {
                args, destination, ..
            } = &terminator.kind
            {
                let scalar_args = args.iter().all(|arg| {
                    let value = state.value_of_operand(&arg.node);
                    value.provenance.is_none()
                        && !matches!(value.ty.kind(), TyKind::Ref(..) | TyKind::RawPtr(..))
                });
                Some((state.diagnostics().clone(), destination.local, scalar_args))
            } else {
                None
            }
        } else {
            None
        };
        for mut state in VmExecutor::execute_items(
            vec![state],
            std::slice::from_ref(item),
            CleanupPolicy::RetainSelected,
        )
        .into_states()
        {
            if let Some((before, destination, scalar_args)) = &recovery {
                recover_opaque_call(&mut state, before, *destination, *scalar_args);
            }
            if let RelevantItem::Terminator { def_id, block, .. } = item
                && matches!(
                    state.body_for(*def_id).basic_blocks[*block]
                        .rapx_terminator()
                        .kind,
                    TerminatorKind::SwitchInt { .. }
                )
            {
                let solver = Solver::new();
                let mut params = Params::new();
                params.set_u32("timeout", crate::limit::PATH_FEASIBILITY_TIMEOUT_MS);
                let configured = solver.set_params(&params).is_ok();
                state.assert_path_constraints(&solver);
                // Keep uncertain branches; prune only proven contradictions.
                // Keep the per-query timeout on the solver doing the work.
                if configured && solver.check() == SatResult::Unsat {
                    continue;
                }
            }
            next.push(state);
        }
    }
    next
}

fn replay_items<'tcx>(
    mut states: Vec<VmExecutor<'tcx>>,
    items: &[RelevantItem<'tcx>],
) -> ExecutionOutcome<'tcx> {
    for item in items {
        states = execute_item(states, item);
    }
    ExecutionOutcome::new(states)
}

fn recover_opaque_call<'tcx>(
    state: &mut VmExecutor<'tcx>,
    before: &Diagnostics,
    destination: Local,
    scalar_args: bool,
) {
    let ty = state.frame_body().local_decls[destination].ty;
    const COPY_MEMORY_TARGET_UNAVAILABLE: &str = "CopyMemory target unavailable";
    if state
        .diagnostics()
        .only_unsupported_effect_since(before, UNRESOLVED_POINTEE_DROP)
    {
        state.recover_unsupported_effect(before, UNRESOLVED_POINTEE_DROP);
    } else if state
        .diagnostics()
        .only_unsupported_effect_since(before, COPY_MEMORY_TARGET_UNAVAILABLE)
        && matches!(ty.kind(), TyKind::Adt(def, _) if type_ids::is_std_string(def.did()))
    {
        if state.try_materialize_struct_result(destination) {
            state.recover_unsupported_effect(before, COPY_MEMORY_TARGET_UNAVAILABLE);
        }
    } else if scalar_args && state.diagnostics().only_missing_mir_since(before) {
        if !state.try_materialize_struct_result(destination) {
            state.set_local(
                destination,
                VmValue::new(Int::fresh_const("opaque_result"), ty),
            );
        }
        state.recover_missing_mir(before);
    }
}

pub(crate) fn analyze<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, paths: &PathTree) {
    with_solver_context(Some(crate::limit::Z3_TIMEOUT_MS), || {
        let session = VmSession::new(
            tcx,
            def_id,
            None,
            ExecutionPolicy {
                constructors: ConstructorMirMode::InvariantFirst,
                memory_events: true,
                inline_budget: Some(InlineBudget {
                    max_mir_items: crate::limit::MAX_INLINE_MIR_ITEMS,
                    solver_timeout_ms: crate::limit::SAFEDROP_INLINE_TIMEOUT_MS,
                }),
                recursive_summaries: None,
            },
        );
        let body = tcx.optimized_mir(def_id);
        let mut bugs = BugRecords::new();
        let mut cache = PrefixStateCache::new();
        let paths = paths.to_vecs();
        let mut sorted_paths: Vec<&[usize]> = paths.iter().map(Vec::as_slice).collect();
        sorted_paths.sort_unstable();
        let mut shared_prefixes = FxHashSet::default();
        for pair in sorted_paths.windows(2) {
            let common = pair[0]
                .iter()
                .zip(pair[1])
                .take_while(|(a, b)| a == b)
                .count();
            if common > 1 {
                // The divergent block has a path-specific terminator successor.
                shared_prefixes.insert(pair[0][..common - 1].to_vec());
            }
        }
        let initial = || session.initial_states(&[]);
        for path in paths {
            let mut items = Vec::new();
            let mut cache_ends = Vec::new();
            for (position, &bb_idx) in path.iter().enumerate() {
                let block = BasicBlock::from_usize(bb_idx);
                let data = &body.basic_blocks[block];
                for stmt_index in 0..data.statements.len() {
                    items.push(RelevantItem::Statement {
                        def_id,
                        block,
                        global_block: None,
                        stmt_index,
                    });
                }
                items.push(RelevantItem::Terminator {
                    def_id,
                    block,
                    global_block: None,
                    switch_succ: path.get(position + 1).copied().map(BasicBlock::from_usize),
                });
                if shared_prefixes.contains(&path[..position + 1]) {
                    cache_ends.push(items.len());
                }
            }
            let states = if cache_ends.is_empty() {
                Rc::new(replay_items(initial(), &items))
            } else {
                cache.states_for(
                    PrefixItemKey::MemoryEvents,
                    &items,
                    &cache_ends,
                    || initial(),
                    replay_items,
                )
            };
            for state in states.states() {
                let trace = state.memory_events().expect("memory trace enabled");
                let mut events: Vec<_> = trace
                    .iter()
                    .filter_map(|event| classify_event(event, def_id))
                    .collect();
                // Earlier events remain useful on a stopped path, but its final
                // state must not be mistaken for the function's exit state.
                if state.execution_status() == ExecutionStatus::Complete
                    && let Some(&last) = path.last()
                {
                    record_dangling_exit(state, body, last, &mut events);
                }
                collect_events(&events, body, &mut bugs);
            }
        }
        report(tcx, def_id, body, &bugs);
    })
}

fn record_dangling_exit<'tcx>(
    state: &VmExecutor<'tcx>,
    body: &rustc_middle::mir::Body<'tcx>,
    last: usize,
    events: &mut Vec<SafeDropEvent>,
) {
    let data = &body.basic_blocks[BasicBlock::from_usize(last)];
    let is_cleanup = data.is_cleanup;
    let is_return = matches!(data.rapx_terminator().kind, TerminatorKind::Return);
    if !is_cleanup && !is_return {
        return;
    }
    for local_idx in (if is_cleanup { 1 } else { 0 })..=body.arg_count {
        let local = Local::from_usize(local_idx);
        let ty = body.local_decls[local].ty;
        let alloc_ids: Vec<_> = match ty.kind() {
            TyKind::Ref(..) => state
                .local_value(local)
                .and_then(VmValue::provenance_alloc_id)
                .into_iter()
                .collect(),
            // Aggregate provenance describes its storage; inspect declared owner fields instead.
            TyKind::Adt(..) if local_idx == 0 => state
                .container_ptr_fields(ty)
                .unwrap_or_else(|partial| partial)
                .into_iter()
                .filter(|path| state.pointer_ownership_at_path(ty, path).is_some())
                .filter_map(|path| {
                    state
                        .field_value(local, &path)
                        .and_then(VmValue::provenance_alloc_id)
                })
                .collect(),
            _ => Vec::new(),
        };
        if let Some(alloc_id) = alloc_ids
            .into_iter()
            .find(|&id| state.allocation_is_dead(id))
        {
            events.push(SafeDropEvent {
                alloc_id,
                kind: SafeDropEventKind::DanglingPointer,
                block: Some(last),
                local: local_idx,
                span: if local_idx == 0 {
                    data.rapx_terminator().source_info.span
                } else {
                    body.span
                },
            });
        }
    }
}

fn collect_events<'tcx>(
    events: &[SafeDropEvent],
    body: &rustc_middle::mir::Body<'tcx>,
    bugs: &mut BugRecords,
) {
    let mut drops: FxHashMap<AllocId, LocalSpot> = FxHashMap::default();
    for event in events {
        let Some(bb) = event.block else { continue };
        let trigger = LocalSpot::new(bb, event.local);
        let drop_spot = match event.kind {
            SafeDropEventKind::Drop => {
                drops.insert(event.alloc_id, trigger);
                continue;
            }
            SafeDropEventKind::UseAfterDrop(drop_spot) => drop_spot,
            _ => drops.get(&event.alloc_id).copied().unwrap_or_default(),
        };
        let bug = |bug_type, value_dropped| TyBug {
            drop_spot,
            trigger_info: trigger,
            span: event.span,
            bug_type,
            value_dropped,
        };
        let is_cleanup = body.basic_blocks[BasicBlock::from_usize(bb)].is_cleanup;
        let (kind, map) = match event.kind {
            SafeDropEventKind::DoubleFree if is_cleanup => {
                (BugType::DoubleFree, &mut bugs.df_bugs_unwind)
            }
            SafeDropEventKind::DoubleFree => (BugType::DoubleFree, &mut bugs.df_bugs),
            SafeDropEventKind::UseAfterFree | SafeDropEventKind::UseAfterDrop(_) => {
                let value_dropped = matches!(event.kind, SafeDropEventKind::UseAfterDrop(_));
                bugs.uaf_bugs
                    .entry((event.local, value_dropped))
                    .or_insert_with(|| bug(BugType::UseAfterFree, value_dropped));
                continue;
            }
            SafeDropEventKind::DanglingPointer if is_cleanup => {
                (BugType::DanglingPointer, &mut bugs.dp_bugs_unwind)
            }
            SafeDropEventKind::DanglingPointer => (BugType::DanglingPointer, &mut bugs.dp_bugs),
            SafeDropEventKind::Drop => unreachable!(),
        };
        map.entry(event.local).or_insert_with(|| bug(kind, false));
    }
}

fn report<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    body: &rustc_middle::mir::Body<'tcx>,
    bugs: &BugRecords,
) {
    if bugs.is_bug_free() || get_filename(tcx, def_id).is_some_and(|name| name.contains(".cargo")) {
        return;
    }
    let name = get_name(tcx, def_id).unwrap_or_else(|| Symbol::intern("no symbol available"));
    let span = tcx.def_span(def_id);
    bugs.df_bugs_output(body, name, span);
    bugs.uaf_bugs_output(body, name, span);
    bugs.dp_bug_output(body, name, span);
}
