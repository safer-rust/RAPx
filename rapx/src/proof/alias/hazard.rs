//! Check local uses and caller obligations for reference views.

use super::access::{place_is_raw_access_to_any_origin, slice_parts, terminator_writes_origin};
use super::view_access;
use crate::analysis::dataflow::alias_tree::{AliasTree, local_callsites};
use crate::analysis::dataflow::call_summary::{VerifierCallSemantics, pointer_semantics};
use crate::analysis::dataflow::origin::resolve_mir_place_tree;
use crate::analysis::dataflow::pointer_effect::{HazardKind, raw_pointer_view_from_mir};
use crate::analysis::dataflow::{call_write, pointer_flow};
use crate::analysis::dataflow::{
    liveness::{
        first_slot_access, stable_input, statement_uses_any_local, terminator_uses_any_local,
    },
    origin::expand_origin_aliases,
    pointer_view::{transfer, transfer_call, view_derived_locals},
};
use crate::compat::MirTerminatorExt as _;
use crate::def_ids::type_ids;
use crate::proof::result::{CheckResult, UnknownReason};
use crate::util::def_use::{PlaceBaseKey, PlaceKey};
use crate::util::fn_info::is_externally_reachable;
use crate::util::mir_utils;
use crate::util::mir_utils::{
    blocks_reachable_after_call, operand_mir_place, operand_place, rvalue_any_place_matching,
};
use crate::vm::query_context::QueryContext;
use crate::vm::state::VmExecutor;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{BasicBlock, Local, Operand, Place, Rvalue, StatementKind, TerminatorKind};
use rustc_middle::ty::{TyCtxt, TyKind};
use safety_tags::spec::{
    Access, AccessEvent, AccessKind, Alias, AliasCondition, AliasConstraints, AliasFact,
};
use std::collections::HashSet;
use z3::ast::{Ast, Bool, Int};

/// Return the 0-based argument index for `origin` when it is a direct, whole
/// raw-pointer parameter (no field projections, no local-copy tracing).
fn param_index_of_origin(tcx: TyCtxt<'_>, caller: DefId, origin: &PlaceKey) -> Option<usize> {
    let PlaceBaseKey::Local(local) = origin.base else {
        return None;
    };
    if !origin.fields.is_empty() {
        return None;
    }
    let body = tcx.optimized_mir(caller);
    if local == 0 || local > body.arg_count {
        return None;
    }
    let ty = body.local_decls[Local::from_usize(local)].ty;
    matches!(ty.kind(), TyKind::RawPtr(..)).then_some(local - 1)
}

// ── Local hazard scanning ────────────────────────────────────────

pub(crate) struct ViewSite<'tcx> {
    pub(crate) caller: DefId,
    pub(crate) call_block: BasicBlock,
    pub(super) slice: Option<(&'tcx Operand<'tcx>, &'tcx Operand<'tcx>)>,
    statement: Option<usize>,
    pub(super) view: Local,
    pub(super) kind: HazardKind,
    strict_call_escape: bool,
    has_view_length: bool,
}

impl<'tcx> ViewSite<'tcx> {
    pub(crate) fn for_replay(tcx: TyCtxt<'tcx>, query: &QueryContext<'tcx>) -> Option<Self> {
        let body = tcx.optimized_mir(query.caller);
        let kind = if body.local_decls[query.destination?].ty.is_mutable_ptr() {
            HazardKind::UniqueView
        } else {
            HazardKind::SharedView
        };
        let site = Self::from_query(tcx, query, kind, query.args.get(1))?;
        site.slice.is_some().then_some(site)
    }

    pub(super) fn from_query(
        tcx: TyCtxt<'tcx>,
        query: &QueryContext<'tcx>,
        kind: HazardKind,
        length: Option<&Operand<'_>>,
    ) -> Option<Self> {
        let body = tcx.optimized_mir(query.caller);
        let slice = query
            .callee
            .filter(|_| query.stmt_index == body.basic_blocks[query.block].statements.len())
            .and_then(|_| slice_parts(tcx, body, query.block));
        Some(Self {
            slice,
            caller: query.caller,
            call_block: query.block,
            statement: query.callee.is_none().then_some(query.stmt_index),
            view: query.destination?,
            kind,
            strict_call_escape: false,
            has_view_length: length.and_then(operand_mir_place).is_some(),
        })
    }
}

enum TraceStart {
    Borrow(Access),
    Drop,
}

/// The initial operation and its later accesses belong to a
/// single symbolic state, so guards from distinct replays never get mixed.
pub(crate) struct AliasTrace {
    start: TraceStart,
    pub(super) facts: Vec<AliasFact<Bool>>,
    pub(super) events: Vec<AccessEvent<Bool>>,
    pub(super) incomplete: bool,
}

impl AliasTrace {
    pub(super) fn new(borrow: Access) -> Self {
        Self {
            start: TraceStart::Borrow(borrow),
            facts: Vec::new(),
            events: Vec::new(),
            incomplete: false,
        }
    }

    pub(super) fn record(&mut self, kind: AccessKind, guard: Bool) {
        self.events.push(AccessEvent {
            kind,
            guard,
            overlaps: Bool::from_bool(true),
        });
    }

    pub(crate) fn after_drop(kind: AccessKind) -> Self {
        Self {
            start: TraceStart::Drop,
            facts: Vec::new(),
            events: vec![AccessEvent {
                kind,
                guard: Bool::from_bool(true),
                overlaps: Bool::from_bool(true),
            }],
            incomplete: false,
        }
    }

    pub(crate) fn check(self, vm: &VmExecutor<'_>) -> CheckResult {
        let mut constraints = match self.start {
            TraceStart::Borrow(current) => Alias::check_accesses(current, self.facts, self.events),
            TraceStart::Drop => Alias::check_drop(self.events),
        };
        if self.incomplete {
            constraints.unknown = AliasCondition::Constant(true);
        }
        solve(vm, constraints)
    }
}

pub(super) fn solve(vm: &VmExecutor<'_>, constraints: AliasConstraints<Bool>) -> CheckResult {
    let violation = constraints.conflict.resolve(Bool::from_bool).simplify();
    let unknown = constraints.unknown.resolve(Bool::from_bool).simplify();
    if violation.as_bool() == Some(false) && unknown.as_bool() == Some(false) {
        return CheckResult::ProvedByRule;
    }
    let solver = z3::Solver::new();
    vm.assert_overlap_query(&solver);
    // A confirmed conflict wins over other accesses with missing evidence.
    if violation.as_bool() != Some(false) {
        solver.push();
        solver.assert(&violation);
        match crate::solver::check_linear_first(&solver) {
            z3::SatResult::Sat => {
                return crate::proof::query::incomplete_reason(vm)
                    .map_or(CheckResult::Failed, CheckResult::Unknown);
            }
            z3::SatResult::Unknown => {
                return CheckResult::Unknown(UnknownReason::from_solver(&solver));
            }
            z3::SatResult::Unsat => solver.pop(1).expect("pushed violation"),
        }
    }
    solver.assert(&unknown);
    if unknown.as_bool() != Some(false)
        && crate::solver::check_linear_first(&solver) != z3::SatResult::Unsat
    {
        return CheckResult::Unknown(UnknownReason::UnsupportedProperty);
    }
    CheckResult::ProvedBySmt
}

/// Only stable caller inputs refer to the same value at the checkpoint.
pub(super) fn access_guard(
    vm: &VmExecutor<'_>,
    body: &rustc_middle::mir::Body<'_>,
    path: &[BasicBlock],
) -> Bool {
    let bindings = std::cell::LazyCell::new(|| mir_utils::LocalBindings::collect(body));
    let conditions: Vec<_> = path
        .windows(2)
        .filter_map(|edge| {
            let TerminatorKind::SwitchInt { discr, targets } =
                &body.basic_blocks[edge[0]].rapx_terminator().kind
            else {
                return None;
            };
            let local = stable_input(body, &bindings, discr.place()?.as_local()?)?;
            if !body.local_decls[local].ty.is_bool() {
                return None;
            }
            let yes = targets.target_for_value(1) == edge[1];
            if yes == (targets.target_for_value(0) == edge[1]) {
                return None;
            }
            Some(vm.local_value(local)?.z3_term.eq(i64::from(yes)))
        })
        .collect();
    Bool::and(&conditions)
}

/// Collect independent accesses. Access compatibility is decided by Alias.
pub(super) fn explore<'tcx>(
    vm: &VmExecutor<'tcx>,
    site: ViewSite<'tcx>,
    origins: &[PlaceKey],
    tree: &AliasTree,
    view_size: Option<&Int>,
    suffixes: &[Vec<BasicBlock>],
) -> AliasTrace {
    let tcx = vm.tcx;
    let ViewSite {
        slice,
        caller,
        call_block,
        statement,
        view,
        kind,
        strict_call_escape,
        has_view_length,
    } = site;
    let body = tcx.optimized_mir(caller);
    let mut trace = AliasTrace::new(view_access(kind));
    let slice_range =
        slice.and_then(|(pointer, _)| super::access::ByteRange::new(tree, pointer, view_size?));
    let mut origins = origins.to_vec();
    expand_origin_aliases(tree, &mut origins);
    let extra = |term: &TerminatorKind<'tcx>| {
        if has_view_length
            && let TerminatorKind::Call { func, args, .. } = term
            && let Some((_, index)) =
                mir_utils::dep_callee_def_id(func).and_then(|id| raw_pointer_view_from_mir(tcx, id))
            && let Some(ptr) = args.get(index).and_then(|arg| operand_place(&arg.node))
        {
            is_ptr_from_ptr_add(tcx, caller, &ptr)
        } else {
            false
        }
    };
    origins.retain(|origin| origin.local() != Some(view));
    // Writes with a dynamic extent are recorded at their replayed view uses.
    let check_writes = slice.is_none();
    let read_overlap = |place: &Place<'tcx>| {
        if let Some(range) = &slice_range
            && let Some((pointer, rustc_middle::mir::ProjectionElem::Deref)) =
                place.as_ref().last_projection()
            && let Some(offset) = range
                .relative_offset(tree, pointer)
                .and_then(|n| i64::try_from(n).ok())
            && let Some(layout) = mir_utils::layout_of_ty(tcx, caller, place.ty(body, tcx).ty)
        {
            return Some(super::ranges_overlap(
                vm,
                &Int::from_i64(0),
                range.bytes,
                &Int::from_i64(offset),
                &Int::from_u64(layout.size.bytes()),
            ));
        }
        place_is_raw_access_to_any_origin(place, &origins, tree, &body.local_decls)
            .then(|| Bool::from_bool(true))
    };
    let vec_owners = find_as_ptr_receivers(tcx, caller, &origins, tree, true);

    let view_pointers = if check_writes
        && kind == HazardKind::UniqueView
        && !blocks_reachable_after_call(tcx, caller, call_block).contains(&call_block)
    {
        view_derived_locals(tcx, caller, body, view)
    } else {
        HashSet::new()
    };

    trace.incomplete = suffixes.is_empty();
    for path in suffixes {
        let guard = std::cell::LazyCell::new(|| {
            if strict_call_escape {
                Bool::from_bool(true)
            } else {
                access_guard(vm, body, path)
            }
        });
        let mut hazard_locals = HashSet::from([view]);
        // Only accesses followed by a use of this view are live.
        let mut live_end = trace.events.len();
        for (index, &block_index) in path.iter().enumerate() {
            if crate::limit::verify_budget_expired() {
                trace.incomplete = true;
                break;
            }
            let block = &body.basic_blocks[block_index];
            let seed = (block_index == call_block).then_some(statement).flatten();
            let from = if index == 0 {
                seed.map_or(0, |i| i + 1)
            } else {
                0
            };
            for (stmt_index, statement) in block.statements.iter().enumerate().skip(from) {
                if statement_uses_any_local(statement, |l| hazard_locals.contains(&l)) {
                    live_end = trace.events.len();
                }
                transfer(body, &statement.kind, &mut hazard_locals);
                if hazard_locals.is_empty() {
                    trace.events.truncate(live_end);
                }
                if seed == Some(stmt_index) {
                    hazard_locals.insert(view);
                    continue;
                }
                if let StatementKind::Assign(assign) = &statement.kind {
                    let (target, rvalue) = assign.as_ref();
                    if hazard_locals.is_empty() || hazard_locals.contains(&target.local) {
                        continue;
                    }
                    if check_writes
                        && place_is_raw_access_to_any_origin(
                            target,
                            &origins,
                            tree,
                            &body.local_decls,
                        )
                    {
                        trace.record(AccessKind::Write, (*guard).clone());
                    }
                    if !matches!(rvalue, Rvalue::Ref(..) | Rvalue::RawPtr(..))
                        && !mir_utils::rvalue_source_place(rvalue).is_some_and(|place| {
                            hazard_locals.contains(&place.local)
                                || view_pointers.contains(&place.local)
                        })
                    {
                        rvalue_any_place_matching(rvalue, &mut |place| {
                            if let Some(overlap) = read_overlap(place) {
                                trace.events.push(AccessEvent {
                                    kind: AccessKind::Read,
                                    guard: (*guard).clone(),
                                    overlaps: overlap,
                                });
                            }
                            false // Visit every aggregate operand.
                        });
                    }
                }
            }

            if !hazard_locals.is_empty() {
                let term = &block.rapx_terminator().kind;
                if terminator_uses_any_local(term, |l| hazard_locals.contains(&l)) {
                    live_end = trace.events.len();
                }
                if check_writes
                    && terminator_writes_origin(tcx, caller, term, &origins, tree, &view_pointers)
                {
                    trace.record(AccessKind::Write, (*guard).clone());
                }
                if !vec_owners.is_empty()
                    && terminator_invalidates_vec_owner(tcx, caller, term, &vec_owners, tree)
                {
                    trace.record(AccessKind::Invalidate, (*guard).clone());
                }
                if strict_call_escape
                    && block_index != call_block
                    && !terminator_is_benign_origin_use(tcx, term)
                    && origins
                        .iter()
                        .any(|origin| terminator_uses_origin(term, origin, tree))
                {
                    trace.record(AccessKind::Escape, (*guard).clone());
                }
            }
            if let Some(&next) = path.get(index + 1) {
                let term = &block.rapx_terminator().kind;
                transfer_call(
                    tcx,
                    body,
                    term,
                    next,
                    &mut hazard_locals,
                    (block_index == call_block && statement.is_none()) || extra(term),
                );
                if hazard_locals.is_empty() {
                    trace.events.truncate(live_end);
                }
            }
        }
        trace.events.truncate(live_end);
    }
    trace
}

/// Does this continuation read the current binding before it is replaced?
pub(super) fn reads_binding(
    body: &rustc_middle::mir::Body<'_>,
    path: &[BasicBlock],
    local: Local,
    from: usize,
) -> bool {
    matches!(
        first_slot_access(body, local, path.iter().copied().enumerate(), from),
        Some((_, _, AccessKind::Read))
    )
}

/// A sufficient, conservative reborrow witness. The pointer must be
/// derived through stable MIR definitions and the parent must remain
/// unused on every continuation. Later use after the child dies would
/// also be legal but requires a more precise lifetime proof.
pub(super) fn inactive_parent_reborrow<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    suffixes: &[Vec<BasicBlock>],
    statement: Option<usize>,
    parent: Local,
    pointer: Local,
) -> bool {
    let body = tcx.optimized_mir(caller);
    !suffixes.is_empty()
        && suffixes
            .iter()
            .all(|path| !reads_binding(body, path, parent, statement.map_or(0, |i| i + 1)))
        && view_derived_locals(tcx, caller, body, parent).contains(&pointer)
}

fn terminator_uses_origin<'tcx>(
    terminator: &TerminatorKind<'tcx>,
    origin: &PlaceKey,
    tree: &AliasTree,
) -> bool {
    let TerminatorKind::Call { args, .. } = terminator else {
        return false;
    };
    args.iter().any(|arg| {
        let Some(place) = operand_mir_place(&arg.node) else {
            return false;
        };
        resolve_mir_place_tree(tree, place).overlaps(origin)
    })
}

fn terminator_is_benign_origin_use<'tcx>(
    tcx: TyCtxt<'tcx>,
    terminator: &TerminatorKind<'tcx>,
) -> bool {
    let TerminatorKind::Call { func, .. } = terminator else {
        return true;
    };
    pointer_semantics::is_benign_origin_use(tcx, mir_utils::dep_callee_def_id(func))
}

fn terminator_invalidates_vec_owner<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    terminator: &TerminatorKind<'tcx>,
    owners: &[PlaceKey],
    tree: &AliasTree,
) -> bool {
    let TerminatorKind::Call { func, args, .. } = terminator else {
        return false;
    };
    let writes =
        call_write::callsite_write_args(&VerifierCallSemantics::Dependencies, tcx, caller, func);
    args.iter().enumerate().any(|(index, arg)| {
        if !writes.as_ref().is_none_or(|writes| writes.contains(&index)) {
            return false;
        }
        let Some(place) = operand_mir_place(&arg.node) else {
            return false;
        };
        let ty = place.ty(tcx.optimized_mir(caller), tcx).ty;
        let TyKind::Ref(_, inner, rustc_middle::mir::Mutability::Mut) = ty.kind() else {
            return false;
        };
        if !inner
            .ty_adt_def()
            .is_some_and(|adt| type_ids::is_std_vec(adt.did()))
        {
            return false;
        }
        let arg = resolve_mir_place_tree(tree, place);
        owners
            .iter()
            .any(|owner| arg.overlaps(owner) || owner.overlaps(&arg))
    })
}

fn find_as_ptr_receivers(
    tcx: TyCtxt<'_>,
    caller: DefId,
    origins: &[PlaceKey],
    tree: &AliasTree,
    check_alias_dest: bool,
) -> Vec<PlaceKey> {
    let body = tcx.optimized_mir(caller);
    let mut result = Vec::new();
    for block in body.basic_blocks.iter() {
        let terminator = &block.rapx_terminator();
        let TerminatorKind::Call {
            func,
            args,
            destination,
            ..
        } = &terminator.kind
        else {
            continue;
        };
        if !pointer_flow::return_traces_first_arg(tcx, mir_utils::dep_callee_def_id(func)) {
            continue;
        }
        let destination_key = PlaceKey {
            base: PlaceBaseKey::Local(destination.local.as_usize()),
            fields: Vec::new(),
        };
        let dest_overlaps = || {
            origins
                .iter()
                .any(|origin| destination_key.overlaps(origin))
                || (check_alias_dest
                    && tree.tag_of(destination.local).is_some_and(|_| {
                        let (root, fields) = tree.resolve_local_to_root(destination.local);
                        let alias = PlaceKey::from_origin(root, fields);
                        origins.iter().any(|o| alias.overlaps(o))
                    }))
        };
        if !dest_overlaps() {
            continue;
        }
        let Some(receiver) = args.first() else {
            continue;
        };
        let Some(place) = operand_mir_place(&receiver.node) else {
            continue;
        };
        let resolved = resolve_mir_place_tree(tree, place);
        if !result.contains(&resolved) {
            result.push(resolved);
        }
    }
    result
}

fn is_ptr_from_ptr_add(tcx: TyCtxt<'_>, caller: DefId, ptr_place: &PlaceKey) -> bool {
    let body = tcx.optimized_mir(caller);
    for (_bb, data) in body.basic_blocks.iter_enumerated() {
        if let TerminatorKind::Call {
            func, destination, ..
        } = &data.rapx_terminator().kind
        {
            let ptr_key = PlaceKey::from_mir_place(destination);
            if ptr_key != *ptr_place {
                continue;
            }
            return mir_utils::dep_callee_def_id(func).and_then(|callee| {
                crate::analysis::dataflow::pointer_offset::pointer_offset_direction(tcx, callee)
            }) == Some(
                crate::analysis::dataflow::pointer_offset::PointerOffsetDirection::Forward,
            );
        }
    }
    false
}

// ── Cross-crate callsite analysis ────────────────────────────────

pub(super) fn private_fn_callsite_delegation(
    vm: &VmExecutor<'_>,
    caller: DefId,
    origin: &PlaceKey,
    kind: HazardKind,
) -> Option<CheckResult> {
    let tcx = vm.tcx;
    let mut unknown = None;
    let param_index = param_index_of_origin(tcx, caller, origin)?;
    if is_externally_reachable(tcx, caller) {
        return None;
    }
    for (caller, block) in local_callsites(tcx, caller) {
        let term = tcx.optimized_mir(caller).basic_blocks[block].rapx_terminator();
        let TerminatorKind::Call {
            args,
            destination,
            target: Some(start),
            ..
        } = &term.kind
        else {
            continue;
        };
        let Some(arg) = args.get(param_index) else {
            continue;
        };
        let tree = AliasTree::build(tcx, caller);
        let mut origins = callsite_arg_origins(&tree, &arg.node);
        if origins.is_empty() {
            continue;
        }
        let extra = find_as_ptr_receivers(tcx, caller, &origins, &tree, false);
        for place in extra {
            if !origins.contains(&place) {
                origins.push(place);
            }
        }
        let view = ViewSite {
            slice: None,
            caller,
            call_block: block,
            statement: None,
            view: destination.local,
            kind,
            strict_call_escape: true,
            has_view_length: false,
        };
        // This call belongs to a different function from the current goal.
        use crate::analysis::path::graph::{PathEnumerator, PathGraph};
        let mut graph = PathGraph::new(tcx, caller);
        graph.find_scc();
        let paths =
            PathEnumerator::new(&graph, true).enumerate_paths_from(start.as_usize(), 0, |_| false);
        let suffixes: Vec<Vec<_>> = paths
            .iter()
            .map(|path| path.iter().copied().map(BasicBlock::from_usize).collect())
            .collect();
        let mut trace = explore(vm, view, &origins, &tree, None, &suffixes);
        trace.incomplete |= paths.is_truncated() || paths.is_loop_bounded();
        match trace.check(vm) {
            result @ CheckResult::Failed => {
                crate::rap_debug!(
                    "call site `{}` conflicts with the returned view",
                    tcx.def_path_str(caller)
                );
                return Some(result);
            }
            result @ CheckResult::Unknown(_) => unknown = Some(result),
            _ => {}
        }
    }
    unknown
}

fn callsite_arg_origins(tree: &AliasTree, arg: &Operand<'_>) -> Vec<PlaceKey> {
    let Some(place) = (match arg {
        Operand::Copy(place) | Operand::Move(place) => Some(PlaceKey::from_mir_place(place)),
        _ => None,
    }) else {
        return Vec::new();
    };
    let mut origins = vec![place.clone()];
    if let Some(local) = place.local()
        && tree.tag_of(local).is_some()
    {
        let (root, fields) = tree.resolve_local_to_root(local);
        let alias = PlaceKey::from_origin(root, fields);
        if !origins.contains(&alias) {
            origins.push(alias);
        }
    }
    origins
}
