//! Prove invariants by concrete replay or by induction over loop cursors.

use crate::contract::MirBase as _;
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{
        BasicBlock, Body, Local, Operand, ProjectionElem, Rvalue, START_BLOCK, StatementKind,
        TerminatorKind,
    },
    ty::{Mutability, Ty, TyCtxt},
};
use z3::{SatResult, Solver, ast::Int};

use crate::analysis::dataflow::mir_effects::{
    InitializedWriteLocation, call_preserves_storage_on_return, initialized_write_location,
    owned_vec_iterator_call,
};
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::compat::{FxHashMap, FxHashSet, MirTerminatorExt as _};
use crate::contract::{
    ContractExpr, Property, PropertyArg, PropertyKind,
    loop_annotations::{LoopAnnotationKind, LoopAnnotations},
};
use crate::proof::{cache::PropertyCache, replay::ProofGoal};
use crate::util::mir_utils::eval_array_len;
use crate::vm::{
    CursorStorage, RelevantItem, VmExecutor, outcome::ExecutionStatus, session::CleanupPolicy,
    state::VmValue,
};

use super::cursors::{CursorLoop, numeric_struct_fields};
use super::index_cursor::{RangeCursor, ScalarCursor};
use super::{
    CheckResult, DirectExitFrame, LoopProofStatus, LoopProofStatuses, LoopProofTarget, LoopRegion,
    LoopVerifier, check_contract_state, index_fact, loop_proof_predicate,
};

use super::super::{
    CursorExits, buffer_element, cursor_exit_candidates, exit_candidates, exit_goals,
    maybe_uninit_scalar,
};

enum InductionCursor {
    Slice(CursorLoop),
    Scalar(ScalarCursor),
    Range(RangeCursor),
}

impl InductionCursor {
    fn blocks(&self) -> &FxHashSet<usize> {
        match self {
            Self::Slice(cursor) => &cursor.blocks,
            Self::Scalar(cursor) => &cursor.blocks,
            Self::Range(cursor) => &cursor.blocks,
        }
    }

    fn generalize<'tcx>(
        &self,
        state: &mut VmExecutor<'tcx>,
        body: &Body<'tcx>,
        tcx: TyCtxt<'tcx>,
    ) -> Option<InductionStorage> {
        match self {
            Self::Slice(entry) => {
                for &local in &entry.locals {
                    let ty = body.local_decls[local].ty;
                    let term = state.fresh_integer_input("loop_local", ty);
                    state.write_local_path(local, Vec::new(), VmValue::new(term, ty));
                    if let Some(fields) = numeric_struct_fields(tcx, ty) {
                        for (index, field) in fields.into_iter().enumerate() {
                            state.havoc_loop_value(local, &[index], field);
                        }
                    }
                }
                Some(InductionStorage::Slice(
                    state.generalize_slice_cursor(&entry.cursor)?,
                ))
            }
            Self::Scalar(entry) => {
                for &local in &entry.locals {
                    let ty = body.local_decls[local].ty;
                    state.havoc_loop_value(local, &[], ty);
                }
                Some(InductionStorage::Scalar)
            }
            Self::Range(entry) => {
                for &local in &entry.locals {
                    let ty = body.local_decls[local].ty;
                    state.havoc_loop_value(local, &[], ty);
                }
                let end = state.field_value(entry.iterator, &[1])?.z3_term.clone();
                state.havoc_loop_value(entry.iterator, &[0], tcx.types.usize);
                Some(InductionStorage::Range(end))
            }
        }
    }

    fn preserves<'tcx>(&self, state: &VmExecutor<'tcx>, storage: &InductionStorage) -> bool {
        match (self, storage) {
            (Self::Slice(entry), InductionStorage::Slice(storage)) => {
                state.preserves_slice_cursor(&entry.cursor, storage)
            }
            (Self::Range(entry), InductionStorage::Range(end)) => state
                .field_value(entry.iterator, &[1])
                .is_some_and(|current| state.path_implies(&current.z3_term.eq(end))),
            (Self::Scalar(_), InductionStorage::Scalar) => true,
            _ => false,
        }
    }
}

#[derive(Clone)]
enum InductionStorage {
    Slice(CursorStorage),
    Scalar,
    Range(Int),
}

// Quantified index hypotheses are needed for induction and exit obligations.
// Exploring branches without them conservatively visits more paths and keeps
// iterator inlining independent of quantified array predicates.
fn proof_state<'a, 'tcx>(
    state: &'a VmExecutor<'tcx>,
    hypotheses: &[z3::ast::Bool],
) -> std::borrow::Cow<'a, VmExecutor<'tcx>> {
    let mut checked = std::borrow::Cow::Borrowed(state);
    for hypothesis in hypotheses {
        checked.to_mut().push_path_constraint(hypothesis.clone());
    }
    checked
}

struct ExitProof<'tcx> {
    candidates: Vec<Property<'tcx>>,
    summary: CursorExits,
    direct_frame: Option<DirectExitFrame>,
    strict_writes: FxHashSet<BasicBlock>,
}

enum WriteWitness<'tcx> {
    ReturnedRef(Local),
    InputPointer(VmValue<'tcx>),
}

/// The pre-call prefix and write location needed by the `Init` induction step.
/// Call execution and its memory effects remain in the ordinary VM.
struct PendingInitWrite<'tcx> {
    witness: WriteWitness<'tcx>,
    prefixes: Vec<(Local, Ty<'tcx>, Int)>,
}

impl<'tcx> PendingInitWrite<'tcx> {
    fn capture(
        tcx: TyCtxt<'tcx>,
        caller: DefId,
        body: &Body<'tcx>,
        term: &TerminatorKind<'tcx>,
        state: &VmExecutor<'tcx>,
        init_buffers: &FxHashSet<(Local, Ty<'tcx>)>,
    ) -> Option<Self> {
        let TerminatorKind::Call {
            func,
            args,
            destination,
            ..
        } = term
        else {
            return None;
        };
        let witness = match initialized_write_location(tcx, caller, body, func, args)? {
            InitializedWriteLocation::ReturnedRef => {
                WriteWitness::ReturnedRef(destination.as_local()?)
            }
            InitializedWriteLocation::PointerArg(index) => {
                let local = args.get(index)?.node.place()?.as_local()?;
                WriteWitness::InputPointer(state.local_value(local)?.clone())
            }
        };
        let prefixes = init_buffers
            .iter()
            .filter_map(|&(buffer, element)| {
                state
                    .loop_prefix_snapshot(buffer, element)
                    .map(|prefix| (buffer, element, prefix))
            })
            .collect();
        Some(Self { witness, prefixes })
    }

    /// A direct MaybeUninit assignment is a completed initialized write only
    /// when the ordinary VM has established initialization of its source.
    fn capture_assignment(
        tcx: TyCtxt<'tcx>,
        body: &Body<'tcx>,
        block: BasicBlock,
        state: &mut VmExecutor<'tcx>,
        init_buffers: &FxHashSet<(Local, Ty<'tcx>)>,
    ) -> Option<Self> {
        let data = &body.basic_blocks[block];
        if !matches!(data.rapx_terminator().kind, TerminatorKind::Goto { .. }) {
            return None;
        }
        let mut stores = data
            .statements
            .iter()
            .enumerate()
            .filter_map(|(index, statement)| {
                let StatementKind::Assign(assign) = &statement.kind else {
                    return None;
                };
                let (place, value) = &**assign;
                (!place.projection.is_empty()).then_some((index, place, value))
            });
        let (store_index, place, value) = stores.next()?;
        if stores.next().is_some() {
            return None;
        }
        let element = maybe_uninit_scalar(place.ty(&body.local_decls, tcx).ty)?;
        let Rvalue::Use(Operand::Copy(source) | Operand::Move(source), ..) = value else {
            return None;
        };
        let source = source.as_local()?;
        if maybe_uninit_scalar(body.local_decls[source].ty) != Some(element) {
            return None;
        }
        let mut dependencies: FxHashSet<_> = [source, place.local].into_iter().collect();
        for projection in place.projection {
            if let ProjectionElem::Index(local) = projection {
                dependencies.insert(local);
            }
        }
        if data.statements[..store_index]
            .iter()
            .any(|statement| match &statement.kind {
                StatementKind::Assign(assign) => assign
                    .0
                    .as_local()
                    .is_some_and(|local| dependencies.contains(&local)),
                StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                    dependencies.contains(local)
                }
                _ => false,
            })
        {
            return None;
        }
        let id = state
            .address_of_place(&source.into())?
            .provenance_alloc_id()?;
        let facts = &state.content(id).facts;
        if !facts.init || facts.may_be_uninit || facts.inner_uninit {
            return None;
        }
        let prefixes: Vec<_> = init_buffers
            .iter()
            .filter(|(_, ty)| *ty == element)
            .filter_map(|&(buffer, _)| {
                state
                    .loop_prefix_snapshot(buffer, element)
                    .map(|prefix| (buffer, element, prefix))
            })
            .collect();
        if prefixes.is_empty() {
            return None;
        }
        let mut written = state.address_of_place(place)?;
        written.ty = Ty::new_ptr(tcx, element, Mutability::Mut);
        Some(Self {
            witness: WriteWitness::InputPointer(written),
            prefixes,
        })
    }

    fn apply(&self, state: &mut VmExecutor<'tcx>) -> Vec<Local> {
        if state.execution_status() != ExecutionStatus::Complete {
            return Vec::new();
        }
        let written = match &self.witness {
            WriteWitness::ReturnedRef(local) => state.local_value(*local).cloned(),
            WriteWitness::InputPointer(value) => Some(value.clone()),
        };
        let Some(written) = written else {
            return Vec::new();
        };
        let mut advanced = Vec::new();
        for (buffer, element, prefix) in &self.prefixes {
            if state.advance_loop_initialized_prefix_at(*buffer, &written, *element, prefix) {
                advanced.push(*buffer);
            }
        }
        advanced
    }
}

impl<'tcx> LoopVerifier<'_, 'tcx> {
    /// Replay scalar entry prefixes only when normal calls have checked
    /// effects. In particular, VM drop replay does not execute arbitrary
    /// destructors. Owned Vec iteration changes only the cursor and its item.
    pub(super) fn numeric_entry_items(&self, path: &[usize]) -> Option<Vec<RelevantItem<'tcx>>> {
        let body = self.graph.cfg.body();
        let tcx = self.graph.tcx();
        for &index in path.split_last()?.1 {
            let term = body.basic_blocks[BasicBlock::from_usize(index)].rapx_terminator();
            let TerminatorKind::Call { func, args, .. } = &term.kind else {
                continue;
            };
            if call_preserves_storage_on_return(tcx, self.graph.def_id(), func) {
                continue;
            }
            if owned_vec_iterator_call(tcx, body, func, args).is_none() {
                log::debug!("cannot replay numeric entry call with unchecked effects: {func:?}");
                return None;
            }
        }
        self.entry_items(path)
    }

    /// Replay entries and backedges, lifting each supported symbolic cursor at its entry.
    pub(super) fn prove_reachable_loop_invariants(
        &mut self,
        annotations: &LoopAnnotations<'tcx>,
        export_cursor_exits: bool,
    ) -> Option<LoopProofStatuses> {
        self.prove_reachable_invariants(annotations, true, export_cursor_exits)
            .or_else(|| self.prove_reachable_invariants(annotations, false, false))
    }

    /// Prove numerical obligations of a mixed contract with the cursor proof.
    /// The remaining obligations still determine the full loop's status.
    pub(super) fn prove_numeric_cursor_obligations(&mut self, annotations: &LoopAnnotations<'tcx>) {
        let mut headers: Vec<_> = annotations.keys().copied().collect();
        headers.sort_unstable();
        for header in headers {
            if self.cache.budget.expired() {
                return;
            }
            let clauses = &annotations[&header];
            if clauses
                .iter()
                .any(|clause| clause.site.name != LoopAnnotationKind::Invariant)
            {
                continue;
            }
            let pending: FxHashSet<_> = self
                .results
                .iter()
                .filter(|result| result.checkpoint.block == header && !result.result.is_proved())
                .map(|result| result.property.clone())
                .collect();
            if !pending
                .iter()
                .any(|fact| fact.kind() != Some(PropertyKind::ValidNum))
            {
                continue;
            }
            let selected: Vec<_> = clauses
                .iter()
                .cloned()
                .filter_map(|mut clause| {
                    clause.properties.retain(|fact| {
                        fact.kind() == Some(PropertyKind::ValidNum) && pending.contains(fact)
                    });
                    (!clause.properties.is_empty()).then_some(clause)
                })
                .collect();
            if selected.is_empty() {
                continue;
            }
            let original_count = self.results.len();
            let selected = [(header, selected)].into_iter().collect();
            self.prove_reachable_invariants(&selected, true, false);
            let mut proved = self.results.split_off(original_count);
            proved.retain(|result| result.result.is_proved());
            self.results.retain(|result| {
                result.checkpoint.block != header
                    || !proved.iter().any(|proof| proof.property == result.property)
            });
            self.results.extend(proved);
        }
    }

    fn prove_reachable_invariants(
        &mut self,
        annotations: &LoopAnnotations<'tcx>,
        inductive: bool,
        export_cursor_exits: bool,
    ) -> Option<LoopProofStatuses> {
        let body = self.graph.cfg.body();
        let mut obligations = FxHashMap::default();
        let mut relevant = FxHashSet::default();
        let mut arrays = FxHashSet::default();
        let mut has_index_fact = false;
        for (&header, clauses) in annotations {
            let mut facts = Vec::new();
            for clause in clauses {
                if clause.site.name == LoopAnnotationKind::Exit {
                    continue;
                }
                if clause.site.name != LoopAnnotationKind::Invariant {
                    return None;
                }
                for fact in &clause.properties {
                    if index_fact(fact) {
                        has_index_fact = true;
                        let PropertyArg::Expr(ContractExpr::Place(array)) = fact.args().first()?
                        else {
                            return None;
                        };
                        let local = array.base.to_local();
                        let ty = body.local_decls[local].ty.peel_refs();
                        let rustc_middle::ty::TyKind::Array(_, length) = ty.kind_ref() else {
                            return None;
                        };
                        if let Some(length) = eval_array_len(self.graph.tcx(), length) {
                            if length <= self.path_limit as u64 {
                                arrays.insert(local);
                            } else if !inductive {
                                return None;
                            }
                        } else if !inductive {
                            return None;
                        }
                    } else if !matches!(
                        fact.kind(),
                        Some(PropertyKind::ValidNum | PropertyKind::Init)
                    ) {
                        return None;
                    }
                    facts.push(fact);
                }
            }
            obligations.insert(header, facts);
            let mut pending = vec![header];
            let predecessors = body.basic_blocks.predecessors();
            while let Some(block) = pending.pop() {
                if relevant.insert(block) {
                    pending.extend(predecessors[block].iter().copied());
                }
            }
        }
        let init_buffers: FxHashSet<_> = obligations
            .values()
            .flat_map(|facts| facts.iter())
            .filter_map(|fact| {
                let [
                    PropertyArg::Expr(ContractExpr::Place(place)),
                    PropertyArg::Ty(element),
                    _,
                ] = fact.args()
                else {
                    return None;
                };
                let buffer = place.base.to_local();
                (fact.kind() == Some(PropertyKind::Init)
                    && place.projections.is_empty()
                    && buffer_element(body, buffer) == Some(*element))
                .then_some((buffer, *element))
            })
            .collect();
        let cursors = if inductive {
            let mut cursors = FxHashMap::default();
            let mut slice_headers = Vec::new();
            for (&header, facts) in &obligations {
                if let Some(scalar) = self.scalar_cursor(header, facts) {
                    cursors.insert(header, InductionCursor::Scalar(scalar));
                } else if let Some(range) = self.range_cursor(header, facts) {
                    cursors.insert(header, InductionCursor::Range(range));
                } else {
                    slice_headers.push(header);
                }
            }
            if !slice_headers.is_empty() {
                cursors.extend(
                    self.slice_cursor_loops(slice_headers.into_iter())?
                        .into_iter()
                        .map(|(header, cursor)| (header, InductionCursor::Slice(cursor))),
                );
            }
            cursors
        } else if has_index_fact {
            FxHashMap::default()
        } else {
            return None;
        };
        let mut exit_proofs = FxHashMap::default();
        for (&header, cursor) in &cursors {
            // Only collapse outer loops. Their exact replay already visits each
            // possible nested exit with the enclosing loop's abstract state.
            if cursors.iter().any(|(&outer, entry)| {
                outer != header && entry.blocks().contains(&header.as_usize())
            }) {
                continue;
            }
            let (candidates, frame) = match cursor {
                InductionCursor::Slice(cursor) if export_cursor_exits => (
                    cursor_exit_candidates(&annotations[&header]),
                    cursor
                        .exit_havoc(body)
                        .map(|havoc| (havoc, None, FxHashSet::default())),
                ),
                InductionCursor::Slice(cursor) => {
                    let frame = cursor
                        .initialized_exit_frame(self.graph, header, &obligations[&header])
                        .filter(|_| {
                            LoopRegion::new(self.graph, header)
                                .and_then(|region| region.direct_exits(self.graph))
                                .is_some()
                        });
                    (
                        exit_candidates(&annotations[&header], self.graph),
                        frame.map(|(frame, writes)| (frame.havoc.clone(), Some(frame), writes)),
                    )
                }
                InductionCursor::Scalar(_) | InductionCursor::Range(_) => {
                    let frame = match cursor {
                        InductionCursor::Scalar(cursor) => cursor.exit_frame(body),
                        InductionCursor::Range(cursor) => cursor.exit_frame(body),
                        _ => unreachable!(),
                    };
                    let complete_region = LoopRegion::new(self.graph, header)
                        .and_then(|region| region.direct_exits(self.graph));
                    if complete_region.is_none() {
                        continue;
                    }
                    (
                        exit_candidates(&annotations[&header], self.graph),
                        frame.map(|frame| (frame.havoc.clone(), Some(frame), FxHashSet::default())),
                    )
                }
            };
            if !candidates.is_empty()
                && let Some((havoc, direct_frame, strict_writes)) = frame
            {
                exit_proofs.insert(
                    header,
                    ExitProof {
                        candidates,
                        summary: CursorExits {
                            havoc,
                            facts: FxHashMap::default(),
                        },
                        direct_frame,
                        strict_writes,
                    },
                );
            }
        }
        let initial = self.cache.states_for(ProofGoal {
            items: Vec::new(),
            entry_facts: self.entry_facts.clone(),
        });
        let mut pending = Vec::new();
        for (state, _) in initial.iter() {
            let mut state = state.clone();
            for fact in &self.entry_init {
                if !state.assume_loop_initialized_prefix(fact) {
                    return None;
                }
            }
            for &local in &arrays {
                if (1..=body.arg_count).contains(&local.as_usize()) {
                    state.materialize_index_array_parameter(local);
                }
            }
            pending.push((
                START_BLOCK,
                state,
                Vec::<(BasicBlock, InductionStorage)>::new(),
                Vec::new(),
                false,
            ));
        }
        if pending.is_empty() {
            return None;
        }

        let mut counts = FxHashMap::<BasicBlock, usize>::default();
        while let Some((block, mut state, mut active, mut hypotheses, mut generalized)) =
            pending.pop()
        {
            if self.cache.budget.expired() || state.execution_status() != ExecutionStatus::Complete
            {
                return None;
            }
            let solver = Solver::new();
            state.assert_path_constraints(&solver);
            match crate::solver::check(&solver) {
                SatResult::Unsat => continue,
                SatResult::Unknown => return None,
                SatResult::Sat => {}
            }
            drop(solver);
            let count = counts.entry(block).or_default();
            *count += 1;
            if *count > self.path_limit {
                return None;
            }
            if let Some(facts) = obligations.get(&block) {
                let checked = proof_state(&state, &hypotheses);
                let cache = PropertyCache::default();
                cache.reachability.set(Some(SatResult::Sat));
                for fact in facts {
                    let result =
                        check_contract_state(None, &checked, &cache, fact, generalized, false);
                    if result == CheckResult::Failed && !generalized && !self.cache.budget.expired()
                    {
                        let target = LoopProofTarget {
                            def_id: self.graph.def_id(),
                            header: block,
                        };
                        self.record(
                            &target,
                            "reachable states",
                            "reachable loop header".into(),
                            fact,
                            result,
                        );
                        let mut statuses = LoopProofStatuses::default();
                        statuses.insert(
                            block,
                            LoopProofStatus {
                                refuted: true,
                                ..LoopProofStatus::default()
                            },
                        );
                        return Some(statuses);
                    }
                    if !result.is_proved() {
                        if inductive {
                            log::debug!(
                                "cursor predicate {:?} failed at {block:?}: {result:?}",
                                fact.kind()
                            );
                        }
                        return None;
                    }
                }
            }

            if let Some(entry) = cursors.get(&block) {
                if let Some((_, storage)) = active.iter().find(|(header, _)| *header == block) {
                    if !entry.preserves(&state, storage) {
                        log::debug!("cursor shape was not preserved at {block:?}");
                        return None;
                    }
                    continue;
                }
                let storage = entry.generalize(&mut state, body, self.graph.tcx())?;
                let (initialized, predicates) = obligations
                    .get(&block)?
                    .iter()
                    .partition::<Vec<_>, _>(|fact| fact.kind() == Some(PropertyKind::Init));
                for fact in predicates {
                    let condition = loop_proof_predicate(None, &state, fact)?;
                    if index_fact(fact) {
                        hypotheses.push(condition);
                    } else {
                        state.push_path_constraint(condition);
                    }
                }
                for fact in initialized {
                    if !state.assume_loop_initialized_prefix(fact) {
                        return None;
                    }
                }
                active.push((block, storage));
                generalized = true;
            }

            let term = body.basic_blocks[block].rapx_terminator();
            for next in term.successors() {
                let export = active.iter().find_map(|(header, _)| {
                    (!cursors[header].blocks().contains(&next.as_usize())
                        && exit_proofs.contains_key(header))
                    .then_some(*header)
                });
                let replay = relevant.contains(&next);
                if !replay && export.is_none() {
                    continue;
                }
                // Cursor bodies already have a checked write footprint. A prefix
                // reaching one must independently justify all call effects.
                let edge = [block.as_usize(), next.as_usize()];
                let items = if cursors
                    .values()
                    .any(|cursor| cursor.blocks().contains(&edge[0]))
                {
                    self.entry_items(&edge)
                } else {
                    self.numeric_entry_items(&edge)
                };
                let Some(items) = items else {
                    if replay {
                        return None;
                    }
                    exit_proofs.remove(&export?);
                    continue;
                };
                let pending_write = PendingInitWrite::capture(
                    self.graph.tcx(),
                    self.graph.def_id(),
                    body,
                    &term.kind,
                    &state,
                    &init_buffers,
                )
                .or_else(|| {
                    PendingInitWrite::capture_assignment(
                        self.graph.tcx(),
                        body,
                        block,
                        &mut state,
                        &init_buffers,
                    )
                });
                let mut edge_state = state.clone();
                if let Some(InductionCursor::Slice(cursor)) = cursors.get(&block)
                    && cursor.cursor.custom_wrapper
                {
                    edge_state.set_extra_inline_depth(cursor.cursor.checked_call_depth());
                }
                let mut states = VmExecutor::execute_items_with_budget(
                    vec![edge_state],
                    &items,
                    CleanupPolicy::NormalOnly,
                    Some(self.cache.budget),
                )
                .into_states();
                for state in &mut states {
                    state.set_extra_inline_depth(0);
                }
                if let Some(InductionCursor::Slice(cursor)) = cursors.get(&block)
                    && cursor.cursor.custom_wrapper
                {
                    let TerminatorKind::Call { destination, .. } = &term.kind else {
                        return None;
                    };
                    if states.is_empty()
                        || states.iter().any(|after| {
                            after.execution_status() != ExecutionStatus::Complete
                                || !state.preserves_slice_next_transition(
                                    after,
                                    &cursor.cursor,
                                    destination.local,
                                )
                        })
                    {
                        return None;
                    }
                }
                let strict_headers: Vec<_> = exit_proofs
                    .iter()
                    .filter_map(|(&header, proof)| {
                        if !proof.strict_writes.contains(&block) {
                            return None;
                        }
                        Some((header, proof.direct_frame.as_ref()?.buffers.clone()))
                    })
                    .collect();
                let mut strict_failed = FxHashSet::default();
                if let Some(pending_write) = pending_write {
                    for state in &mut states {
                        let advanced = pending_write.apply(state);
                        for (header, buffers) in &strict_headers {
                            if !buffers.iter().any(|buffer| advanced.contains(buffer)) {
                                strict_failed.insert(*header);
                            }
                        }
                    }
                } else if !states.is_empty() {
                    strict_failed.extend(strict_headers.iter().map(|(header, _)| *header));
                }
                for header in strict_failed {
                    exit_proofs.remove(&header);
                }
                // Empty outcomes establish coverage only when the selected
                // switch outcome was pruned by a known discriminant.
                if states.is_empty() && !matches!(term.kind, TerminatorKind::SwitchInt { .. }) {
                    if replay {
                        return None;
                    }
                    exit_proofs.remove(&export?);
                    continue;
                }
                if let Some(header) = export
                    && !states.is_empty()
                    && let Some(proof) = exit_proofs.get_mut(&header)
                {
                    let facts = proof
                        .summary
                        .facts
                        .entry(next.as_usize())
                        .or_insert_with(|| (0..proof.candidates.len()).collect());
                    for state in &states {
                        let checked = proof_state(state, &hypotheses);
                        let cache = PropertyCache::default();
                        facts.retain(|&index| {
                            state.execution_status() == ExecutionStatus::Complete
                                && check_contract_state(
                                    None,
                                    &checked,
                                    &cache,
                                    &proof.candidates[index],
                                    true,
                                    false,
                                )
                                .is_proved()
                        });
                    }
                }
                if replay {
                    let mut parent = active.clone();
                    parent
                        .retain(|(header, _)| cursors[header].blocks().contains(&next.as_usize()));
                    pending.extend(states.into_iter().map(|state| {
                        (next, state, parent.clone(), hypotheses.clone(), generalized)
                    }));
                }
            }
        }
        if self.cache.budget.expired() {
            return None;
        }

        for (&header, proof) in &mut exit_proofs {
            let cursor = &cursors[&header];
            for &block in cursor.blocks() {
                for &next in &self.graph.cfg_block(block).next {
                    if !cursor.blocks().contains(&next) {
                        if matches!(
                            body.basic_blocks[BasicBlock::from(next)]
                                .rapx_terminator()
                                .kind,
                            TerminatorKind::Unreachable
                        ) {
                            continue;
                        }
                        proof.summary.facts.entry(next).or_default();
                    }
                }
            }
        }
        let mut statuses = LoopProofStatuses::default();
        let mut headers: Vec<_> = obligations.into_iter().collect();
        headers.sort_by_key(|(header, _)| *header);
        for (header, facts) in headers {
            let mut direct_exit = None;
            if let Some(proof) = exit_proofs.get(&header)
                && let Some(frame) = &proof.direct_frame
            {
                let mut intersection: FxHashSet<_> = (0..proof.candidates.len()).collect();
                for indices in proof.summary.facts.values() {
                    intersection.retain(|index| indices.contains(index));
                }
                let mut proved: Vec<_> = intersection.into_iter().collect();
                proved.sort_unstable();
                for goal in exit_goals(&annotations[&header]) {
                    let Some(index) = proof
                        .candidates
                        .iter()
                        .position(|candidate| candidate == goal)
                    else {
                        return None;
                    };
                    if !proved.contains(&index) {
                        return None;
                    }
                }
                direct_exit = Some((proved, frame));
            } else if exit_goals(&annotations[&header]).next().is_some() {
                return None;
            }
            let target = LoopProofTarget {
                def_id: self.graph.def_id(),
                header,
            };
            if let Some((indices, _)) = &direct_exit {
                for goal in exit_goals(&annotations[&header]) {
                    if indices
                        .iter()
                        .any(|&index| &exit_proofs[&header].candidates[index] == goal)
                    {
                        self.record(
                            &target,
                            "normal exit",
                            "symbolic loop induction".into(),
                            goal,
                            CheckResult::ProvedByRule,
                        );
                    }
                }
            }
            for fact in facts {
                self.record(
                    &target,
                    if inductive {
                        "induction"
                    } else {
                        "reachable states"
                    },
                    if inductive {
                        if matches!(cursors.get(&header), Some(InductionCursor::Scalar(_))) {
                            "symbolic loop induction"
                        } else {
                            "symbolic iterator induction"
                        }
                    } else {
                        "complete concrete replay"
                    }
                    .into(),
                    fact,
                    CheckResult::ProvedByRule,
                );
            }
            statuses.insert(
                header,
                LoopProofStatus {
                    invariant: true,
                    exit_facts: direct_exit
                        .as_ref()
                        .map_or_else(Vec::new, |(facts, _)| facts.clone()),
                    proved_writes: direct_exit
                        .as_ref()
                        .map(|(_, frame)| (frame.havoc.clone(), frame.buffers.clone())),
                    exit_range_start: direct_exit
                        .as_ref()
                        .and_then(|(_, frame)| frame.range_start),
                    direct_exit: direct_exit.is_some(),
                    cursor_exits: exit_proofs
                        .remove(&header)
                        .filter(|proof| proof.direct_frame.is_none())
                        .filter(|proof| proof.summary.facts.values().any(|facts| !facts.is_empty()))
                        .map(|proof| proof.summary),
                    ..LoopProofStatus::default()
                },
            );
        }
        Some(statuses)
    }
}
