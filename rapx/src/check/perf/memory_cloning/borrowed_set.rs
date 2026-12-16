//! Restricted relational proof for a local HashSet<String> built from a shared
//! Vec<String>. Observations are contents and borrow safety on normal execution;
//! allocation, addresses, capacity, and panic behavior are outside this claim.
//!
//! Trusted standard summaries: String::clone preserves string contents;
//! Hash/Eq for &String forward to String; a shared slice iterator yields stable
//! references into its input; new/insert/drop have the usual set semantics.
//! The finite dataflow domain checks every reachable CFG edge, including
//! backedges. It establishes the relation by construction, not loop unrolling.

use crate::proof::{
    cache::PropertyCache,
    query::{PredicateProof, prove_predicate},
};
use crate::{
    compat::MirTerminatorExt as _,
    def_ids::other_api::{self, BorrowedStringSetApi as Api},
    util::resolve,
    vm::{
        constructor_policy::ConstructorMirMode,
        session::{ExecutionPolicy, VmSession},
        solver::with_solver_context,
    },
};
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{
        BasicBlock, Body, Local, Operand, Place, ProjectionElem, Rvalue, START_BLOCK,
        StatementKind, TerminatorKind,
    },
    ty::TyCtxt,
};
use std::collections::{BTreeSet, VecDeque};
use z3::{
    Sort,
    ast::{Array, Bool, Int},
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Value {
    Source,
    Iterator,
    IteratorRef,
    Next,
    Element,
    Discriminant,
    Set,
    SetRef(Local),
    Cloned(BasicBlock),
    Unit,
    Inserted,
}
type State = Vec<Option<Value>>;

/// Each pair identifies a clone and the insertion that consumes its result.
/// No certificate is returned unless all reachable uses satisfy the summaries.
pub(super) fn prove<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    body: &Body<'tcx>,
) -> Option<Vec<(BasicBlock, BasicBlock)>> {
    // A caller-owned shared input outlives every local collection. Restrict the
    // output to unit so changing representation cannot change the public API.
    if body.arg_count != 1
        || !body.return_ty().is_unit()
        || !other_api::is_string_vec_ref(body.local_decls[Local::from_usize(1)].ty)
    {
        return None;
    }
    let mut initial = vec![None; body.local_decls.len()];
    initial[1] = Some(Value::Source);
    let mut entries = vec![None; body.basic_blocks.len()];
    entries[START_BLOCK.as_usize()] = Some(initial);
    let mut pending = VecDeque::from([START_BLOCK]);
    let mut candidates = BTreeSet::new();
    while let Some(block) = pending.pop_front() {
        let mut state = entries[block.as_usize()].clone()?;
        let data = &body.basic_blocks[block];
        for statement in &data.statements {
            match &statement.kind {
                StatementKind::Assign(assign) => {
                    let (dest, value) = &**assign;
                    if !dest.projection.is_empty() {
                        return None;
                    }
                    let value = match value {
                        Rvalue::Use(operand, ..) => operand_value(&state, operand)?,
                        Rvalue::CopyForDeref(place) => place_value(&state, place)?,
                        Rvalue::Discriminant(place)
                            if place_value(&state, place) == Some(Value::Next) =>
                        {
                            Value::Discriminant
                        }
                        Rvalue::Ref(_, _, place)
                            if matches!(&place.projection[..], [ProjectionElem::Deref]) =>
                        {
                            match state[place.local.as_usize()]? {
                                value @ (Value::IteratorRef
                                | Value::SetRef(_)
                                | Value::Source
                                | Value::Element) => value,
                                _ => return None,
                            }
                        }
                        Rvalue::Ref(_, _, place) if place.projection.is_empty() => {
                            match place_value(&state, place)? {
                                Value::Set => Value::SetRef(place.local),
                                Value::Iterator => Value::IteratorRef,
                                _ => return None,
                            }
                        }
                        _ => return None,
                    };
                    state[dest.local.as_usize()] = Some(value);
                }
                StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                    state[local.as_usize()] = None
                }
                StatementKind::Nop
                | StatementKind::FakeRead(_)
                | StatementKind::PlaceMention(_)
                | StatementKind::AscribeUserType(..)
                | StatementKind::Coverage(_)
                | StatementKind::ConstEvalCounter => {}
                _ => return None,
            }
        }
        let term = data.rapx_terminator();
        let mut edges = Vec::new();
        match &term.kind {
            TerminatorKind::Goto { target, .. } => edges.push((*target, state)),
            TerminatorKind::SwitchInt { discr, targets } => {
                if operand_value(&state, discr) != Some(Value::Discriminant) {
                    return None;
                }
                for target in targets.all_targets() {
                    edges.push((*target, state.clone()));
                }
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                target,
                unwind,
                ..
            } => {
                if !destination.projection.is_empty() {
                    return None;
                }
                let callee = resolve::resolve_callee_def_id(tcx, caller, func)?;
                let api = other_api::borrowed_string_set_api(tcx, callee)?;
                let values = args
                    .iter()
                    .map(|arg| operand_value(&state, &arg.node))
                    .collect::<Option<Vec<_>>>()?;
                let value = match (api, values.as_slice()) {
                    (Api::New, [])
                        if other_api::is_default_string_set(tcx, destination.ty(body, tcx).ty) =>
                    {
                        Value::Set
                    }
                    (Api::IntoIter, [Value::Source]) => Value::Iterator,
                    (Api::Next, [Value::IteratorRef]) => Value::Next,
                    (Api::Clone, [Value::Element]) => Value::Cloned(block),
                    (Api::Insert, [Value::SetRef(local), Value::Cloned(clone)])
                        if state[local.as_usize()] == Some(Value::Set) =>
                    {
                        candidates.insert((*clone, block));
                        Value::Inserted
                    }
                    _ => return None,
                };
                // The destination is initialized only on normal return.
                if let rustc_middle::mir::UnwindAction::Cleanup(cleanup) = unwind {
                    edges.push((*cleanup, state.clone()));
                }
                state[destination.local.as_usize()] = Some(value);
                edges.push(((*target)?, state));
            }
            TerminatorKind::Drop {
                place,
                target,
                unwind,
                ..
            } => {
                if !place.projection.is_empty()
                    || !matches!(
                        place_value(&state, place),
                        Some(Value::Set | Value::Cloned(_))
                    )
                {
                    return None;
                }
                state[place.local.as_usize()] = None;
                if let rustc_middle::mir::UnwindAction::Cleanup(cleanup) = unwind {
                    edges.push((*cleanup, state.clone()));
                }
                edges.push((*target, state));
            }
            TerminatorKind::Return
            | TerminatorKind::Unreachable
            | TerminatorKind::UnwindResume
            | TerminatorKind::UnwindTerminate(_) => {}
            _ => return None,
        }
        for (next, state) in edges {
            match &mut entries[next.as_usize()] {
                None => {
                    entries[next.as_usize()] = Some(state);
                    pending.push_back(next);
                }
                Some(old) => {
                    // Agreement is a must-fact. A join may only lose facts,
                    // so backedges converge without an iteration cutoff.
                    let mut changed = false;
                    for (old, new) in old.iter_mut().zip(state) {
                        if old.is_some() && *old != new {
                            *old = None;
                            changed = true;
                        }
                    }
                    if changed {
                        pending.push_back(next);
                    }
                }
            }
        }
    }
    if candidates.is_empty() {
        return None;
    }

    with_solver_context(Some(crate::limit::Z3_TIMEOUT_MS), || {
        let vm = VmSession::new(
            tcx,
            caller,
            None,
            ExecutionPolicy {
                constructors: ConstructorMirMode::Default,
                memory_events: false,
            },
        )
        .initial_state(&[]);
        let checks = PropertyCache::default();
        let source = vm.value_of_operand(&Operand::Copy(Place::from(Local::from_usize(1))));
        // The grammar above never permits mutating this source or handing it
        // to an unknown callee. String has no interior mutation through &String.
        if !source.facts.init || !source.facts.read_only || source.provenance.is_none() {
            return None;
        }
        let index = Sort::int();
        let member = Sort::bool();
        let owned = Array::fresh_const("owned_contents", &index, &member);
        let borrowed = Array::fresh_const("borrowed_contents", &index, &member);
        let own_key = Int::fresh_const("cloned_content");
        let borrowed_key = Int::fresh_const("source_content");
        let present = Bool::from_bool(true);
        // A key denotes a string-content equivalence class, not its address.
        // Clone + source stability supplies key equality; new supplies empty
        // related sets. Insert preserves both contents and its boolean result.
        let premise = Bool::and(&[&owned.eq(&borrowed), &own_key.eq(&borrowed_key)]);
        let step = Bool::and(&[
            &owned
                .store(&own_key, &present)
                .eq(&borrowed.store(&borrowed_key, &present)),
            &owned.select(&own_key).eq(&borrowed.select(&borrowed_key)),
        ]);
        match prove_predicate(&vm, &premise.implies(&step), &checks) {
            PredicateProof::Checked(result) if result.is_proved() => {}
            _ => return None,
        }
        Some(candidates.into_iter().collect())
    })
}

fn place_value(state: &State, place: &Place<'_>) -> Option<Value> {
    let value = state[place.local.as_usize()]?;
    match (&place.projection[..], value) {
        ([], value) => Some(value),
        (
            [
                ProjectionElem::Downcast(_, variant),
                ProjectionElem::Field(field, _),
            ],
            Value::Next,
        ) if variant.as_usize() == 1 && field.as_usize() == 0 => Some(Value::Element),
        _ => None,
    }
}

fn operand_value(state: &State, operand: &Operand<'_>) -> Option<Value> {
    match operand {
        Operand::Copy(place) | Operand::Move(place) => place_value(state, place),
        Operand::Constant(constant) if constant.const_.ty().is_unit() => Some(Value::Unit),
        _ => None,
    }
}
