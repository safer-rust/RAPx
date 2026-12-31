//! Check inherited receiver snapshots on concrete MIR before abstract dispatch.
use super::{
    RelevantItem, VmExecutor,
    outcome::ExecutionStatus,
    session::{CleanupPolicy, ExecutionPolicy, VmSession},
    state::{ValueSource, VmValue},
};
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::{
    analysis::dataflow::mir_effects,
    compat::{FxHashMap, FxHashSet, MirTerminatorExt as _, typing_env_post_analysis},
    contract::registry,
    util::mir_utils,
};
use rustc_hir::{Mutability, def_id::DefId};
use rustc_middle::{
    mir::{Local, RETURN_PLACE, START_BLOCK, TerminatorKind},
    ty::{ClausePolarity, Instance, Ty, TyCtxt, TyKind, TypingEnv},
};
use std::{cell::RefCell, rc::Rc};
use z3::ast::Int;

pub(super) type ProofCache = Rc<RefCell<FxHashMap<(DefId, DefId, DefId), bool>>>;

impl<'tcx> VmExecutor<'tcx> {
    pub(super) fn entry_value(
        &self,
        method: DefId,
        args: &[VmValue<'tcx>],
        dest: Local,
    ) -> Option<VmValue<'tcx>> {
        let [receiver] = args else { return None };
        let ty = self.frame_body().local_decls[dest].ty;
        if !matches!(ty.kind_ref(), TyKind::Param(_))
            || !matches!(receiver.ty.kind_ref(), TyKind::Ref(_, inner, Mutability::Not) if *inner == ty)
            || self.tcx.generics_of(method).count() != 1
        {
            return None;
        }
        let provenance = receiver.provenance.clone()?;
        let caller = self.path_state.current_frame.typing_owner();
        let cache = &self.path_state.constraints.entry_values;
        for (clause, _) in self.tcx.clauses_of(caller).clauses.iter() {
            let Some(bound) = clause.as_trait_clause() else {
                continue;
            };
            if bound.self_ty().skip_binder() != ty
                || bound.skip_binder().polarity != ClausePolarity::Positive
            {
                continue;
            }
            let owner = bound.def_id();
            let key = (caller, owner, method);
            let proved = *cache.borrow_mut().entry(key).or_insert_with(|| {
                registry::receiver_snapshot(self.tcx, owner, method)
                    && mir_utils::closed_trait_types(self.tcx, owner).is_some_and(|types| {
                        let env = typing_env_post_analysis(self.tcx, caller);
                        types.into_iter().all(|item| {
                            let ok = prove_snapshot(
                                self.tcx,
                                env,
                                method,
                                item,
                                self.policy.recursive_summaries,
                            )
                            .is_some();
                            rap_debug!(
                                "{} for {item}: return = mem(self)@fn_entry proved={ok}",
                                self.tcx.def_path_str(method)
                            );
                            ok
                        })
                    })
            });
            if proved {
                // An opaque aggregate has its own address. Retain the logical
                // source separately, never copy the receiver's pointer bits.
                let mut result = VmValue::new(Int::fresh_const("entry_value"), ty);
                result.facts.init = true;
                // Resolve the slot here, while the owning array and its
                // trait bounds are still visible in the caller frame.
                if let Some(super::slice::IndexValue::Slot {
                    allocation,
                    position,
                }) = self.referenced_slot(&provenance, ty)
                {
                    result.source = ValueSource::EntryIndex {
                        allocation,
                        position,
                    };
                }
                return Some(result);
            }
        }
        None
    }
}

// Compare independent symbolic inputs with all returned scalar leaves.
// Only complete straight-line normal paths and read-only effects qualify.
pub(crate) fn prove_snapshot<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    method: DefId,
    ty: Ty<'tcx>,
    recursive_summaries: Option<super::recursive::Infer>,
) -> Option<()> {
    if tcx.generics_of(method).count() != 1 || mir_utils::ty_has_type_param(ty) {
        return None;
    }
    let instance = Instance::try_resolve(tcx, env, method, tcx.mk_args(&[ty.into()])).ok()??;
    if !ty.is_freeze(tcx, env) || !mir_effects::instance_preserves_storage(tcx, env, instance) {
        return None;
    }
    let body = mir_effects::instantiated_body(tcx, env, instance)?;
    if body.arg_count != 1
        || body.return_ty() != ty
        || !matches!(body.local_decls[Local::from_usize(1)].ty.kind_ref(),TyKind::Ref(_, t, Mutability::Not) if *t == ty)
    {
        return None;
    }
    let def_id = instance.def_id();
    let mut items = Vec::new();
    let mut visited = FxHashSet::default();
    let mut block = START_BLOCK;
    loop {
        if !visited.insert(block) {
            return None;
        }
        let bb = &body.basic_blocks[block];
        items.extend(
            (0..bb.statements.len()).map(|stmt_index| RelevantItem::Statement {
                def_id,
                block,
                global_block: None,
                stmt_index,
            }),
        );
        match bb.rapx_terminator().kind {
            TerminatorKind::Return => break,
            TerminatorKind::Goto { target, .. } => block = target,
            TerminatorKind::Call {
                target: Some(target),
                ..
            } => {
                items.push(RelevantItem::Terminator {
                    def_id,
                    block,
                    global_block: None,
                    switch_succ: None,
                });
                block = target;
            }
            _ => return None,
        }
    }
    let session = VmSession::new(
        tcx,
        def_id,
        Some(tcx.arena.alloc(body)),
        ExecutionPolicy {
            recursive_summaries,
            ..Default::default()
        },
    );
    let Ok([mut state]) = <[_; 1]>::try_from(session.initial_states(&[])) else {
        return None;
    };
    let storage = state
        .local_value(Local::from_usize(1))?
        .provenance_alloc_id()?;
    let fields: Vec<_> = match ty.kind_ref() {
        TyKind::Adt(def, args) if def.is_struct() => def
            .non_enum_variant()
            .fields
            .iter()
            .enumerate()
            .map(|(i, f)| (vec![i], mir_utils::field_ty(tcx, f, *args)))
            .collect(),
        _ => vec![(Vec::new(), ty)],
    };
    let mut snapshot = Vec::new();
    for (path, field) in fields {
        if !field.is_integral() && !field.is_bool() {
            return None;
        }
        let term = state.fresh_integer_input("entry_field", field);
        let mut value = VmValue::new(term.clone(), field);
        value.facts.init = true;
        if !path.is_empty() {
            state.set_field_value(Local::from_usize(1), path.clone(), value.clone());
        }
        state.store_value(storage, ty, path.clone(), value);
        snapshot.push((path, term));
    }
    let states =
        VmExecutor::execute_items_with_budget(vec![state], &items, CleanupPolicy::NormalOnly, None)
            .into_states();
    if states.is_empty() {
        return None;
    }
    for state in states {
        if state.execution_status() != ExecutionStatus::Complete {
            return None;
        }
        for (path, term) in &snapshot {
            let value = state.field_value(RETURN_PLACE, path)?;
            if &value.z3_term != term {
                return None;
            }
        }
    }
    Some(())
}
