//! Numeric checks at a symbolic iteration of an annotated integer range.
//! The annotation is an assumption at the head, never a fact at function entry.

use super::FunctionVerifier;
use crate::{
    contract::{
        ContractExpr, ContractProjection, PlaceBase, PropertyArg,
        loop_annotations::LoopAnnotationKind,
    },
    def_ids::lang_api::{self, LangItem},
    proof::replay::{CachedGoal, ProofGoal},
    verify::{checkpoint::Checkpoint, path::Path, replay::VmCache},
    vm::{RelevantItem, VmExecutor, session::CleanupPolicy, state::VmValue},
};
use rustc_middle::{
    mir::{BasicBlock, Local},
    ty::TyKind,
};
use z3::{SatResult, Solver};

impl<'tcx> FunctionVerifier<'_, 'tcx> {
    /// Only generalize the first visit. Later visits carry effects from earlier
    /// iterations and still need their ordinary, path-specific checks.
    pub(super) fn range_header(
        &self,
        checkpoint: &Checkpoint<'tcx>,
        path: &Path,
    ) -> Option<BasicBlock> {
        let target = self.target;
        if target.loop_annotations.is_empty() || checkpoint.caller != target.def_id {
            return None;
        }
        let mut headers = path.blocks.iter().filter_map(|&block| {
            let (caller, local) = self.path_tree.block_fn_of(block)?;
            let header = BasicBlock::from_usize(local);
            (caller == target.def_id && target.loop_annotations.contains_key(&header))
                .then_some(header)
        });
        let header = headers.next()?;
        if headers.next().is_some()
            || !crate::util::mir_utils::blocks_reachable_after_call(
                self.tcx,
                checkpoint.caller,
                checkpoint.block,
            )
            .contains(&header)
        {
            return None;
        }
        Some(header)
    }

    /// Replay the actual Range::next and branch on Some, keeping the symbolic
    /// index and assumptions isolated from other goals and the ordinary cache.
    pub(super) fn range_states(
        &self,
        cache: &mut VmCache<'tcx>,
        goal: &ProofGoal<'tcx>,
        header: BasicBlock,
    ) -> Option<CachedGoal<'tcx>> {
        let target = self.target;
        let pos = goal.items.iter().position(|item| {
            matches!(item,
                RelevantItem::Statement {def_id, block, stmt_index: 0, ..}
                    if *def_id == target.def_id && *block == header
            )
        })?;
        let clauses = &target.loop_annotations[&header];
        let predicates = clauses
            .iter()
            .filter(|c| c.site.name == LoopAnnotationKind::Invariant)
            .flat_map(|c| &c.properties)
            .filter_map(|p| match p.args() {
                [PropertyArg::Predicates(predicates)] => Some(predicates),
                _ => None,
            })
            .flatten()
            .collect::<Vec<_>>();
        // The slice was built for the checkpoint, so it may omit assignments
        // to unrelated locals. Use only the bound index and constants here.
        let mut index = None;
        for expr in predicates.iter().flat_map(|p| [&p.lhs, &p.rhs]) {
            match expr {
                ContractExpr::Const(_) | ContractExpr::ConstParam { .. } => {}
                ContractExpr::Place(place) => {
                    let PlaceBase::Local(n) = place.base else {
                        return None;
                    };
                    let [ContractProjection::Field { index: field }] = place.projections.as_slice()
                    else {
                        return None;
                    };
                    let binding = (Local::from_usize(n), *field);
                    if index.replace(binding).is_some_and(|other| other != binding) {
                        return None;
                    }
                }
                _ => return None,
            }
        }
        let (iterator, field) = index?;
        let body = target
            .body
            .unwrap_or_else(|| self.tcx.optimized_mir(target.def_id));
        let TyKind::Adt(adt, args) = body.local_decls[iterator].ty.kind() else {
            return None;
        };
        if !lang_api::matches(self.tcx, adt.did(), LangItem::Range)
            || args.type_at(0) != self.tcx.types.usize
        {
            return None;
        }
        let budget = cache.budget;
        let prefix = cache.states_for(ProofGoal {
            items: goal.items[..pos].to_vec(),
            entry_facts: goal.entry_facts.clone(),
        });
        let mut states = Vec::new();
        for (vm, _) in prefix.iter() {
            if !vm.execution_status().can_continue() || vm.current_def_id() != target.def_id {
                return None;
            }
            let mut vm = vm.clone();
            let ty = vm.field_value(iterator, &[field])?.ty;
            let fresh = vm.fresh_integer_input("loop_index", ty);
            let mut value = VmValue::new(fresh, ty);
            value.facts.init = true;
            vm.write_local_path(iterator, vec![field], value);
            for p in &predicates {
                let lhs = vm.eval_contract_expr_simple(&p.lhs)?;
                let rhs = vm.eval_contract_expr_simple(&p.rhs)?;
                vm.push_path_constraint(crate::solver::numeric::compare(p.op, &lhs, &rhs));
            }
            states.push(vm);
        }
        let outcome = VmExecutor::execute_items_with_budget(
            states,
            &goal.items[pos..],
            CleanupPolicy::NormalOnly,
            Some(budget),
        );
        if budget.expired() || outcome.states().is_empty() {
            return None;
        }
        // Never replace a real check by a proof from a contradictory assumption.
        let feasible = outcome.states().iter().any(|vm| {
            let solver = Solver::new();
            vm.assert_query_constraints(&solver);
            crate::solver::check(&solver) == SatResult::Sat
        });
        feasible.then(|| CachedGoal::new(outcome.into()))
    }
}
