//! Property checks for the symbolic VM.
//! Resolve contract operands, collect MIR and VM facts, and discharge symbolic
//! formulas. Keep reusable decisions over those facts in `safety_tags::spec`.

use crate::contract::{Property, PropertyKind};
use crate::proof::cache::PropertyCache;
use crate::proof::result::{CheckResult, UnknownReason};
use crate::vm::outcome::ExecutionStatus;
use crate::vm::query_context::QueryContext;
use crate::vm::state::VmExecutor;
use safety_tags::predicate::AddressPredicate;
use z3::ast::Ast;

mod alias;
mod alive;
mod auto_trait;
mod bounds;
mod cstr;
mod memory;
mod numeric;
mod string;
mod transmute;
mod typed;
mod util;

#[derive(Default)]
pub(crate) struct PropertyChecker {
    /// Caller-frame continuations of this goal, shared by all alternatives.
    pub(crate) suffixes: Vec<Vec<rustc_middle::mir::BasicBlock>>,
}

type NativeCheck = for<'tcx> fn(
    &PropertyChecker,
    &VmExecutor<'tcx>,
    &QueryContext<'tcx>,
    &Property<'tcx>,
) -> CheckResult;

// Every declared tag must have exactly one proof path.
const _: () = {
    let specs = safety_tags::spec::SPECS;
    let mut i = 0;
    while i < specs.len() {
        let kind = specs[i].kind;
        assert!(
            kind.addr_predicate().is_some() != native_check(kind).is_some(),
            "tag needs exactly one declarative predicate or native checker"
        );
        i += 1;
    }
};

const fn native_check(kind: PropertyKind) -> Option<NativeCheck> {
    use PropertyKind::*;
    Some(match kind {
        Allocated => PropertyChecker::check_allocated,
        InBound => PropertyChecker::check_in_bound,
        IndexInBound | IndicesDisjoint | IndicesInBound | NonOverlapPrefix => {
            PropertyChecker::check_index_contract
        }
        SliceOffset => PropertyChecker::check_slice_offset,
        Init => PropertyChecker::check_init,
        Uninit => PropertyChecker::check_uninit,
        Typed => PropertyChecker::check_typed,
        Alias => PropertyChecker::check_alias,
        Writable => PropertyChecker::check_writable,
        Owning => PropertyChecker::check_owning,
        PtrFrom => PropertyChecker::check_ptr_from,
        Alive => PropertyChecker::check_alive,
        NonOverlap => PropertyChecker::check_non_overlap,
        // RAPx assumes nonvolatile memory until the VM tracks volatile accesses.
        NonVolatile => |_, _, _, _| CheckResult::ProvedByRule,
        Opened => PropertyChecker::check_opened,
        Pinned => PropertyChecker::check_pinned,
        Unwrap => PropertyChecker::check_unwrap,
        Unreachable => |_, vm, _, _| {
            let solver = z3::Solver::new();
            vm.assert_all(&solver);
            crate::proof::query::check_negated(
                &solver,
                &safety_tags::spec::Unreachable::condition(vm).not(),
            )
        },
        ValidNum => PropertyChecker::check_valid_num,
        ValidSimdMask => PropertyChecker::check_simd_mask,
        ValidString => PropertyChecker::check_valid_string,
        ValidCString => PropertyChecker::check_valid_cstr,
        ValidTransmute => PropertyChecker::check_valid_transmute,
        SubsliceTransmute => PropertyChecker::check_subslice_transmute,
        Trait => PropertyChecker::check_trait,
        Size => PropertyChecker::check_size,
        NoPadding => PropertyChecker::check_no_padding,
        ContainNoType => PropertyChecker::check_contain_no_type,
        NoRawPtr => PropertyChecker::check_no_raw_ptr,
        NoInternalMut => PropertyChecker::check_no_internal_mut,
        UniInternalMut => PropertyChecker::check_uni_internal_mut,
        AtomicUpdate => PropertyChecker::check_atomic_update,
        RefSend => PropertyChecker::check_ref_send,
        // Declarative predicates, loop-entry snapshots and unresolved tags.
        _ => return None,
    })
}

impl PropertyChecker {
    pub(crate) fn check_cached_states<'tcx>(
        &self,
        cached: &crate::proof::replay::CachedGoal<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
        budget: crate::limit::TargetTimeBudget,
    ) -> Option<CheckResult> {
        let mut result = CheckResult::ProvedByRule;
        for (state, checks) in cached.iter() {
            if budget.expired() {
                return (result == CheckResult::Failed).then_some(result);
            }
            result = result.and(self.check(state, query, property, checks));
        }
        Some(result)
    }

    /// Check one property in one replayed state using the supplied MIR bindings.
    /// A proved result may be vacuous on an unreachable state. Callers must
    /// establish path coverage separately before drawing a whole-function or
    /// transformation verdict. Abstract inline fallbacks retain the verifier's
    /// existing rule semantics; strict predicate queries use `prove_predicate`.
    pub(crate) fn check<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
        cache: &PropertyCache,
    ) -> CheckResult {
        if vm_state.execution_status() == ExecutionStatus::Unsupported {
            return CheckResult::Unknown(crate::proof::query::unsupported_reason(
                vm_state.diagnostics(),
            ));
        }

        let enriched = vm_state
            .with_recursive_const_args(&query.args)
            .map(|state| (state, PropertyCache::default()));
        let (vm_state, cache) = enriched
            .as_ref()
            .map_or((vm_state, cache), |(state, cache)| (state, cache));

        // InlineFallback preserves the verifier's abstract-result semantics;
        // individual property rules must still establish their obligations.
        let result = if vm_state.execution_status() == ExecutionStatus::InlineTruncated {
            CheckResult::Unknown(UnknownReason::IncompleteInline)
        } else {
            self.check_inner(vm_state, query, property, cache)
        };
        // Rule and SMT proofs stand as-is; only Failed or Unknown need a path-feasibility check.
        if result.is_proved() {
            return result;
        }
        if cache.is_unreachable(vm_state) {
            CheckResult::ProvedBySmt
        } else if result == CheckResult::Failed
            && let Some(method) = vm_state.diagnostics().abstract_trait_call
        {
            CheckResult::Unknown(UnknownReason::UnsupportedEffect(vec![format!(
                "unconstrained result of safe trait method {}",
                vm_state.tcx.def_path_str(method)
            )]))
        } else if result == CheckResult::Failed
            && !crate::proof::recursive::confirm_failure(vm_state, |replay| {
                self.check_inner(replay, query, property, &PropertyCache::default())
                    == CheckResult::Failed
            })
        {
            CheckResult::Unknown(UnknownReason::IncompleteInline)
        } else {
            result
        }
    }

    fn check_inner<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
        cache: &PropertyCache,
    ) -> CheckResult {
        if let Some(predicate) =
            crate::contract::RustPredicate::from_property(vm_state.tcx, property)
        {
            let Some(condition) = vm_state.eval_rust_predicate(predicate, Some(query)) else {
                return CheckResult::Unknown(UnknownReason::UnsupportedProperty);
            };
            let solver = z3::Solver::new();
            vm_state.assert_all(&solver);
            return crate::proof::query::check_negated(&solver, &condition.not());
        }
        // Entry bytes cannot prove that a later mutation preserves their validity.
        if property.contract_kind() == safety_tags::ContractKind::Hazard
            && matches!(
                property.kind(),
                Some(PropertyKind::Init | PropertyKind::ValidString)
            )
        {
            return CheckResult::Unknown(UnknownReason::UnsupportedProperty);
        }
        // Only absent payloads and proved-empty iteration domains are vacuous.
        if self.is_vacuous_projected_property(vm_state, query, property, cache) {
            return CheckResult::ProvedByRule;
        }
        if self.is_invariant_of_received_reference(vm_state, property) {
            return CheckResult::ProvedByRule;
        }
        if matches!(property, Property::Or(_) | Property::And(_))
            && let Some(result) = self.check_numeric_boolean(vm_state, query, property)
        {
            return result;
        }
        match property {
            Property::Or(_) => self.check_or(vm_state, query, property, cache),
            Property::And(_) => self.check_and(vm_state, query, property, cache),
            Property::Atom(atom) => {
                if atom.kind == PropertyKind::Unknown {
                    let callee = &query.operation_name;
                    return CheckResult::Unknown(UnknownReason::MissingContract(format!(
                        "{callee} at {} bb{}",
                        vm_state.tcx.def_path_str(query.caller),
                        query.block.as_usize(),
                    )));
                }
                let target = self.target_value(vm_state, query, property);
                let target_alloc_id = target
                    .as_ref()
                    .and_then(|value| value.provenance_alloc_id());
                if target_alloc_id.is_some_and(|id| {
                    vm_state
                        .alloc(vm_state.root_alloc(id))
                        .function_var_may_free
                }) {
                    return CheckResult::Unknown(UnknownReason::UnsupportedEffect(vec![
                        "unresolved function variable call may free allocation".to_string(),
                    ]));
                }
                let incomplete = vm_state.diagnostics().has_incomplete_inline_branch();
                if incomplete
                    && atom.kind == PropertyKind::Init
                    && self.uninit_access(
                        vm_state,
                        query,
                        property,
                        target.as_ref(),
                        self.memory_access(vm_state, query, property).as_ref(),
                    )
                {
                    return CheckResult::Failed;
                }
                if incomplete && (query.callee.is_some() || !query.args.is_empty()) {
                    return CheckResult::Unknown(UnknownReason::IncompleteInline);
                }
                if property.for_each().is_some() {
                    let Some(id) = target_alloc_id else {
                        return CheckResult::Unknown(UnknownReason::Unimplemented);
                    };
                    let content = vm_state.content(id);
                    if vm_state.allocation_is_dead(id) || content.indexed_elements_modified {
                        return CheckResult::Unknown(UnknownReason::Unimplemented);
                    }
                    if let Some(proved) =
                        self.check_element_facts(vm_state, query, property, &content.element_facts)
                    {
                        return if proved {
                            CheckResult::ProvedByRule
                        } else {
                            CheckResult::Unknown(UnknownReason::Unimplemented)
                        };
                    }
                }
                let result = if let Some(predicate) = atom.kind.addr_predicate() {
                    self.check_address_predicate(vm_state, query, property, predicate)
                } else {
                    let Some(check) = native_check(atom.kind) else {
                        return CheckResult::Unknown(UnknownReason::UnsupportedProperty);
                    };
                    crate::rap_debug!("property rule: {:?}", atom.kind);
                    check(self, vm_state, query, property)
                };
                if incomplete && result == CheckResult::Failed {
                    CheckResult::Unknown(UnknownReason::IncompleteInline)
                } else {
                    result
                }
            }
        }
    }

    // These guarantees describe stored pointers. They cannot discharge
    // scalar checks on the container address or its byte offsets.
    fn check_element_facts<'tcx>(
        &self,
        vm: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
        facts: &crate::vm::state::ElementPointerFacts<'tcx>,
    ) -> Option<bool> {
        let expected = property
            .try_type_arg_at(1)
            .map(|ty| vm.instantiate_callsite_ty(query, ty));
        Some(match property.kind()? {
            kind if kind.addr_predicate() == Some(AddressPredicate::ALIGNED) => {
                expected.is_some() && facts.aligned_ty == expected
            }
            PropertyKind::Allocated | PropertyKind::Typed => {
                let stored = if property.kind() == Some(PropertyKind::Allocated) {
                    &facts.allocated
                } else {
                    &facts.typed
                };
                stored.as_ref().is_some_and(|(ty, available)| {
                    Some(*ty) == expected
                        && self
                            .memory_access(vm, query, property)
                            .and_then(|access| access.count)
                            .is_some_and(|count| {
                                vm.path_implies(&(count.ge(0) & count.le(available)))
                            })
                })
            }
            PropertyKind::Owning => facts.own_pointees,
            _ => return None,
        })
    }

    fn check_or<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
        cache: &PropertyCache,
    ) -> CheckResult {
        let disjuncts = property.disjuncts();
        // Try memory facts before symbolic guards involving recursive results.
        let mut order: Vec<_> = (0..disjuncts.len()).collect();
        order.sort_by_cached_key(|&index| match disjuncts[index].kind() {
            Some(PropertyKind::ValidNum) => vm_state
                .uses_recursive_result(|| self.numeric_guard(vm_state, query, &disjuncts[index])),
            Some(PropertyKind::Null) => self
                .target_value(vm_state, query, &disjuncts[index])
                .is_none_or(|value| value.z3_term.simplify().as_u64().is_none()),
            _ => false,
        });
        let mut results = vec![CheckResult::Failed; disjuncts.len()];
        for index in order {
            let result = self.check_inner(vm_state, query, &disjuncts[index], cache);
            if result.is_proved() {
                return result;
            }
            results[index] = result;
        }
        if results.len() >= 2 && results.iter().all(|r| matches!(r, CheckResult::Failed)) {
            // Refuting every sufficient condition does not prove a violation.
            if property
                .disjuncts()
                .iter()
                .all(|p| p.contract_kind() == safety_tags::ContractKind::Option_)
            {
                return CheckResult::Unknown(UnknownReason::UnsupportedProperty);
            }
            if let Some(result) = self.check_numeric_disjunction(vm_state, query, property) {
                return result;
            }
        }
        if let Some(result) = self.check_guarded_disjunction(vm_state, query, property, &results) {
            return result;
        }
        CheckResult::disjunction_with_guards(property.disjuncts().iter().zip(results).map(
            |(disjunct, result)| {
                // A counterexample to Null need not refute the other branch.
                // Only discard this guard when it is false on the whole path.
                let false_guard = match disjunct.kind() {
                    Some(PropertyKind::Size | PropertyKind::Trait) => true,
                    Some(PropertyKind::Unwrap) if matches!(result, CheckResult::Failed) => {
                        safety_tags::spec::Unwrap::from_property(disjunct)
                            .and_then(|args| {
                                let value = vm_state.callsite_contract_target_expr(
                                    &query.args,
                                    args.value.expr()?,
                                )?;
                                vm_state.unwrap_condition(&value, args.variant)
                            })
                            .is_some_and(|condition| vm_state.path_implies(&condition.not()))
                    }
                    Some(PropertyKind::Null) if matches!(result, CheckResult::Failed) => self
                        .check_address_predicate(
                            vm_state,
                            query,
                            disjunct,
                            AddressPredicate::NON_ZERO,
                        )
                        .is_proved(),
                    _ => false,
                };
                (result, false_guard)
            },
        ))
    }

    fn check_and<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
        cache: &PropertyCache,
    ) -> CheckResult {
        // Any Failed conjunct dominates Unknown; all conjuncts must be proved.
        // An empty conjunction is vacuously proved.
        let mut overall = CheckResult::ProvedByRule;
        for conjunct in property.conjuncts() {
            let result = self.check_inner(vm_state, query, conjunct, cache);
            overall = overall.and(result);
        }
        overall
    }
}
