//! Property checks for the symbolic VM.
//! Resolve contract operands, collect MIR and VM facts, and discharge symbolic
//! formulas. Keep reusable decisions over those facts in `safety_tags::spec`.

use crate::contract::{ContractExpr, PlaceBase, Property, PropertyArg, PropertyKind};
use crate::proof::cache::PropertyCache;
use crate::proof::result::{CheckResult, UnknownReason};
use crate::vm::outcome::ExecutionStatus;
use crate::vm::query_context::QueryContext;
use crate::vm::state::VmExecutor;
use safety_tags::predicate::AddressPredicate;

mod alias;
mod auto_trait;
mod bounds;
mod cstr;
mod memory;
mod numeric;
mod string;
mod transmute;
mod typed;
mod util;

pub(crate) struct PropertyChecker;

type NativeCheck = for<'tcx> fn(
    &PropertyChecker,
    &VmExecutor<'tcx>,
    &QueryContext<'tcx>,
    &Property<'tcx>,
) -> CheckResult;

// Every declared tag except the unresolved placeholder must have exactly
// one proof path. A new address predicate needs no native dispatch arm.
const _: () = {
    let specs = safety_tags::spec::SPECS;
    let mut i = 0;
    while i < specs.len() {
        let kind = specs[i].kind;
        if !matches!(kind, PropertyKind::Unknown) {
            assert!(
                kind.predicate().is_some() != native_check(kind).is_some(),
                "tag needs exactly one declarative predicate or native checker"
            );
        }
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
        Typed => PropertyChecker::check_typed,
        Alias => PropertyChecker::check_alias,
        WriteAccess => PropertyChecker::check_write_access,
        Owning => PropertyChecker::check_owning,
        PtrFrom => PropertyChecker::check_ptr_from,
        Alive => PropertyChecker::check_alive,
        NonOverlap => PropertyChecker::check_non_overlap,
        NonVolatile => {
            |_, _, _, _| CheckResult::from_evidence(safety_tags::spec::NonVolatile::check_nothing())
        }
        Opened => PropertyChecker::check_opened,
        Pinned => PropertyChecker::check_pinned,
        Unwrap => PropertyChecker::check_unwrap,
        Unreachable => |checker, vm, _, _| {
            let solver = z3::Solver::new();
            vm.assert_all(&solver);
            checker.smt_check(
                &solver,
                &safety_tags::spec::Unreachable::condition(vm).not(),
            )
        },
        ValidNum => PropertyChecker::check_valid_num,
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
        let reachable = if let Some(result) = cache.reachability.get() {
            result
        } else {
            let reachability = z3::Solver::new();
            vm_state.assert_path_constraints(&reachability);
            let result = crate::solver::check(&reachability);
            if result != z3::SatResult::Unknown {
                cache.reachability.set(Some(result));
            }
            result
        };
        if reachable == z3::SatResult::Unsat {
            CheckResult::ProvedBySmt
        } else if result == CheckResult::Failed
            && let Some(method) = vm_state.diagnostics().abstract_trait_call
        {
            CheckResult::Unknown(UnknownReason::UnsupportedEffect(vec![format!(
                "unconstrained result of safe trait method {}",
                vm_state.tcx.def_path_str(method)
            )]))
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
        // Entry bytes cannot prove that a later mutation preserves their validity.
        if property.contract_kind() == safety_tags::ContractKind::Hazard
            && matches!(
                property.kind(),
                Some(PropertyKind::Init | PropertyKind::ValidString)
            )
        {
            return CheckResult::Unknown(UnknownReason::UnsupportedProperty);
        }
        // A variant payload is vacuous when another variant is proved; `iter()`
        // uses its existing no-allocation rule.
        if self.is_vacuous_projected_property(vm_state, query, property, cache) {
            return CheckResult::ProvedByRule;
        }
        if self.is_invariant_of_received_reference(vm_state, property) {
            return CheckResult::ProvedByRule;
        }
        if let Property::Atom(atom) = property
            && property.for_each().is_some()
        {
            let Some(alloc_id) = self
                .target_value(vm_state, query, property)
                .and_then(|value| value.provenance_alloc_id())
            else {
                return CheckResult::Unknown(UnknownReason::Unimplemented);
            };
            if vm_state.content(alloc_id).indexed_elements_modified {
                return CheckResult::Unknown(UnknownReason::Unimplemented);
            }
            let facts = &vm_state.content(alloc_id).element_facts;
            let expected_ty = property.args().get(1).and_then(|arg| match arg {
                PropertyArg::Ty(ty) => Some(*ty),
                _ => None,
            });
            let established = match atom.kind {
                kind if kind.predicate() == Some(AddressPredicate::ALIGNED) => {
                    expected_ty.is_some() && facts.aligned_ty == expected_ty
                }
                PropertyKind::Allocated => facts
                    .allocated
                    .as_ref()
                    .is_some_and(|(ty, _)| Some(*ty) == expected_ty),
                PropertyKind::Typed => expected_ty.is_some() && facts.target_ty == expected_ty,
                PropertyKind::Owning => facts.own_pointees,
                _ => true,
            };
            if !established {
                return CheckResult::Unknown(UnknownReason::Unimplemented);
            }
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
                let target_arg = property.args().first().and_then(|arg| match arg {
                    PropertyArg::Expr(ContractExpr::Place(place))
                    | PropertyArg::ForEach(ContractExpr::Place(place)) => match place.base {
                        PlaceBase::Arg(index) => Some(index),
                        _ => None,
                    },
                    PropertyArg::Expr(ContractExpr::Const(index))
                    | PropertyArg::ForEach(ContractExpr::Const(index)) => {
                        usize::try_from(*index).ok()
                    }
                    _ => None,
                });
                let target_alloc_id = self
                    .target_value(vm_state, query, property)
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
                if atom.kind == PropertyKind::Init
                    && (target_alloc_id.is_some_and(|id| vm_state.content(id).facts.may_be_uninit)
                        || target_arg
                            .and_then(|index| query.args.get(index))
                            .and_then(|arg| arg.place())
                            .and_then(|place| vm_state.local_alloc_id(place.local))
                            .is_some_and(|id| vm_state.content(id).facts.may_be_uninit))
                {
                    return CheckResult::Failed;
                }
                if vm_state.diagnostics().has_incomplete_inline_branch()
                    && (query.callee.is_some() || !query.args.is_empty())
                {
                    return CheckResult::Unknown(UnknownReason::IncompleteInline);
                }
                let result = if let Some(predicate) = atom.kind.predicate() {
                    self.check_address_predicate(vm_state, query, property, predicate)
                } else {
                    let Some(check) = native_check(atom.kind) else {
                        return CheckResult::Unknown(UnknownReason::UnsupportedProperty);
                    };
                    crate::rap_debug!("property rule: {:?}", atom.kind);
                    check(self, vm_state, query, property)
                };
                if vm_state.diagnostics().has_incomplete_inline_branch()
                    && result == CheckResult::Failed
                {
                    CheckResult::Unknown(UnknownReason::IncompleteInline)
                } else {
                    result
                }
            }
        }
    }

    fn check_or<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
        cache: &PropertyCache,
    ) -> CheckResult {
        let results: Vec<_> = property
            .disjuncts()
            .iter()
            .map(|disjunct| self.check_inner(vm_state, query, disjunct, cache))
            .collect();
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
        CheckResult::disjunction_with_guards(property.disjuncts().iter().zip(results).map(
            |(disjunct, result)| {
                // A counterexample to Null need not refute the other branch.
                // Only discard this guard when it is false on the whole path.
                let false_guard = match disjunct.kind() {
                    Some(PropertyKind::Size | PropertyKind::Trait) => true,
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_declared_tag_has_one_verification_entry() {
        for spec in safety_tags::spec::SPECS {
            if spec.kind == PropertyKind::Unknown {
                continue;
            }
            let native = usize::from(native_check(spec.kind).is_some());
            let declarative = usize::from(spec.kind.predicate().is_some());
            assert_eq!(
                native + declarative,
                1,
                "verification entries for {}",
                spec.tag
            );
        }
    }
}
