//! Property checks for the symbolic VM.

use crate::contract::{ContractExpr, PlaceBase, Property, PropertyArg, PropertyKind};
use crate::proof::cache::PropertyCache;
use crate::proof::result::{CheckResult, UnknownReason};
use crate::vm::outcome::ExecutionStatus;
use crate::vm::query_context::QueryContext;
use crate::vm::state::VmExecutor;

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

/// Dispatch entry for a [`PropertyKind`].
pub(crate) struct PropertyRule {
    pub name: &'static str,
    pub kind: PropertyKind,
    pub apply: for<'tcx> fn(
        &PropertyChecker,
        &VmExecutor<'tcx>,
        &QueryContext<'tcx>,
        &Property<'tcx>,
    ) -> CheckResult,
}

/// Every property rule, in dispatch order.
pub(crate) const PROPERTY_RULES: &[PropertyRule] = &[
    PropertyRule {
        name: "align",
        kind: PropertyKind::Align,
        apply: PropertyChecker::check_align,
    },
    PropertyRule {
        name: "non_null",
        kind: PropertyKind::NonNull,
        apply: PropertyChecker::check_non_null,
    },
    PropertyRule {
        name: "null",
        kind: PropertyKind::Null,
        apply: PropertyChecker::check_null,
    },
    PropertyRule {
        name: "allocated",
        kind: PropertyKind::Allocated,
        apply: PropertyChecker::check_allocated,
    },
    PropertyRule {
        name: "in_bound",
        kind: PropertyKind::InBound,
        apply: PropertyChecker::check_in_bound,
    },
    PropertyRule {
        name: "index_in_bound",
        kind: PropertyKind::IndexInBound,
        apply: PropertyChecker::check_index_contract,
    },
    PropertyRule {
        name: "indices_disjoint",
        kind: PropertyKind::IndicesDisjoint,
        apply: PropertyChecker::check_index_contract,
    },
    PropertyRule {
        name: "indices_in_bound",
        kind: PropertyKind::IndicesInBound,
        apply: PropertyChecker::check_index_contract,
    },
    PropertyRule {
        name: "non_overlap_prefix",
        kind: PropertyKind::NonOverlapPrefix,
        apply: PropertyChecker::check_index_contract,
    },
    PropertyRule {
        name: "slice_offset",
        kind: PropertyKind::SliceOffset,
        apply: PropertyChecker::check_slice_offset,
    },
    PropertyRule {
        name: "init",
        kind: PropertyKind::Init,
        apply: PropertyChecker::check_init,
    },
    PropertyRule {
        name: "typed",
        kind: PropertyKind::Typed,
        apply: PropertyChecker::check_typed,
    },
    PropertyRule {
        name: "alias",
        kind: PropertyKind::Alias,
        apply: PropertyChecker::check_alias,
    },
    PropertyRule {
        name: "write_access",
        kind: PropertyKind::WriteAccess,
        apply: PropertyChecker::check_write_access,
    },
    PropertyRule {
        name: "owning",
        kind: PropertyKind::Owning,
        apply: PropertyChecker::check_owning,
    },
    PropertyRule {
        name: "ptr_from",
        kind: PropertyKind::PtrFrom,
        apply: PropertyChecker::check_ptr_from,
    },
    PropertyRule {
        name: "alive",
        kind: PropertyKind::Alive,
        apply: PropertyChecker::check_alive,
    },
    PropertyRule {
        name: "non_overlap",
        kind: PropertyKind::NonOverlap,
        apply: PropertyChecker::check_non_overlap,
    },
    PropertyRule {
        name: "non_volatile",
        kind: PropertyKind::NonVolatile,
        // Assume analyzed code does not mix volatile and non-volatile access.
        apply: |_, _, _, _| CheckResult::ProvedByRule,
    },
    PropertyRule {
        name: "valid_num",
        kind: PropertyKind::ValidNum,
        apply: PropertyChecker::check_valid_num,
    },
    PropertyRule {
        name: "valid_string",
        kind: PropertyKind::ValidString,
        apply: PropertyChecker::check_valid_string,
    },
    PropertyRule {
        name: "valid_cstr",
        kind: PropertyKind::ValidCStr,
        apply: PropertyChecker::check_valid_cstr,
    },
    PropertyRule {
        name: "valid_transmute",
        kind: PropertyKind::ValidTransmute,
        apply: PropertyChecker::check_valid_transmute,
    },
    PropertyRule {
        name: "split_transmute",
        kind: PropertyKind::SplitTransmute,
        apply: PropertyChecker::check_split_transmute,
    },
    PropertyRule {
        name: "trait",
        kind: PropertyKind::Trait,
        apply: PropertyChecker::check_trait,
    },
    PropertyRule {
        name: "size",
        kind: PropertyKind::Size,
        apply: PropertyChecker::check_size,
    },
    PropertyRule {
        name: "no_padding",
        kind: PropertyKind::NoPadding,
        apply: PropertyChecker::check_no_padding,
    },
    PropertyRule {
        name: "contain_no_type",
        kind: PropertyKind::ContainNoType,
        apply: PropertyChecker::check_contain_no_type,
    },
    PropertyRule {
        name: "no_raw_ptr",
        kind: PropertyKind::NoRawPtr,
        apply: PropertyChecker::check_no_raw_ptr,
    },
    PropertyRule {
        name: "no_internal_mut",
        kind: PropertyKind::NoInternalMut,
        apply: PropertyChecker::check_no_internal_mut,
    },
    PropertyRule {
        name: "uni_internal_mut",
        kind: PropertyKind::UniInternalMut,
        apply: PropertyChecker::check_uni_internal_mut,
    },
    PropertyRule {
        name: "atomic_update",
        kind: PropertyKind::AtomicUpdate,
        apply: PropertyChecker::check_atomic_update,
    },
    PropertyRule {
        name: "ref_send",
        kind: PropertyKind::RefSend,
        apply: PropertyChecker::check_ref_send,
    },
];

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
                PropertyKind::Align => expected_ty.is_some() && facts.aligned_ty == expected_ty,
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
                let Some(rule) = PROPERTY_RULES.iter().find(|r| r.kind == atom.kind) else {
                    return CheckResult::Unknown(UnknownReason::UnsupportedProperty);
                };
                crate::rap_debug!("property rule: {}", rule.name);
                let result = (rule.apply)(self, vm_state, query, property);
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
            if let Some(result) = self.check_numeric_disjunction(vm_state, query, property) {
                return result;
            }
        }
        CheckResult::disjunction_with_guards(property.disjuncts().iter().zip(results).map(
            |(disjunct, result)| {
                let false_guard = matches!(
                    disjunct.kind(),
                    Some(PropertyKind::Size | PropertyKind::Null | PropertyKind::Trait)
                );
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
