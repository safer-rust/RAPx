//! ValidCString property checking for the symbolic VM.

use crate::contract::MirBase as _;
use rustc_middle::mir::{Local, Operand};
use safety_tags::{spec::ValidCString, strings::CStrMode};
use z3::{
    Solver,
    ast::{Ast, Bool, Int},
};

use crate::contract::{ContractExpr, PlaceBase, Property};
use crate::proof::result::{CheckResult, UnknownReason};
use crate::util::mir_utils;
use crate::vm::query_context::QueryContext;
use crate::vm::state::{AllocId, VmExecutor};

use super::PropertyChecker;

/// Only use MIR bytes from the operand named by the contract.
fn target_local(query: &QueryContext<'_>, target: &ContractExpr<'_>) -> Option<Local> {
    let index = match target {
        ContractExpr::Const(index) => usize::try_from(*index).ok()?,
        ContractExpr::Place(place) if place.projections.is_empty() => match place.base {
            PlaceBase::Arg(index) => index,
            PlaceBase::Local(_) => return Some(place.base.to_local()),
            PlaceBase::Return => return query.destination,
        },
        _ => return None,
    };
    match query.args.get(index)? {
        Operand::Copy(p) | Operand::Move(p) if p.projection.is_empty() => Some(p.local),
        _ => None,
    }
}

impl PropertyChecker {
    pub(super) fn check_valid_cstr<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let solver = Solver::new();
        vm_state.assert_all(&solver);
        let Some(args) = safety_tags::spec::ValidCStringArgs::from_property(property) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let Some(target) = args.target().expr() else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let Some(input) = args.input(|n| self.resolve_operand_term(vm_state, query, n)) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let mode = input.mode();
        let requested = input.length();
        if requested.is_some_and(|n| vm_state.path_implies(&n.eq(vm_state.int(0)))) {
            return if mode.valid(&[]) {
                CheckResult::ProvedByRule
            } else {
                CheckResult::Failed
            };
        }
        let Some(value) = vm_state
            .callsite_contract_target_expr(&query.args, target)
            .or_else(|| vm_state.local_value(target_local(query, target)?).cloned())
        else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let start = value
            .provenance
            .as_ref()
            .map(|p| p.offset.clone())
            .unwrap_or_else(|| vm_state.int(0));
        let allocation = value
            .provenance_alloc_id()
            .map(|id| vm_state.container_data_alloc(id, value.ty).unwrap_or(id));
        if let Some(id) = allocation
            && let Some(valid) = ValidCString::check_range(
                vm_state,
                vm_state.allocation_is_dead(id),
                &start,
                &input,
                &vm_state.content(id).facts.cstr_trusted,
                |condition| vm_state.path_implies(&condition),
            )
        {
            return CheckResult::from_evidence(valid);
        }
        let Some(offset) =
            Self::path_unique_u64(&solver, &start).and_then(|n| usize::try_from(n).ok())
        else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        if let Some(alloc_id) = allocation {
            let len = requested
                .cloned()
                .unwrap_or_else(|| vm_state.allocation_size(alloc_id) - &start);
            if let Some(result) =
                self.check_cstr_bytes(vm_state, &solver, alloc_id, offset, &len, mode)
            {
                return result;
            }
        }

        // MIR constants describe the original buffer. Only inspect the requested range.
        let valid = |bytes: &[u8]| {
            let suffix = bytes.get(offset..)?;
            let selected = match mode {
                CStrMode::Prefix => suffix,
                CStrMode::Exact | CStrMode::Payload => {
                    let n = requested.and_then(|n| Self::path_unique_u64(&solver, n))?;
                    suffix.get(..usize::try_from(n).ok()?)?
                }
            };
            Some(mode.valid(selected))
        };
        if let Some(local) = target_local(query, target) {
            let body = vm_state.frame_body();
            let mut sources =
                mir_utils::collect_all_const_bytes_worklist(vm_state.tcx, body, local);
            if sources.is_empty()
                && let Some(bytes) = mir_utils::const_bytes_for_local(vm_state.tcx, body, local)
            {
                sources.push(bytes);
            }
            if !sources.is_empty() {
                let mut complete = true;
                for bytes in sources {
                    match valid(&bytes) {
                        Some(false) => return CheckResult::Failed,
                        None => complete = false,
                        Some(true) => {}
                    }
                }
                if complete {
                    return CheckResult::ProvedByRule;
                }
            }
        }
        CheckResult::Unknown(UnknownReason::Unimplemented)
    }

    fn check_cstr_bytes<'tcx>(
        &self,
        vm: &VmExecutor<'tcx>,
        solver: &Solver,
        id: AllocId,
        start: usize,
        len: &Int,
        mode: CStrMode,
    ) -> Option<CheckResult> {
        let pairs = vm.alloc_byte_values(id);
        let size = Self::path_unique_u64(solver, len).and_then(|n| usize::try_from(n).ok());
        if size == Some(0) {
            return Some(if mode.valid(&[]) {
                CheckResult::ProvedByRule
            } else {
                CheckResult::Failed
            });
        }
        let mut nuls = Vec::new();
        let mut contiguous = true;
        for (offset, term) in pairs {
            let Some(i) = offset.checked_sub(start) else {
                continue;
            };
            if size.is_some_and(|n| i >= n) {
                break;
            }
            contiguous &= i == nuls.len();
            let nul = term.eq(&vm.int(0)).simplify();
            if mode == CStrMode::Prefix && contiguous && nul.as_bool() == Some(true) {
                return Some(CheckResult::ProvedByRule);
            }
            nuls.push((i, nul));
        }
        if !contiguous || Some(nuls.len()) != size {
            // Partial byte evidence can disprove an exact-length contract.
            if mode != CStrMode::Prefix && !nuls.is_empty() {
                let mut violations = Vec::with_capacity(nuls.len());
                for (i, nul) in nuls {
                    let end = vm.int(u64::try_from(i).ok()?.checked_add(1)?);
                    violations.push(ValidCString::violation(vm, mode, &end, len, nul)?);
                }
                let invalid = Bool::or(&violations.iter().collect::<Vec<_>>());
                solver.push();
                solver.assert(&invalid);
                let failed = crate::solver::check(solver) == z3::SatResult::Sat;
                solver.pop(1).expect("solver scope was pushed");
                if failed {
                    return Some(CheckResult::Failed);
                }
            }
            return None;
        }
        let valid = mode
            .condition(nuls.into_iter().map(|(_, nul)| nul), Bool::from_bool(false))
            .simplify();
        match valid.as_bool() {
            Some(true) => Some(CheckResult::ProvedByRule),
            Some(false) => Some(CheckResult::Failed),
            None => Some(crate::proof::query::check_negated(solver, &valid.not())),
        }
    }
}
