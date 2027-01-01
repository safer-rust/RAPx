//! Checkers for aliasing, write permissions and ownership.

use crate::compat::MirTerminatorExt as _;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::contract::{Property, PropertyArg};
use crate::def_ids::type_ids;
use crate::proof::alias::{VmAliasResult, check_alias_vm};
use crate::proof::result::{CheckResult, UnknownReason};
use crate::util::mir_utils;
use crate::vm::origin::VmOriginKind;
use crate::vm::query_context::QueryContext;
use crate::vm::state::{AllocId, VmExecutor, VmValue};
use rustc_middle::{
    mir::{Operand, ProjectionElem, Rvalue, StatementKind},
    ty::TyKind,
};

use safety_tags::ownership::{Origin, Ownership, Storage};
use safety_tags::spec::{Owning, PtrFrom};

use super::PropertyChecker;

impl PropertyChecker {
    /// Check write permission for the requested range, including interior mutability.
    pub(super) fn check_writable<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let Some(value) = self.target_value(vm_state, query, property) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let (ty, count) = match property.args() {
            [_, PropertyArg::Ty(ty), rest @ ..] => {
                (Some(vm_state.instantiate_callsite_ty(query, *ty)), rest)
            }
            [_, rest @ ..] => (None, rest),
            _ => return CheckResult::Unknown(UnknownReason::UnsupportedProperty),
        };
        let count = match count {
            [] => None,
            [arg] => {
                let Some(n) = self.resolve_arg_term(vm_state, query, arg) else {
                    return CheckResult::Unknown(UnknownReason::Unimplemented);
                };
                Some(n)
            }
            _ => return CheckResult::Unknown(UnknownReason::UnsupportedProperty),
        };
        CheckResult::from_evidence(
            vm_state.permits_write_as(&value, ty, count.as_ref(), query.caller),
        )
    }

    /// Prove that a raw pointer came from an owner of the declared type on this path.
    pub(super) fn check_ptr_from<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let Some(args) = safety_tags::spec::PtrFromArgs::from_property(property) else {
            return CheckResult::Unknown(UnknownReason::UnsupportedProperty);
        };
        let Some(owner) = query
            .callee
            .and_then(|did| crate::util::name::get_adt_self_ty(vm_state.tcx, did))
            .and_then(|ty| ty.ty_adt_def())
        else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        if args
            .t
            .ty_adt_def()
            .is_none_or(|expected| expected.did() != owner.did())
        {
            return CheckResult::Unknown(UnknownReason::UnsupportedProperty);
        }
        let Some(value) = args
            .p
            .expr()
            .and_then(|p| vm_state.callsite_contract_target_expr(&query.args, p))
        else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let value = vm_state.resolve_pointer_provenance(value);
        let shares = vm_state.ownership_share(&value, owner.did());
        if PtrFrom::check(shares, || {
            query.callee.is_some_and(|did| {
                crate::analysis::dataflow::pointer_effect::reconstructed_owner(vm_state.tcx, did)
                    .is_some()
            })
        }) {
            CheckResult::ProvedByRule
        } else {
            CheckResult::Failed
        }
    }

    pub(super) fn check_alias<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let Some(target) =
            safety_tags::spec::AliasArgs::from_property(property).and_then(|args| args.p.expr())
        else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        match check_alias_vm(vm_state, query, target) {
            VmAliasResult::Proved => CheckResult::ProvedByRule,
            VmAliasResult::Failed(reason) => {
                crate::rap_debug!("Alias conflict: {reason}");
                CheckResult::Failed
            }
            VmAliasResult::Unknown => CheckResult::Unknown(UnknownReason::Unimplemented),
        }
    }

    pub(super) fn check_owning<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let Some(value) = safety_tags::spec::OwningArgs::from_property(property)
            .and_then(|args| args.target().expr())
            .and_then(|p| vm_state.callsite_contract_target_expr(&query.args, p))
        else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let value = vm_state.resolve_pointer_provenance(value);
        // `p` may be a pointer just derived from an owner (`Box::into_raw` /
        // `as_mut_ptr`), whose term still points at the owner's address but whose
        // own provenance slot is empty. Fall back to the owner's field provenance.
        let alloc_id = value.provenance_alloc_id().or_else(|| {
            vm_state
                .find_local_by_address(&value.z3_term)
                .and_then(|owner| vm_state.owner_ptr_field(owner))
                .and_then(|v| v.provenance_alloc_id())
        });
        let Some(alloc_id) = alloc_id else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        CheckResult::from_evidence(Owning::check(
            vm_state.allocation_is_dead(alloc_id),
            || false,
            || Self::ownership_evidence(vm_state, query, property, &value, alloc_id),
        ))
    }

    fn ownership_evidence<'tcx>(
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
        value: &VmValue<'tcx>,
        alloc_id: AllocId,
    ) -> (Ownership, bool) {
        let origin = vm_state.resolve_origin(value);
        let target_place = property.target_place();
        let arg_place = target_place
            .and_then(|place| match place.base {
                crate::contract::PlaceBase::Arg(n) => query.args.get(n),
                _ => None,
            })
            .and_then(mir_utils::operand_mir_place);
        let owning_invariant_field = arg_place.and_then(|arg_place| {
            let tree =
                crate::analysis::dataflow::alias_tree::AliasTree::build(vm_state.tcx, query.caller);
            let (root, fields) = tree.resolve_local_to_root(arg_place.local);
            let field = fields.first().copied().or_else(|| {
                arg_place
                    .projection
                    .iter()
                    .find_map(|projection| match projection {
                        rustc_middle::mir::ProjectionElem::Field(index, _) => {
                            Some(index.as_usize())
                        }
                        _ => None,
                    })
            })?;
            let root_ty =
                vm_state.frame_body().local_decls[rustc_middle::mir::Local::from_usize(root)].ty;
            let root_ty = match root_ty.kind_ref() {
                rustc_middle::ty::TyKind::Ref(_, inner, _) => *inner,
                _ => root_ty,
            };
            let rustc_middle::ty::TyKind::Adt(adt, _) = root_ty.kind() else {
                return None;
            };
            Some((adt.did(), field))
        });
        let owns_field_by_invariant = owning_invariant_field.is_some_and(|(adt_id, field)| {
            crate::contract::attr::get_struct_invariants_from_annotation(vm_state.tcx, adt_id)
                .iter()
                .any(|p| {
                    p.kind() == Some(crate::contract::PropertyKind::Owning)
                        && p.target_place().is_some_and(|place| {
                            place
                                .projections
                                .iter()
                                .find_map(|projection| match projection {
                                    crate::contract::ContractProjection::Field {
                                        index, ..
                                    } => Some(*index),
                                    _ => None,
                                })
                                == Some(field)
                        })
                })
        });
        let storage = if vm_state.alloc(alloc_id).is_raw_storage() {
            Storage::Raw
        } else if vm_state.local_allocations().any(|(_, id)| id == alloc_id) {
            Storage::Local
        } else {
            Storage::Internal
        };
        let owner_origin = match origin.as_ref().map(|o| o.kind) {
            None => Origin::Unresolved,
            Some(VmOriginKind::RawPtr | VmOriginKind::SharedRef | VmOriginKind::Unknown) => {
                Origin::RawOrShared
            }
            Some(VmOriginKind::MutRef) => Origin::MutableBorrow,
            Some(VmOriginKind::Adt(def_id)) => Origin::Owner {
                standard: type_ids::is_std_box(def_id)
                    || type_ids::is_std_vec(def_id)
                    || type_ids::is_std_cstring(def_id),
            },
        };
        // Owning(p): p is the sole carrier of *p's ownership. A live `needs_drop`
        // owner whose buffer aliases `alloc_id` means a second owner will drop the
        // same allocation — a double free. The reconstructed owner (the call's
        // destination) is not a violation, so exclude it.
        // A return invariant checks the value in _0 itself, just as a call
        // contract checks the newly constructed owner in its destination.
        let dest_local = query.destination.or_else(|| {
            target_place
                .filter(|p| p.base == crate::contract::PlaceBase::Return)
                .map(|_| rustc_middle::mir::RETURN_PLACE)
        });
        let live = crate::analysis::dataflow::liveness::live_locals_at(
            vm_state.tcx,
            query.caller,
            query.block,
            // `Owning` fires at a call terminator; scan the whole block so a
            // `StorageDead` of a consumed parameter (`Box::into_raw(value)`) in
            // the same block still counts as dead.
            usize::MAX,
            true,
            true,
        );
        let typing_env = rustc_middle::ty::TypingEnv::non_body_analysis(vm_state.tcx, query.caller);
        let competing_owner = vm_state.local_allocations().any(|(local, _)| {
            Some(local) != dest_local
                && live.contains(&local)
                && vm_state.frame_body().local_decls[local]
                    .ty
                    .needs_drop(vm_state.tcx, typing_env)
                && vm_state.field_paths(local).into_iter().any(|path| {
                    vm_state
                        .field_value(local, &path)
                        .and_then(|val| val.provenance_alloc_id())
                        == Some(alloc_id)
                })
        });
        let matches_owning_precondition = vm_state
            .alloc(alloc_id)
            .owning
            .as_ref()
            .is_some_and(|owner| owner == &value.z3_term);
        let declared_field_owner = origin.as_ref().is_some_and(|origin| {
            vm_state
                .local_value(origin.local)
                .is_some_and(|local| local.z3_term == value.z3_term)
                && owning_field_source(vm_state.tcx, query.caller, origin.local)
        });
        let facts = Ownership {
            storage,
            origin: owner_origin,
            field_invariant: owns_field_by_invariant,
            declared_owner: matches_owning_precondition || declared_field_owner,
            manually_drop: query
                .callee
                .is_some_and(|id| crate::def_ids::other_api::is_manually_drop(vm_state.tcx, id)),
        };
        (facts, competing_owner)
    }
}

fn owning_field_source(
    tcx: rustc_middle::ty::TyCtxt<'_>,
    caller: rustc_hir::def_id::DefId,
    local: rustc_middle::mir::Local,
) -> bool {
    let body = tcx.optimized_mir(caller);
    let mut source = None;
    let mut written_fields = Vec::new();
    for block in body.basic_blocks.iter() {
        if let rustc_middle::mir::TerminatorKind::Call { destination, .. } =
            &block.rapx_terminator().kind
            && destination.local == local
            && destination.projection.is_empty()
        {
            return false;
        }
        for statement in &block.statements {
            let StatementKind::Assign(assign) = &statement.kind else {
                continue;
            };
            let (destination, rvalue) = &**assign;
            if let [ProjectionElem::Deref, ProjectionElem::Field(field, _)] =
                destination.projection.as_ref()
                && let TyKind::RawPtr(inner, _) | TyKind::Ref(_, inner, _) =
                    body.local_decls[destination.local].ty.kind()
                && let TyKind::Adt(adt, _) = inner.kind()
            {
                written_fields.push((adt.did(), field.as_usize()));
            }
            if destination.local != local || !destination.projection.is_empty() {
                continue;
            }
            if source.is_some() {
                return false;
            }
            let Rvalue::Use(Operand::Copy(place), _) = rvalue else {
                return false;
            };
            let [ProjectionElem::Deref, ProjectionElem::Field(field, _)] =
                place.projection.as_ref()
            else {
                return false;
            };
            let owner_ty = match body.local_decls[place.local].ty.kind_ref() {
                TyKind::RawPtr(inner, _) | TyKind::Ref(_, inner, _) => *inner,
                _ => return false,
            };
            let TyKind::Adt(adt, _) = owner_ty.kind() else {
                return false;
            };
            source = Some((adt.did(), field.as_usize()));
        }
    }
    let Some((adt_id, field)) = source else {
        return false;
    };
    if written_fields.contains(&(adt_id, field)) {
        return false;
    }
    let invariants = crate::contract::attr::get_struct_invariants_from_annotation(tcx, adt_id);
    [
        crate::contract::PropertyKind::Allocated,
        crate::contract::PropertyKind::Typed,
        crate::contract::PropertyKind::Owning,
    ]
    .into_iter()
    .all(|kind| {
        invariants.iter().any(|property| {
            property.kind() == Some(kind) && property.target_place().is_some_and(|place| {
                matches!(
                    place.projections.first(),
                    Some(crate::contract::ContractProjection::Field { index }) if *index == field
                )
            })
        })
    })
}
