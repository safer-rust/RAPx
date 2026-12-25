//! Checkers for `Typed` and `Size`.
//!
//! `Typed` matches an allocation's `element_ty` (or a field at the provenance
//! offset) against the expected type; `Size` checks `sized`/`unsized`/exact
//! size assertions.

use super::util::maybe_uninit_inner;
use crate::analysis::dataflow::call_write;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::contract::{PlaceBase, Property, PropertyArg};
use crate::def_ids::lang_api::{self, LangItem};
use crate::proof::result::{CheckResult, UnknownReason};
use crate::util::mir_utils;
use crate::vm::query_context::QueryContext;
use crate::vm::state::VmExecutor;
use rustc_middle::mir::{ProjectionElem, Rvalue, StatementKind};
use rustc_middle::ty::{Ty, TyKind};
use safety_tags::spec::{
    Allocated, ElementCount, PayloadAccess, Size, StoredType, Typed, TypedFacts,
};
use z3::{
    SatResult, Solver,
    ast::{Ast, Int},
};

use super::PropertyChecker;

/// A model supplies only a candidate. Keep it only when no other value is
/// possible on this path, so a lower bound never becomes an exact count.
fn resolve_count(vm: &VmExecutor<'_>, count: &Int) -> (ElementCount, Int) {
    let count = count.simplify();
    let exact = count.as_u64().or_else(|| {
        let solver = Solver::new();
        vm.assert_path_constraints(&solver);
        let candidate = crate::solver::model(&solver)?
            .eval(&count, true)?
            .as_u64()?;
        solver.assert(&count.eq(candidate).not());
        (crate::solver::check(&solver) == SatResult::Unsat).then_some(candidate)
    });
    match exact {
        Some(0) => (ElementCount::Zero, vm.int(0)),
        Some(1) => (ElementCount::One, vm.int(1)),
        Some(n) => (ElementCount::Many, vm.int(n)),
        None if vm.path_implies(&count.gt(1)) => (ElementCount::Many, count),
        None => (ElementCount::Unknown, count),
    }
}

/// Recover a field selected directly in MIR when a generic aggregate has no
/// concrete layout. Follow only borrows in the call block, never pointer casts
/// or arithmetic. A pointer's declared target type alone is insufficient.
fn projected_field_type<'tcx>(
    vm: &VmExecutor<'tcx>,
    query: &QueryContext<'tcx>,
    property: &Property<'tcx>,
    stored: Ty<'tcx>,
) -> Option<Ty<'tcx>> {
    query.callee?;
    let target = property.target_place()?;
    let PlaceBase::Arg(index) = target.base else {
        return None;
    };
    if !target.projections.is_empty() {
        return None;
    }
    let mut local = query.args.get(index)?.place()?.as_local()?;
    let body = vm.frame_body();
    for statement in body.basic_blocks[query.block].statements.iter().rev() {
        let StatementKind::Assign(assignment) = &statement.kind else {
            continue;
        };
        let (dest, rvalue) = &**assignment;
        if dest.local != local {
            continue;
        }
        dest.as_local()?;
        let (Rvalue::Ref(_, _, place) | Rvalue::RawPtr(_, place)) = rvalue else {
            return None;
        };
        match place.projection.as_ref() {
            [ProjectionElem::Deref] => local = place.local,
            [ProjectionElem::Deref, ProjectionElem::Field(_, field_ty)] => {
                let parent = mir_utils::pointee_ty(body.local_decls[place.local].ty)?;
                return (parent == stored).then_some(*field_ty);
            }
            _ => return None,
        }
    }
    None
}

impl PropertyChecker {
    pub(super) fn check_typed<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let Some(value) = self.target_value(vm_state, query, property) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let value_elem_ty = match value.ty.kind_ref() {
            TyKind::RawPtr(inner, _) | TyKind::Ref(_, inner, _) => *inner,
            _ => value.ty,
        };
        let allocation = value.provenance_alloc_id();
        let offset = value
            .provenance
            .as_ref()
            .and_then(|prov| prov.offset.simplify().as_u64());
        let access = self.memory_access(vm_state, query, property);
        if allocation.is_some() && access.is_none() {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        }
        let (count, bytes) = match access {
            Some((ty, n)) => {
                let (count, n) = resolve_count(vm_state, &n);
                (count, Some(vm_state.access_bytes(&value, ty, n).simplify()))
            }
            None => (ElementCount::Unknown, None),
        };
        let size = allocation.map(|id| vm_state.allocation_size(id).simplify());
        let extent = size
            .as_ref()
            .and_then(Int::as_u64)
            .zip(bytes.as_ref().and_then(Int::as_u64));
        let expected = property.try_type_arg_at(1).unwrap_or(value_elem_ty);
        let is_write_target =
            call_write::write_target_arg(vm_state.tcx, query.callee).is_some_and(|arg| {
                property
                    .target_place()
                    .is_some_and(|place| place.base == PlaceBase::Arg(arg))
            });
        let expected_ty = vm_state.instantiate_callsite_ty(query, expected);

        let stored = || {
            let id = allocation?;
            let ty = vm_state.alloc(id).element_ty.as_ty()?;
            let stored_ty = self.resolve_ty_params(vm_state, query, ty);
            let ty = if matches!(stored_ty.kind(), TyKind::Param(_)) {
                vm_state.instantiate_callsite_ty(query, stored_ty)
            } else {
                stored_ty
            };
            let content = vm_state.content(id);
            let written = content.facts.written_pointee_ty;
            // Reads describe the stored slot. Writes use the instantiated target.
            let (slot, access) = if is_write_target {
                (
                    ty,
                    PayloadAccess::Write {
                        raw_pointer: matches!(value.ty.kind(), TyKind::RawPtr(..)),
                    },
                )
            } else {
                (
                    stored_ty,
                    PayloadAccess::Read {
                        uninitialized: content.facts.inner_uninit,
                    },
                )
            };
            Some(StoredType {
                ty,
                aggregate: matches!(ty.kind(), TyKind::Adt(..)),
                payload: maybe_uninit_inner(slot),
                access,
                written,
                pointer_target: match ty.kind_ref() {
                    TyKind::RawPtr(inner, _) => Some(*inner),
                    _ => None,
                },
                element_target: content.element_facts.target_ty,
            })
        };
        let field_initialized = |ty: Ty<'tcx>| {
            let TyKind::Adt(def, args) = ty.kind() else {
                return None;
            };
            if !def.is_struct() {
                return None;
            }
            let Some(layout) = mir_utils::layout_of_ty(vm_state.tcx, query.caller, ty) else {
                return (projected_field_type(vm_state, query, property, ty) == Some(expected_ty))
                    .then_some(value.facts.init);
            };
            let offset = offset?;
            for (i, field) in def.non_enum_variant().fields.iter().enumerate() {
                if layout.fields.offset(i).bytes() != offset {
                    continue;
                }
                let field_ty = mir_utils::field_ty(vm_state.tcx, field, args);
                if field_ty == expected_ty {
                    return Some(value.facts.init);
                }
                if let TyKind::Adt(wrapper, args) = field_ty.kind()
                    && !wrapper.is_enum()
                    && (lang_api::matches(vm_state.tcx, wrapper.did(), LangItem::ManuallyDrop)
                        || lang_api::matches(vm_state.tcx, wrapper.did(), LangItem::UnsafeCell))
                    && args.first().and_then(|arg| arg.as_type()) == Some(expected_ty)
                {
                    return Some(vm_state.content(allocation?).facts.init);
                }
            }
            None
        };
        CheckResult::from_evidence(Typed::check(TypedFacts {
            expected: expected_ty,
            sequence_element: match expected_ty.kind_ref() {
                TyKind::Slice(e) | TyKind::Array(e, _) => Some(*e),
                _ => None,
            },
            accepts_uninit: Self::ty_is_maybe_uninit(expected_ty),
            initialized: value.facts.init,
            for_each: property.for_each().is_some(),
            allocated: allocation.is_some(),
            count,
            offset,
            extent,
            symbolic_range: &|| {
                let offset = &value.provenance.as_ref()?.offset;
                let fits = Allocated::covers(
                    vm_state,
                    &vm_state.int(0),
                    size.as_ref()?,
                    offset,
                    bytes.as_ref()?,
                );
                if vm_state.path_implies(&fits) {
                    Some(true)
                } else if vm_state.path_implies(&fits.not()) {
                    Some(false)
                } else {
                    None
                }
            },
            recorded: &|| {
                property.args().len() <= 2
                    && allocation.is_some_and(|id| {
                        value.provenance.as_ref().is_some_and(|prov| {
                            vm_state
                                .content(id)
                                .typed_facts
                                .contains(&(prov.offset.clone(), expected_ty))
                        })
                    })
            },
            stored: &stored,
            field_initialized: &field_initialized,
            matching_fields: &|ty| {
                let TyKind::Adt(def, args) = ty.kind() else {
                    return None;
                };
                if !def.is_struct() || !vm_state.content(allocation?).facts.init {
                    return None;
                }
                let layout = mir_utils::layout_of_ty(vm_state.tcx, query.caller, ty)?;
                let width = vm_state.known_size_of_ty(expected_ty)?;
                let offsets = def
                    .non_enum_variant()
                    .fields
                    .iter()
                    .enumerate()
                    .filter(|(_, field)| {
                        mir_utils::field_ty(vm_state.tcx, field, args) == expected_ty
                    })
                    .map(|(i, _)| layout.fields.offset(i).bytes())
                    .collect();
                Some((width, offsets))
            },
            all_bits_valid: &|| Self::all_bit_patterns_valid(expected_ty),
            aligned: &|| {
                Self::value_aligned_to(vm_state, &value, vm_state.align_of_ty(expected_ty).max(1))
            },
            sizes: &|| {
                vm_state
                    .known_size_of_ty(value_elem_ty)
                    .zip(vm_state.known_size_of_ty(expected_ty))
            },
        }))
    }

    pub(super) fn ty_is_maybe_uninit(ty: Ty<'_>) -> bool {
        crate::def_ids::strips_to_maybe_uninit(ty)
    }

    pub(super) fn check_size<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let Some(ty) = property.try_type_arg_at(0) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        // Resolve a generic `T` to the call-site concrete type (e.g. `Box<i32>`
        // for `drop_in_place::<Box<i32>>`), so `Size(T, 0)` is decided rather
        // than left `Unknown` and dragged through `ValidPtr`'s `Size || Deref`.
        let resolved_ty = vm_state.instantiate_callsite_ty(query, ty);

        match property.args().last() {
            Some(PropertyArg::Ident(id)) => {
                let bytes = if self.is_generic_ty(resolved_ty) {
                    None
                } else {
                    vm_state.known_size_of_ty(resolved_ty)
                };
                let dynamic = matches!(
                    resolved_ty.kind(),
                    TyKind::Slice(_) | TyKind::Str | TyKind::Dynamic(..)
                );
                match Size::check_keyword(id, bytes, dynamic) {
                    Some(true) => CheckResult::ProvedByRule,
                    Some(false) => CheckResult::Failed,
                    None => CheckResult::Unknown(UnknownReason::Unimplemented),
                }
            }
            Some(arg @ (PropertyArg::Expr(_) | PropertyArg::ForEach(_))) => {
                let Some(expected) = self.resolve_arg_term(vm_state, query, arg) else {
                    return CheckResult::Unknown(UnknownReason::Unimplemented);
                };
                // A cached symbolic layout must still fit every known field.
                // Rule out impossible sizes before sending a disjunction to SMT.
                if let TyKind::Adt(adt, args) = resolved_ty.kind_ref()
                    && adt.is_struct()
                    && let Some(bytes) = expected.simplify().as_u64()
                    && vm_state.known_size_of_ty(resolved_ty).is_none()
                    && !Size::check_fields(
                        bytes,
                        adt.non_enum_variant().fields.iter().map(|field| {
                            vm_state.known_size_of_ty(mir_utils::field_ty(
                                vm_state.tcx,
                                field,
                                args,
                            ))
                        }),
                    )
                {
                    return CheckResult::Failed;
                }
                let Some(actual) = vm_state.contract_type_size(resolved_ty) else {
                    return CheckResult::Unknown(UnknownReason::Unimplemented);
                };
                let equal = Size::bytes(vm_state, &actual, &expected);
                if let Some(matches) = equal.simplify().as_bool() {
                    return if matches {
                        CheckResult::ProvedByRule
                    } else {
                        CheckResult::Failed
                    };
                }

                // A symbolic size may satisfy both branches. Only a forced
                // mismatch rules out this alternative of a guarded contract.
                let solver = Solver::new();
                vm_state.assert_all(&solver);
                solver.push();
                solver.assert(&equal.not());
                let proved = crate::solver::check(&solver);
                solver.pop(1).expect("solver scope was pushed");
                if proved == SatResult::Unsat {
                    return CheckResult::ProvedBySmt;
                }
                solver.assert(&equal);
                match crate::solver::check(&solver) {
                    SatResult::Unsat => CheckResult::Failed,
                    SatResult::Sat => CheckResult::Unknown(UnknownReason::Unimplemented),
                    SatResult::Unknown => CheckResult::Unknown(UnknownReason::from_solver(&solver)),
                }
            }
            _ => CheckResult::Unknown(UnknownReason::Unimplemented),
        }
    }

    pub(super) fn check_no_padding<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let Some(ty) = property.try_type_arg_at(0) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let ty = vm_state.instantiate_callsite_ty(query, ty);
        CheckResult::from_evidence(self.type_has_no_padding(vm_state, ty))
    }

    /// Conservative "no padding" test: `Some(true)` when the type definitely has
    /// no padding bytes, `Some(false)` when it definitely does, `None` when it
    /// cannot be determined (generic / enum / union / opaque).
    fn type_has_no_padding<'tcx>(&self, vm_state: &VmExecutor<'tcx>, ty: Ty<'tcx>) -> Option<bool> {
        let tcx = vm_state.tcx;
        if self.is_generic_ty(ty) {
            return None;
        }
        match ty.kind_ref() {
            TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::Uint(_)
            | TyKind::Float(_)
            | TyKind::RawPtr(..)
            | TyKind::Ref(..)
            | TyKind::FnPtr(..)
            | TyKind::Never => Some(true),
            TyKind::Array(elem, len) => {
                safety_tags::spec::NoPadding::check_array(len.try_to_target_usize(tcx), || {
                    self.type_has_no_padding(vm_state, *elem)
                })
            }
            TyKind::Tuple(elems) => safety_tags::spec::NoPadding::check_fields(
                vm_state.known_size_of_ty(ty),
                elems.iter().map(|elem| {
                    (
                        vm_state.known_size_of_ty(elem),
                        self.type_has_no_padding(vm_state, elem),
                    )
                }),
            ),
            TyKind::Adt(adt, args) if adt.is_struct() => {
                safety_tags::spec::NoPadding::check_fields(
                    vm_state.known_size_of_ty(ty),
                    adt.non_enum_variant().fields.iter().map(|field| {
                        let elem = mir_utils::field_ty(tcx, field, args);
                        (
                            vm_state.known_size_of_ty(elem),
                            self.type_has_no_padding(vm_state, elem),
                        )
                    }),
                )
            }
            _ => None,
        }
    }
}
