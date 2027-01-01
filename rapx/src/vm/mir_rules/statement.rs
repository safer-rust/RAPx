#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use rustc_abi::VariantIdx;
use rustc_middle::{
    mir::{
        AggregateKind, CopyNonOverlapping, Local, Operand, Place, ProjectionElem, Rvalue,
        Statement, StatementKind,
    },
    ty::TyKind,
};
use z3::ast::{Ast, Int};

use super::super::state::{AllocKind, MemoryContent, Provenance, ValueSource, VmExecutor, VmValue};
use super::eval_rvalue;
use crate::def_ids::type_ids;
use crate::util::mir_utils;

pub(crate) fn exec_assume<'tcx>(state: &mut VmExecutor<'tcx>, operand: &Operand<'tcx>) {
    let value = state.value_of_operand(operand);
    state.push_path_constraint(value.z3_term.eq(&state.int(0)).not());
}

pub(crate) fn refine_contract_method_const<'tcx>(
    state: &mut VmExecutor<'tcx>,
    statement: &Statement<'tcx>,
) {
    let StatementKind::Assign(assign) = &statement.kind else {
        return;
    };
    let (place, rvalue) = &**assign;
    if !place.projection.is_empty() {
        return;
    }
    let Rvalue::Use(Operand::Constant(constant), ..) = rvalue else {
        return;
    };
    let Ok(value) = constant.const_.eval(
        state.tcx,
        crate::compat::monomorphized_env(),
        rustc_span::DUMMY_SP,
    ) else {
        return;
    };
    let Some(bits) = value
        .try_to_scalar_int()
        .map(|scalar| scalar.to_bits(scalar.size()))
    else {
        return;
    };
    if let Some(mut assigned) = state.local_value(place.local).cloned()
        && let Some(term) = state.scalar_bits_term(assigned.ty, bits)
    {
        assigned.z3_term = term;
        state.set_local(place.local, assigned);
    }
}

pub(crate) fn exec_copy_nonoverlapping<'tcx>(
    state: &mut VmExecutor<'tcx>,
    copy: &CopyNonOverlapping<'tcx>,
) {
    let source = state.value_of_operand(&copy.src);
    let target = state.value_of_operand(&copy.dst);
    let count = state.value_of_operand(&copy.count);
    state.copy_memory_values(&source, &target, &count);
}

pub(crate) fn exec_set_discriminant<'tcx>(
    state: &mut VmExecutor<'tcx>,
    place: &Place<'tcx>,
    variant_index: VariantIdx,
) {
    let ty = place.ty(state.frame_body(), state.tcx).ty;
    let TyKind::Adt(adt, _) = ty.kind() else {
        state.record_unsupported("SetDiscriminant non-enum target");
        return;
    };
    if !adt.is_enum() {
        state.record_unsupported("SetDiscriminant target");
        return;
    }
    let Some(term) = state.variant_discriminant_term(ty, variant_index) else {
        state.record_unsupported("SetDiscriminant value");
        return;
    };
    state.ensure_local_allocation(place.local);
    let Some(location) = state.resolve_place(place) else {
        state.record_unsupported("SetDiscriminant storage");
        return;
    };
    if matches!(place.projection.first(), Some(ProjectionElem::Deref))
        && !state
            .local_value(place.local)
            .is_some_and(|ptr| ptr.facts.init && !ptr.facts.read_only)
    {
        state.record_unsupported("SetDiscriminant pointer");
        return;
    }
    let fields = &adt.variants()[variant_index].fields;
    prepare_variant_path(state, place, &location);
    let pending = state
        .load_value(location.id, location.root, &location.path)
        .is_some_and(|value| has_variant(value, &term));
    let complete = fields.is_empty()
        || pending
            && fields.iter().enumerate().all(|(index, _)| {
                let mut path = location.path.clone();
                path.push(index);
                state
                    .load_value(location.id, location.root, &path)
                    .is_some_and(|value| value.facts.init)
            });
    if !complete {
        state.record_unsupported("SetDiscriminant incomplete payload");
    }
    let mut value = VmValue::new(
        if fields.is_empty() {
            term.clone()
        } else {
            Int::fresh_const("enum_value")
        },
        ty,
    );
    value.source = ValueSource::KnownDiscriminant(term);
    value.facts.init = complete;
    state.write_location(&location, &value, !complete || fields.is_empty());
    // A nested tag cannot establish initialization of its siblings.
    if location.path.is_empty() {
        let content = state.content_mut(location.id);
        content.facts.init = complete;
        if !complete {
            content.facts.invalidated.invalidate_all();
        }
    }
}

fn has_variant(value: &VmValue<'_>, target: &Int) -> bool {
    let tag = match &value.source {
        ValueSource::PendingEnumVariant(tag) => Some(tag),
        _ => value.discriminant(),
    };
    tag.is_some_and(|tag| tag.eq(target).simplify().as_bool() == Some(true))
}

/// Initialize each enclosing variant before writing any of its descendants.
/// Walk from the root so a changed outer tag clears stale inner fields first.
fn prepare_variant_path<'tcx>(
    state: &mut VmExecutor<'tcx>,
    place: &Place<'tcx>,
    location: &crate::vm::memory::FieldLocation<'tcx>,
) {
    let count = place
        .projection
        .iter()
        .filter(|p| matches!(p.kind(), ProjectionElem::Downcast(..)))
        .count();
    // Earlier selectors came from the pointer borrow and are already active.
    let selectors = location.variants.iter().rev().take(count).rev();
    let types = place.iter_projections().filter_map(|(prefix, elem)| {
        matches!(elem, ProjectionElem::Downcast(..)).then_some(prefix)
    });
    for (&(depth, variant), prefix) in selectors.zip(types) {
        let ty = prefix.ty(state.frame_body(), state.tcx).ty;
        let Some(target) = state.variant_discriminant_term(ty, variant) else {
            state.record_unsupported("variant field discriminant");
            return;
        };
        let path = &location.path[..depth];
        if state
            .load_value(location.id, location.root, path)
            .is_some_and(|v| has_variant(v, &target))
        {
            continue;
        }
        let mut marker = VmValue::new(Int::fresh_const("pending_enum"), ty);
        marker.source = ValueSource::PendingEnumVariant(target);
        state.store_object_field(location.id, location.root, path, &marker);
    }
}

/// The place that an assignment copies, moves, or reborrows.
fn assigned_source<'a, 'tcx>(rvalue: &'a Rvalue<'tcx>) -> Option<&'a Place<'tcx>> {
    match rvalue {
        Rvalue::Use(Operand::Copy(source) | Operand::Move(source), ..)
        | Rvalue::WrapUnsafeBinder(Operand::Copy(source) | Operand::Move(source), _)
        | Rvalue::Cast(
            rustc_middle::mir::CastKind::Transmute,
            Operand::Copy(source) | Operand::Move(source),
            _,
        )
        | Rvalue::Cast(
            rustc_middle::mir::CastKind::PointerCoercion(
                rustc_middle::ty::adjustment::PointerCoercion::Unsize,
                _,
            ),
            Operand::Copy(source) | Operand::Move(source),
            _,
        )
        | Rvalue::CopyForDeref(source) => Some(source),
        Rvalue::Reborrow(_, _, source) => Some(source),
        _ => None,
    }
}

pub(crate) fn exec_assign<'tcx>(
    state: &mut VmExecutor<'tcx>,
    place: &Place<'tcx>,
    rvalue: &Rvalue<'tcx>,
) {
    if let Some(source) = assigned_source(rvalue)
        && matches!(source.projection.first(), Some(ProjectionElem::Deref))
        && let Some(pointee) = state
            .local_value(source.local)
            .and_then(|value| mir_utils::pointee_ty(value.ty))
    {
        state.materialize_typed_pointee_fields(source.local, pointee);
    }
    // Reading the pointee can leave alternatives, which all perform the assignment.
    state.for_each_alternative(|state| {
        // Borrowing a whole local preserves its current facts. Reasserting
        // its declared invariants could hide writes and fork every disjunction.
        // A projection may expose a pointee for the first time.
        let borrows_projection = place.projection.is_empty()
            && matches!(rvalue, Rvalue::Ref(_, _, source)
                if !source.projection.is_empty() && state.address_of_place(source).is_some());
        assign_rvalue(state, place, rvalue);
        if borrows_projection {
            let ty = state.frame_body().local_decls[place.local].ty;
            state.assert_pointee_struct_invariants(ty, place.local);
        }
    });
}

fn assign_rvalue<'tcx>(state: &mut VmExecutor<'tcx>, place: &Place<'tcx>, rvalue: &Rvalue<'tcx>) {
    let source_place = assigned_source(rvalue);
    let source_facts = source_place
        .and_then(|source| state.local_alloc_id(source.local))
        .map(|id| &state.content(id).facts);
    let uninit_source = source_facts.is_some_and(|facts| facts.may_be_uninit());
    let inner_uninit_source = source_facts.is_some_and(|facts| facts.inner_uninit);
    let (inner_uninit_aggregate, initialized_payload) = match rvalue {
        Rvalue::Aggregate(kind, _)
            if matches!(kind.as_ref(), AggregateKind::Adt(did, ..)
            if type_ids::is_maybe_uninit_type(*did)) =>
        {
            let payload = state
                .maybe_uninit_layout(place.ty(state.frame_body(), state.tcx).ty)
                .filter(|layout| super::rvalue::active_field(kind) == Some(layout.path[0]))
                .map(|layout| layout.inner);
            (payload.is_none(), payload)
        }
        _ => (false, None),
    };
    let initialized = !uninit_source && !inner_uninit_source && !inner_uninit_aggregate;
    let mut source_fields = source_place
        .map(|source| {
            if source.projection.len() == 1
                && matches!(source.projection[0], ProjectionElem::Deref)
                && let Some(pointer) = state.local_value(source.local)
            {
                let ty = source.ty(state.frame_body(), state.tcx).ty;
                let fields = state.array_element_fields_at_pointer(pointer, ty);
                if !fields.is_empty() {
                    return fields;
                }
            }
            let prefix = source
                .projection
                .iter()
                .filter_map(|projection| match projection.kind() {
                    ProjectionElem::Field(field, _) => Some(field.as_usize()),
                    _ => None,
                })
                .collect::<Vec<_>>();
            if !source.projection.iter().all(|projection| {
                matches!(
                    projection.kind(),
                    ProjectionElem::Field(..)
                        | ProjectionElem::Deref
                        | ProjectionElem::Downcast(..)
                        | ProjectionElem::UnwrapUnsafeBinder(..)
                )
            }) {
                return Vec::new();
            }
            // A dereferenced ADT pointer owns the pointee's fields, not the
            // fields of its pointer representation (for example, Box<T>).
            let deref_adt = matches!(source.projection.first(), Some(ProjectionElem::Deref))
                && matches!(
                    state.frame_body().local_decls[source.local].ty.kind(),
                    TyKind::Adt(..)
                );
            let local_fields = state
                .field_paths(source.local)
                .into_iter()
                .filter_map(|path| {
                    let rest = path
                        .strip_prefix(prefix.as_slice())
                        .filter(|rest| !rest.is_empty())?;
                    state
                        .field_value(source.local, &path)
                        .cloned()
                        .map(|value| (rest.to_vec(), value))
                })
                .collect::<Vec<_>>();
            if !deref_adt && !local_fields.is_empty() {
                return local_fields;
            }
            // A dereferenced source keeps its fields in the pointee allocation.
            let pointee_view = source
                .projection
                .first()
                .is_some_and(|proj| matches!(proj, ProjectionElem::Deref))
                .then(|| state.local_value(source.local))
                .flatten()
                .and_then(|pointer| {
                    let provenance = pointer.provenance.as_ref()?;
                    if provenance.offset.simplify().as_u64() != Some(0) {
                        return None;
                    }
                    let view_ty = mir_utils::pointee_ty(pointer.ty).or_else(|| {
                        deref_adt.then(|| source.ty(state.frame_body(), state.tcx).ty)
                    })?;
                    Some((provenance.alloc_id, view_ty))
                });
            if let Some((alloc_id, view_ty)) = pointee_view {
                state
                    .content(alloc_id)
                    .values
                    .iter()
                    .filter_map(|((ty, path), value)| {
                        if *ty != view_ty
                            || path.len() <= prefix.len()
                            || !path.starts_with(&prefix)
                        {
                            return None;
                        }
                        Some((path[prefix.len()..].to_vec(), value.clone()))
                    })
                    .collect::<Vec<_>>()
            } else {
                Vec::new()
            }
        })
        .unwrap_or_default();
    // Rebase fields from the active union member to the cast destination.
    if let Rvalue::Cast(rustc_middle::mir::CastKind::Transmute, operand, cast_ty) = rvalue
        && let Some(layout) = state.maybe_uninit_layout(state.value_of_operand(operand).ty)
        && !matches!(cast_ty.kind_ref(),
            TyKind::Adt(def, _) if type_ids::is_maybe_uninit_type(def.did()))
    {
        let prefix = if *cast_ty == layout.wrapper {
            &layout.path[..1]
        } else {
            &layout.path[..]
        };
        source_fields = source_fields
            .into_iter()
            .filter_map(|(path, value)| {
                let suffix = path.strip_prefix(prefix)?;
                (!suffix.is_empty()).then(|| (suffix.to_vec(), value))
            })
            .collect();
    }
    if place.projection.is_empty() && source_place.is_none_or(|source| source.local != place.local)
    {
        state.invalidate_indexed_array(place.local);
        state.invalidate_field_descendants(place.local, &[]);
    }
    if !place.projection.is_empty()
        && place.projection.iter().all(|projection| {
            matches!(
                projection.kind(),
                ProjectionElem::Field(..) | ProjectionElem::Downcast(..)
            )
        })
    {
        let path = place
            .projection
            .iter()
            .filter_map(|projection| match projection.kind() {
                ProjectionElem::Field(field, _) => Some(field.as_usize()),
                _ => None,
            })
            .collect::<Vec<_>>();
        if !path.is_empty() {
            state.invalidate_field_descendants(place.local, &path);
        }
    }
    let indexed_place = place.projection.iter().any(|p| {
        matches!(
            p,
            ProjectionElem::Index(_) | ProjectionElem::ConstantIndex { .. }
        )
    });
    let indirect_store = matches!(place.projection.as_ref(), [ProjectionElem::Deref])
        && match place.ty(state.frame_body(), state.tcx).ty.kind_ref() {
            TyKind::Tuple(..) => true,
            TyKind::Adt(def, _) => def.is_struct(),
            _ => false,
        };
    if indirect_store && let Rvalue::Use(Operand::Constant(c), ..) = rvalue {
        state.visit_const_fields(Vec::new(), &c.const_, |_, path, field| {
            source_fields.push((path, field))
        });
    }
    if (indexed_place || indirect_store)
        && let Rvalue::Aggregate(kind, operands) = rvalue
    {
        for (index, operand) in operands.iter().enumerate() {
            let index = super::rvalue::active_field(kind).unwrap_or(index);
            source_fields.push((vec![index], state.value_of_operand(operand)));
            if let Operand::Constant(c) = operand
                && !c.const_.ty().is_primitive()
            {
                state.visit_const_fields(vec![index], &c.const_, |_, path, field| {
                    source_fields.push((path, field))
                });
            }
            if let Some(source) = operand.place()
                && source.projection.is_empty()
            {
                for path in state.field_paths(source.local) {
                    if let Some(value) = state.field_value(source.local, &path).cloned() {
                        let mut full = vec![index];
                        full.extend(path);
                        source_fields.push((full, value));
                    }
                }
            }
        }
    }
    if initialized && let [ProjectionElem::Deref, fields @ ..] = &place.projection[..]
        && let Some(pointer) = state.local_value(place.local).cloned()
        && let Some(layout) = mir_utils::pointee_ty(pointer.ty)
            .and_then(|ty| state.maybe_uninit_layout(ty))
        && let Some(suffix) = layout.path.get(fields.len()..)
        && fields.iter().zip(layout.path).all(|(proj, expected)| {
            matches!(proj, ProjectionElem::Field(index, _) if index.as_usize() == expected)
        })
    {
        if suffix.is_empty() || source_fields.iter().any(|(path, value)| {
            path == suffix && value.ty == layout.inner && value.facts.init
        }) {
            state.mark_payload_write(&pointer, layout.inner);
        }
    }
    let mut value = eval_rvalue(state, place, rvalue);
    state.track_assignment(place, rvalue, &mut value);

    let has_deref = place
        .projection
        .iter()
        .any(|p| matches!(p.kind(), ProjectionElem::Deref));
    if has_deref
        && let Some(alloc_id) = state
            .local_value(place.local)
            .and_then(VmValue::provenance_alloc_id)
    {
        state.record_memory_use(alloc_id, place.local);
    }

    let indirect = matches!(place.projection.first(), Some(ProjectionElem::Deref));
    if !place.projection.is_empty() {
        // Resolve the full address once, including preceding pointer arithmetic.
        let address = state.address_of_place(place);
        let provenance = address.as_ref().and_then(|a| a.provenance.as_ref());
        let indexed = matches!(
            place.projection.last(),
            Some(ProjectionElem::Index(_) | ProjectionElem::ConstantIndex { .. })
        );
        if let Some(prov) = provenance {
            state.record_projected_store(prov, indexed, &value);
        }
        if !matches!(rvalue, Rvalue::Repeat(..))
            || super::rvalue::symbolic_repeat_target(state, place).is_none()
        {
            state.record_indexed_store(place, provenance, indexed, &value);
        }
        if let Some(pointer) = address
            && (indirect
                || indexed_place
                || matches!(place.projection.last(), Some(ProjectionElem::Field(..))))
        {
            let one = state.int(1);
            if initialized {
                state.mark_init_write(&pointer, pointer.ty, &one);
            } else {
                state.mark_uninit_write(&pointer, pointer.ty, &one);
            }
        }
    }
    value.facts.init = true;

    if indexed_place
        && !matches!(rvalue, Rvalue::Repeat(..))
        && (place
            .projection
            .iter()
            .any(|p| matches!(p, ProjectionElem::Field(..)))
            || matches!(
                value.ty.kind(),
                TyKind::Array(..) | TyKind::Adt(..) | TyKind::Tuple(..)
            ))
    {
        if initialized && state.write_indexed_maybe_uninit(place, &source_fields) {
            return;
        }
        state.write_projected_value(place, &[], value);
        source_fields.sort_by_key(|(path, _)| path.len());
        for (path, field) in source_fields {
            state.write_projected_value(place, &path, field);
        }
        return;
    }

    let projected = if place
        .projection
        .iter()
        .any(|p| matches!(p.kind(), ProjectionElem::Downcast(..)))
    {
        let Some(location) = state.resolve_place(place) else {
            state.record_unsupported("variant field storage");
            return;
        };
        if location
            .variants
            .last()
            .is_some_and(|(depth, _)| depth + 1 == location.path.len())
        {
            value.facts.init = match rvalue {
                Rvalue::Use(Operand::Constant(_), ..) => true,
                Rvalue::Use(Operand::Copy(source) | Operand::Move(source), ..) => {
                    state.value_of_place(source).is_some_and(|v| v.facts.init)
                }
                _ => false,
            };
        }
        prepare_variant_path(state, place, &location);
        Some(location)
    } else if indirect && matches!(place.projection.last(), Some(ProjectionElem::Field(..))) {
        state.heap_field_location(place, &value)
    } else {
        None
    };
    if let Some(mut location) = projected {
        state.clear_index_bounds(place.local);
        state.write_location(&location, &value, true);
        source_fields.sort_by_key(|(path, _)| path.len());
        let depth = location.path.len();
        for (path, field) in source_fields {
            location.path.truncate(depth);
            location.path.extend(path);
            state.write_location(&location, &field, true);
        }
        return;
    }

    if place.projection.is_empty() {
        // A container aggregate lives in the destination slot; its pointer field tracks the data allocation.
        if matches!(rvalue, Rvalue::Aggregate(..))
            && matches!(value.ty.kind(), TyKind::Adt(def, _) if def.is_struct())
            && state.container_ptr_field(value.ty).is_some()
            && value.provenance.is_none()
        {
            value.provenance = Some(Provenance {
                alloc_id: state.path_state.current_frame.local_alloc[&place.local],
                offset: state.int(0),
                offset_kind: None,
            });
        }
        state.set_local(place.local, value);
        // A whole-value copy or move also transfers the source slot's indexed contents.
        if let Rvalue::Use(Operand::Copy(source) | Operand::Move(source), ..) = rvalue
            && source.projection.is_empty()
            && source.local != place.local
            && let (Some(&src), Some(&dest)) = (
                state
                    .path_state
                    .current_frame
                    .local_alloc
                    .get(&source.local),
                state.path_state.current_frame.local_alloc.get(&place.local),
            )
        {
            let bytes = state.content(src).byte_array.clone();
            let written = state.content(src).byte_written.clone();
            let indexed = state.content(src).indexed_elements.clone();
            let indexed_modified = state.content(src).indexed_elements_modified;
            let prefix = state.content(src).copied_prefix.clone();
            let payload = state.initialized_payload_ty(source.local);
            let dest_content = state.content_mut(dest);
            if payload.is_some() {
                dest_content.facts.written_pointee_ty = payload;
            }
            dest_content.byte_array = bytes;
            dest_content.byte_written = written;
            dest_content.indexed_elements = indexed;
            dest_content.indexed_elements_modified = indexed_modified;
            dest_content.copied_prefix = prefix;
        }
        if initialized
            && let Some(&id) = state.path_state.current_frame.local_alloc.get(&place.local)
        {
            let facts = &mut state.content_mut(id).facts;
            facts.init = true;
            if initialized_payload.is_some() {
                facts.written_pointee_ty = initialized_payload;
            }
        }
        if uninit_source
            && let Some(id) = state.path_state.current_frame.local_alloc.get(&place.local)
        {
            state.content_mut(*id).facts.invalidated.invalidate_all();
        }
        if (inner_uninit_source || inner_uninit_aggregate)
            && let Some(&id) = state.path_state.current_frame.local_alloc.get(&place.local)
        {
            state.content_mut(id).facts.inner_uninit = true;
        }
        // On a whole-place move (`_3 = move _4`), the destination is a fresh
        // container slot: re-point its whole-value provenance from the source's
        // stack slot to its own, so `container_data_alloc` later reads the
        // destination's owning field (copied below) rather than the moved-out
        // source's (which is invalidated after the propagation).
        let moved_from = match rvalue {
            Rvalue::Use(operand, ..) | Rvalue::WrapUnsafeBinder(operand, _) => match operand {
                Operand::Move(p) if p.projection.is_empty() => Some(p.local),
                _ => None,
            },
            _ => None,
        };
        if let Some(src) = moved_from
            && let Some(&src_alloc) = state.path_state.current_frame.local_alloc.get(&src)
            && let Some(mut wv) = state.local_value(place.local).cloned()
            && wv
                .provenance
                .as_ref()
                .is_some_and(|p| p.alloc_id == src_alloc)
        {
            let dest_alloc = state.path_state.current_frame.local_alloc[&place.local];
            wv.provenance = Some(Provenance {
                alloc_id: dest_alloc,
                offset: state.int(0),
                offset_kind: None,
            });
            state.set_local(place.local, wv);
        }
        for (path, mut field) in source_fields {
            if matches!(rvalue, Rvalue::Reborrow(..))
                && path.len() == 1
                && let TyKind::Adt(adt, args) =
                    state.frame_body().local_decls[place.local].ty.kind()
                && !adt.is_enum()
                && let Some(field_def) = adt.non_enum_variant().fields.iter().nth(path[0])
            {
                field.ty = mir_utils::field_ty(state.tcx, field_def, args);
            }
            state.set_field_value(place.local, path, field);
        }
        // Invalidate the moved-out source's owner-field provenance *after* the
        // field propagation, so a later `Owning` check does not treat the source
        // as a second owner while the destination kept the pointer.
        if let Some(src) = moved_from {
            state.invalidate_owner_field(src);
        }
    } else if !has_deref {
        let field_indices: Vec<usize> = place
            .projection
            .iter()
            .filter_map(|p| match p.kind() {
                ProjectionElem::Field(idx, _) => Some(idx.as_usize()),
                _ => None,
            })
            .collect();
        if !field_indices.is_empty() {
            state.clear_index_bounds(place.local);
            state.set_field_value(place.local, field_indices.clone(), value);
            for (path, field) in source_fields {
                let mut full = field_indices.clone();
                full.extend(path);
                state.set_field_value(place.local, full, field);
            }
        }
    } else {
        // Deref projection (`(*ptr).field = val`): resolve the referent local and
        // write the field there, so `&mut self` setters (`set_len`, `clear`, …)
        // actually update the referent's materialized fields instead of being
        // silently dropped.
        //
        // A pure `*ptr = val` (no trailing Field) still must NOT overwrite the
        // pointer local — writing through a pointer should not reassign the
        // pointer variable.
        let mut proj = place.projection.iter();
        if matches!(proj.next().map(|p| p.kind()), Some(ProjectionElem::Deref)) {
            let field_indices: Vec<usize> = proj
                .filter_map(|p| match p.kind() {
                    ProjectionElem::Field(idx, _) => Some(idx.as_usize()),
                    _ => None,
                })
                .collect();
            if field_indices.is_empty() {
                let pointed = state.local_value(place.local).cloned();
                if let Some(pointed) = pointed {
                    let written_ty = value.ty;
                    let fully_initialized = value.facts.init;
                    let byte_buffer = pointed.provenance_alloc_id().filter(|&id| {
                        matches!(
                            state.alloc(id).kind,
                            AllocKind::Slice { .. }
                                | AllocKind::External { len: Some(_), .. }
                                | AllocKind::Allocator { .. }
                        ) && state.alloc(id).element_ty.as_ty() == Some(state.tcx.types.u8)
                    });
                    if indirect_store
                        && state.write_integer_fields(
                            &pointed,
                            written_ty,
                            &source_fields,
                            initialized,
                        )
                    {
                        return;
                    }
                    let wrote_object = state.write_through_pointer(&pointed, Vec::new(), value);
                    let enum_target = pointed.provenance.as_ref().filter(|prov| {
                        wrote_object
                            && written_ty.is_enum()
                            && prov.offset.simplify().as_u64() == Some(0)
                            && state.alloc(prov.alloc_id).element_ty.as_ty() == Some(written_ty)
                            && matches!(state.alloc(prov.alloc_id).kind, AllocKind::Object)
                    });
                    for (path, field) in source_fields {
                        if let Some(prov) = enum_target {
                            state.store_object_field(prov.alloc_id, written_ty, &path, &field);
                            continue;
                        }
                        state.write_through_pointer(&pointed, path.clone(), field.clone());
                        if wrote_object && let Some(id) = byte_buffer {
                            state.store_value(id, written_ty, path, field);
                        }
                    }
                    // A whole-object write through a reinterpreted byte buffer
                    // establishes the type at this address, without changing
                    // the element type of the entire allocation.
                    if wrote_object
                        && fully_initialized
                        && mir_utils::pointee_ty(pointed.ty) == Some(written_ty)
                        && pointed
                            .provenance
                            .as_ref()
                            .is_some_and(|prov| prov.offset.simplify().as_u64() == Some(0))
                        && let Some(alloc_id) = pointed.provenance_alloc_id()
                    {
                        state.content_mut(alloc_id).facts.written_pointee_ty = Some(written_ty);
                    }
                }
                return;
            } else {
                let has_local_field = state.field_value(place.local, &field_indices).is_some();
                let pointed = state.local_value(place.local).cloned();
                let mut writes = vec![(field_indices.clone(), value)];
                for (path, field) in source_fields {
                    let mut full = field_indices.clone();
                    full.extend(path);
                    writes.push((full, field));
                }
                for (path, field) in writes {
                    if has_local_field {
                        state.write_local_path(place.local, path.clone(), field.clone());
                    }
                    if let Some(pointed) = &pointed {
                        state.write_through_pointer(pointed, path, field);
                    }
                }
            }
        }
    }
}

pub(crate) fn exec_storage_live<'tcx>(state: &mut VmExecutor<'tcx>, local: Local) {
    // A new lifetime must not revive pointers into the ended allocation.
    if state
        .local_alloc_id(local)
        .is_some_and(|id| state.alloc(id).dead)
    {
        state.path_state.current_frame.local_alloc.remove(&local);
    }
    state.ensure_local_allocation(local);
    let alloc_id = state.path_state.current_frame.local_alloc[&local];
    *state.content_mut(alloc_id) = MemoryContent::default();
    state.alloc_mut(alloc_id).dead = false;
}

pub(crate) fn exec_storage_dead<'tcx>(state: &mut VmExecutor<'tcx>, local: Local) {
    if let Some(alloc_id) = state.local_alloc_id(local) {
        state.alloc_mut(alloc_id).dead = true;
    }
}

impl<'tcx> VmExecutor<'tcx> {
    /// Record byte-level values when assigning to a place with projections.
    /// This handles patterns like `buf[i] = 0u8` (nul-store) and `arr[i] = val`.
    fn record_projected_store(
        &mut self,
        provenance: &Provenance,
        indexed: bool,
        value: &VmValue<'tcx>,
    ) {
        self.invalidate_dropped_values(provenance, value.ty, Some(1));
        if indexed {
            self.write_integer_bytes(provenance.alloc_id, &provenance.offset, value);
        }
        let Some(byte_offset) = provenance.offset.simplify().as_u64() else {
            return;
        };
        let alloc_id = provenance.alloc_id;
        let value_ty = value.ty;
        if self.known_size_of_ty(value_ty).is_some_and(|size| size > 0) {
            // A partial store cannot establish initialization of its siblings.
            if byte_offset == 0
                && self.alloc(alloc_id).element_ty.as_ty() == Some(value_ty)
                && matches!(self.alloc(alloc_id).kind, AllocKind::Object)
                && self.alloc(alloc_id).slice_len().is_none()
                && value.facts.init
            {
                self.content_mut(alloc_id).facts.init = true;
            }
            if byte_offset == 0
                && self.alloc(alloc_id).element_ty.as_ty().is_some_and(|ty| {
                    matches!(ty.kind(), rustc_middle::ty::TyKind::Adt(def, args)
                        if type_ids::is_maybe_uninit_type(def.did())
                        && args.first().and_then(|arg| arg.as_type()) == Some(value_ty))
                })
            {
                self.content_mut(alloc_id).facts.written_pointee_ty = Some(value_ty);
            }

            let is_u8_write = matches!(
                value_ty.kind(),
                rustc_middle::ty::TyKind::Uint(rustc_middle::ty::UintTy::U8)
            );

            if !indexed && is_u8_write {
                self.byte_write(alloc_id, &provenance.offset, &value.z3_term);
            }
        }
    }

    /// Track indexed element values skipped by `record_projected_store`.
    fn record_indexed_store(
        &mut self,
        place: &Place<'tcx>,
        provenance: Option<&Provenance>,
        indexed: bool,
        value: &VmValue<'tcx>,
    ) {
        let index_count = place
            .projection
            .iter()
            .filter(|projection| {
                matches!(
                    projection.kind(),
                    rustc_middle::mir::ProjectionElem::Index(_)
                        | rustc_middle::mir::ProjectionElem::ConstantIndex { .. }
                )
            })
            .count();
        let slice_root = matches!(
            self.frame_body().local_decls[place.local]
                .ty
                .peel_refs()
                .kind(),
            TyKind::Slice(..)
        );
        let pointer_value = matches!(value.ty.kind(), TyKind::RawPtr(..) | TyKind::Ref(..));
        let array_ty = place.ty(self.frame_body(), self.tcx).ty;
        if indexed
            && let Some((alloc_id, index)) =
                provenance.and_then(|p| self.indexed_target_at(p, array_ty))
            && (slice_root
                || index_count > 1
                || pointer_value
                || self.content(alloc_id).indexed_elements_modified)
        {
            self.store_resolved_element(alloc_id, index, value.clone());
            if index_count > 1 || pointer_value {
                return;
            }
        }
        let mut element_ty = array_ty;
        let mut array_depth = 0;
        while let rustc_middle::ty::TyKind::Array(inner, _) = element_ty.kind_ref() {
            element_ty = *inner;
            array_depth += 1;
        }
        if array_depth > 0
            && matches!(
                element_ty.kind(),
                rustc_middle::ty::TyKind::RawPtr(..)
                    | rustc_middle::ty::TyKind::Ref(..)
                    | rustc_middle::ty::TyKind::Int(..)
                    | rustc_middle::ty::TyKind::Uint(..)
                    | rustc_middle::ty::TyKind::Bool
                    | rustc_middle::ty::TyKind::Char
                    | rustc_middle::ty::TyKind::Float(..)
            )
            && let Some(provenance) = provenance
        {
            if let Some(element_size) = self.known_size_of_ty(element_ty).filter(|size| *size != 0)
            {
                let (alloc_id, offset) =
                    self.storage_location(provenance.alloc_id, &provenance.offset);
                let start = offset.div(&self.int(element_size));
                let count = self.size_sym(array_ty).div(self.int(element_size));
                let end = Int::add(&[&start, &count]);
                self.invalidate_element_range(alloc_id, &start, &end);
                return;
            }
        }
        if place.projection.len() == 1
            && let rustc_middle::mir::ProjectionElem::Index(index_local) = place.projection[0]
            && let rustc_middle::ty::TyKind::Array(elem_ty, _) =
                self.frame_body().local_decls[place.local].ty.kind_ref()
            && *elem_ty == value.ty
        {
            let array_ty = self.frame_body().local_decls[place.local].ty;
            let index = self
                .local_value(index_local)
                .and_then(|v| v.z3_term.simplify().as_u64())
                .and_then(|v| usize::try_from(v).ok());
            if let Some(index) = index {
                if let Some(alloc_id) = self.local_alloc_id(place.local) {
                    self.content_mut(alloc_id)
                        .values
                        .retain(|(ty, path), _| *ty != array_ty || path.first() != Some(&index));
                }
                if matches!(
                    value.ty.kind(),
                    rustc_middle::ty::TyKind::Int(_)
                        | rustc_middle::ty::TyKind::Uint(_)
                        | rustc_middle::ty::TyKind::Bool
                        | rustc_middle::ty::TyKind::Char
                ) {
                    self.set_field_value(place.local, vec![index], value.clone());
                }
            } else {
                let index_term = self.local_value(index_local).map(|v| v.z3_term.clone());
                let length = match array_ty.kind() {
                    rustc_middle::ty::TyKind::Array(_, length) => {
                        length.try_to_target_usize(self.tcx)
                    }
                    _ => None,
                };
                let elements = length.and_then(|length| {
                    (0..length)
                        .map(|element| self.field_value(place.local, &[element as usize]).cloned())
                        .collect::<Option<Vec<_>>>()
                });
                if let (Some(index_term), Some(elements)) = (index_term, elements)
                    && matches!(
                        value.ty.kind(),
                        rustc_middle::ty::TyKind::Int(_)
                            | rustc_middle::ty::TyKind::Uint(_)
                            | rustc_middle::ty::TyKind::Bool
                            | rustc_middle::ty::TyKind::Char
                    )
                {
                    for (element, old) in elements.into_iter().enumerate() {
                        let selected = index_term.eq(&self.int(element as u64));
                        let updated =
                            VmValue::new(selected.ite(&value.z3_term, &old.z3_term), value.ty);
                        self.set_field_value(place.local, vec![element], updated);
                    }
                } else {
                    self.path_state.diagnostics.mark_unsupported();
                    if let Some(alloc_id) = self.local_alloc_id(place.local) {
                        self.content_mut(alloc_id)
                            .values
                            .retain(|(ty, path), _| *ty != array_ty || path.is_empty());
                    }
                }
            }
        }
    }
}
