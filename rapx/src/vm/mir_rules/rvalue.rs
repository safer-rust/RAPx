#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use rustc_abi::FieldIdx;
use rustc_hir::def_id::DefId;
use rustc_index::IndexVec;
use rustc_middle::{
    mir::{AggregateKind, BinOp, CastKind, Operand, Place, ProjectionElem, UnOp},
    ty::{Ty, TyKind, adjustment::PointerCoercion},
};
use z3::ast::{Ast, Bool, Int};

use super::super::integer::{IntLayout, binop_with_overflow, signed_div_rem};

use super::super::state::{
    ARRAY_INDEX_MAX, AllocId, AllocKind, Provenance, ValueFacts, ValueSource, VmExecutor, VmValue,
};

use crate::def_ids::type_ids;
use crate::util::{mir_scan, mir_utils};

pub(crate) fn eval_use<'tcx>(
    state: &mut VmExecutor<'tcx>,
    place: &Place<'tcx>,
    operand: &Operand<'tcx>,
) -> VmValue<'tcx> {
    if let Operand::Constant(constant) = operand
        && let rustc_middle::mir::Const::Unevaluated(uneval, _) = constant.const_
        && let Some(ty) = uneval.args.types().next()
    {
        if mir_utils::is_sized_type_property(state.tcx, uneval.def, "SIZE")
            || mir_utils::is_sized_type_property(state.tcx, uneval.def, "IS_ZST")
        {
            // `value_of_operand` reads the path's size cache. Seed it before
            // the first generic layout constant so later uses share one term.
            state.size_sym(ty);
        } else if mir_utils::is_sized_type_property(state.tcx, uneval.def, "ALIGN") {
            state.align_sym(ty);
        }
    }
    if let Operand::Constant(constant) = operand
        && let Some((static_id, _)) = mir_scan::static_pointer(state.tcx, constant)
        && state.tcx.is_mutable_static(static_id)
        && !state.tcx.is_foreign_item(static_id)
    {
        state.materialize_mutable_static(static_id);
        return state.value_of_operand(operand);
    }
    let mut val = state.value_of_operand(operand);
    if let rustc_middle::mir::Operand::Constant(c) = operand
        && place.projection.is_empty()
    {
        state.materialize_const_adt(place.local, &c.const_);
    }
    state.try_materialize_const_bytes(&mut val, operand);
    if let Operand::Constant(_) = operand
        && let Some(bytes) = mir_utils::const_operand_bytes(state.tcx, operand)
    {
        val.source = ValueSource::ConstBytes(bytes);
    }
    constrain_layout_constant(state, operand, &val);
    state.apply_recursive_const(operand, &val);
    val
}

/// Constrain symbolic MIR alignment to at least 1 and size to at least 0.
fn constrain_layout_constant<'tcx>(
    state: &mut VmExecutor<'tcx>,
    operand: &Operand<'tcx>,
    val: &VmValue<'tcx>,
) {
    let Operand::Constant(constant) = operand else {
        return;
    };
    let text = format!("{:?}", constant.const_);
    let minimum = if text.starts_with("AlignOf(") {
        1
    } else if text.starts_with("SizeOf(") {
        0
    } else {
        return;
    };
    state.push_path_constraint(val.z3_term.ge(&state.int(minimum)));
}

pub(crate) fn eval_ref<'tcx>(
    state: &mut VmExecutor<'tcx>,
    dest_place: &Place<'tcx>,
    place: &Place<'tcx>,
) -> VmValue<'tcx> {
    let dest_ty = dest_place.ty(state.frame_body(), state.tcx).ty;
    if let Some(addr) = state.address_of_place(place) {
        if place
            .projection
            .iter()
            .any(|projection| matches!(projection.kind(), ProjectionElem::Field(..)))
            && let Some(value) = state.value_of_place(place)
            && let Some(alloc_id) = value.provenance_alloc_id()
        {
            state.record_memory_use(alloc_id, place.local);
        }
        if let Some(provenance) = &addr.provenance {
            state.record_memory_use(provenance.alloc_id, place.local);
            state.record_typed_value_use(provenance, addr.ty, place.local);
        }
        let alloc_align = state.alloc_align_of(&addr);
        let has_deref = place
            .projection
            .iter()
            .any(|p| matches!(p.kind(), rustc_middle::mir::ProjectionElem::Deref));
        let src_ty = state.frame_body().local_decls[place.local].ty;
        let is_raw_ptr_source = matches!(src_ty.kind(), rustc_middle::ty::TyKind::RawPtr(_, _));
        let is_slice_ref = if let rustc_middle::ty::TyKind::Ref(_, inner, _) = dest_ty.kind() {
            matches!(inner.kind(), rustc_middle::ty::TyKind::Slice(_))
        } else {
            false
        };
        let is_slice_ref_from_raw = is_slice_ref && is_raw_ptr_source && has_deref;
        let src_in_bounds = if is_slice_ref_from_raw {
            addr.provenance.is_some()
        } else {
            state
                .local_value(place.local)
                .is_some_and(|v| v.facts.in_bounds)
        };
        // An empty slice (`&[]` from `align_to`'s `offset > len` / ZST branch)
        // is built as `&*dangling`: the dangling raw pointer (`NonNull::dangling`)
        // is aligned to the *element* type, but its provenance here may reuse
        // `self`'s allocation (whose align is that of `T`).  Record the element
        // type's alignment so `check_align` can discharge it.
        let slice_elem_align = if is_slice_ref_from_raw {
            if let rustc_middle::ty::TyKind::Ref(_, inner, _) = dest_ty.kind() {
                if let rustc_middle::ty::TyKind::Slice(elem) = inner.kind_ref() {
                    let a = state.align_sym(*elem);
                    if a.simplify().as_u64() != Some(1) {
                        Some(a)
                    } else {
                        None
                    }
                } else {
                    None
                }
            } else {
                None
            }
        } else {
            None
        };
        // A reference formed without a raw-pointer dereference is aligned to
        // its pointee type, even when its backing allocation's alignment is unknown.
        let ref_align = match dest_ty.kind_ref() {
            TyKind::Ref(_, pointee, _)
                if !mir_scan::place_has_raw_deref(state.frame_body(), place) =>
            {
                Some(state.align_sym(*pointee))
            }
            _ => None,
        };
        let mut val = VmValue {
            z3_term: addr.z3_term,
            ty: dest_ty,
            provenance: addr.provenance,
            facts: ValueFacts {
                non_null: true,
                read_only: addr.facts.read_only,
                interior_mutability_scopes: addr.facts.interior_mutability_scopes,
                init: true,
                in_bounds: src_in_bounds,
                index_bounds: None,
                align_n: slice_elem_align.or(ref_align).or(alloc_align),
                dangling: false,
                received: false,
                into_raw_id: if matches!(
                    dest_ty.kind(),
                    TyKind::Ref(_, _, rustc_middle::ty::Mutability::Mut)
                ) {
                    addr.facts.into_raw_id
                } else {
                    None
                },
                read_by: None,
            },
            source: match state.local_value(place.local).map(|value| &value.source) {
                // `&*p` keeps the length of `p`, also when the pointee type is an
                // associated type such as `SliceIndex::Output`.
                Some(ValueSource::SliceLen(len))
                    if has_deref && (is_slice_ref || place.projection.len() == 1) =>
                {
                    ValueSource::SliceLen(len.clone())
                }
                _ => {
                    let fields: Vec<_> = place
                        .projection
                        .iter()
                        .filter_map(|projection| match projection.kind() {
                            rustc_middle::mir::ProjectionElem::Field(field, _) => {
                                Some(field.as_usize())
                            }
                            _ => None,
                        })
                        .collect();
                    if fields.is_empty() {
                        if has_deref {
                            match state.local_value(place.local).map(|value| &value.source) {
                                Some(ValueSource::FieldBorrow { base, fields }) => {
                                    ValueSource::FieldBorrow {
                                        base: *base,
                                        fields: fields.clone(),
                                    }
                                }
                                _ => ValueSource::None,
                            }
                        } else {
                            ValueSource::None
                        }
                    } else {
                        ValueSource::FieldBorrow {
                            base: place.local,
                            fields,
                        }
                    }
                }
            },
        };
        if let TyKind::Ref(_, inner, rustc_hir::Mutability::Not) = dest_ty.kind_ref()
            && inner.is_enum()
            && let Some(value) = state.value_of_place(place)
            && value.ty == *inner
            && let Some(discriminant) = value.discriminant()
        {
            val.source = ValueSource::BorrowedDiscriminant(discriminant.clone());
        }
        let len = state.len_from_value(&val);
        state.restrict_shared_writes(dest_ty, &val.z3_term, len, &mut val.facts);
        state.propagate_byte_values_to_ref(place, &val);
        state.propagate_field_values_to_ref(place, dest_place.local);
        // Expose the freshly-created reference's provenance before asserting
        // the pointee struct's `#[rapx::invariant]`s: the invariant predicates
        // (`ValidNum(len <= CAPACITY)` on `&LeafNode`) resolve their field
        // places through the pointee allocation, which needs `dest_place`'s
        // provenance to be live (`exec_assign` only stores `val` afterwards).
        state.set_local(dest_place.local, val.clone());
        state.assert_pointee_struct_invariants(dest_ty, dest_place.local);
        val
    } else {
        let term = Int::fresh_const("ref_addr");
        let mut facts = ValueFacts {
            non_null: true,
            init: true,
            ..Default::default()
        };
        state.restrict_shared_writes(dest_ty, &term, None, &mut facts);
        // MIR match guards borrow a downcast payload before the arm reads it.
        // An opaque variant offset does not make that shared integer change.
        let source = match dest_ty.kind_ref() {
            TyKind::Ref(_, ty, rustc_hir::Mutability::Not)
                if ty.is_integral()
                    && place
                        .projection
                        .iter()
                        .any(|p| matches!(p, ProjectionElem::Downcast(..))) =>
            {
                state
                    .value_of_place(place)
                    .filter(|value| value.ty == *ty)
                    .map_or(ValueSource::None, |value| {
                        ValueSource::BorrowedInteger(value.z3_term)
                    })
            }
            _ => ValueSource::None,
        };
        VmValue {
            z3_term: term,
            ty: dest_ty,
            provenance: None,
            facts,
            source,
        }
    }
}

pub(crate) fn eval_raw_ptr<'tcx>(
    state: &mut VmExecutor<'tcx>,
    dest_place: &Place<'tcx>,
    place: &Place<'tcx>,
) -> VmValue<'tcx> {
    let dest_ty = dest_place.ty(state.frame_body(), state.tcx).ty;
    // Taking the raw address of a dereferenced symbol preserves that pointer.
    if matches!(&place.projection[..], [ProjectionElem::Deref])
        && let Some(pointer) = state.local_value(place.local)
        && matches!(pointer.source, ValueSource::ExternalStatic(_))
    {
        let mut pointer = pointer.clone();
        pointer.ty = dest_ty;
        return pointer;
    }
    if let Some(addr) = state.address_of_place(place) {
        let alloc_align = state.alloc_align_of(&addr);
        let source_align = (place.projection.len() == 1
            && matches!(place.projection[0], ProjectionElem::Deref))
        .then(|| {
            state
                .local_value(place.local)
                .and_then(|value| value.facts.align_n.clone())
        })
        .flatten();
        let source_in_bounds = state
            .local_value(place.local)
            .is_some_and(|v| v.facts.in_bounds);
        VmValue {
            z3_term: addr.z3_term,
            ty: dest_ty,
            provenance: addr.provenance,
            facts: ValueFacts {
                non_null: true,
                read_only: addr.facts.read_only,
                interior_mutability_scopes: addr.facts.interior_mutability_scopes,
                in_bounds: source_in_bounds,
                into_raw_id: if addr.facts.read_only {
                    None
                } else {
                    addr.facts.into_raw_id
                },
                align_n: source_align.or(alloc_align),
                ..Default::default()
            },
            source: ValueSource::None,
        }
    } else {
        let term = Int::fresh_const("rawptr_addr");
        VmValue {
            z3_term: term,
            ty: dest_ty,
            provenance: None,
            facts: ValueFacts {
                non_null: true,
                read_only: state
                    .local_value(place.local)
                    .is_some_and(|value| value.facts.read_only),
                interior_mutability_scopes: state
                    .local_value(place.local)
                    .map(|value| value.facts.interior_mutability_scopes.clone())
                    .unwrap_or_default(),
                ..Default::default()
            },
            source: ValueSource::None,
        }
    }
}

pub(crate) fn eval_binary_op<'tcx>(
    state: &mut VmExecutor<'tcx>,
    dest_place: &Place<'tcx>,
    op: BinOp,
    pair: &(Operand<'tcx>, Operand<'tcx>),
) -> VmValue<'tcx> {
    let (lhs_op, rhs_op) = pair;
    let dest_ty = dest_place.ty(state.frame_body(), state.tcx).ty;

    let lhs = state.value_of_operand(lhs_op);
    let rhs = state.value_of_operand(rhs_op);
    // `Offset(ptr, count)` is the MIR lowering of `ptr.add(count)`/`ptr.sub(count)`
    // (via `intrinsics::offset`): pointer arithmetic in *element* units. Model it
    // with the same stride/provenance/align precision as pointer addition
    // effect, so inlined pointer arithmetic keeps `ValidPtr`/`Align` dischargeable.
    if op == BinOp::Offset {
        // Use the base pointer's pointee type. Its allocation may contain a
        // different type after a pointer cast, so that type cannot supply the stride.
        let pointee = mir_utils::pointee_ty(lhs.ty);
        let stride = pointee.and_then(|p| {
            let (_, s) = mir_utils::type_layout(
                state.tcx,
                state.path_state.current_frame.current_def_id,
                p,
            )?;
            if s == 0 && mir_utils::ty_has_type_param(p) {
                None
            } else {
                Some(s)
            }
        });
        state.apply_pointer_add(dest_place.local, &lhs, &rhs, stride, false);
        return state
            .local_value(dest_place.local)
            .cloned()
            .expect("pointer arithmetic must assign its destination");
    }
    if matches!(
        op,
        BinOp::AddWithOverflow | BinOp::SubWithOverflow | BinOp::MulWithOverflow
    ) {
        // Checked MIR arithmetic returns a machine result and a separate flag.
        // Neither field carries the operands' pointer or comparison metadata.
        if let TyKind::Tuple(fields) = dest_ty.kind()
            && fields.len() == 2
            && fields[0] == lhs.ty
            && fields[0] == rhs.ty
            && fields[1] == state.tcx.types.bool
            && dest_place.projection.is_empty()
            && let Some(layout) = state.integer_layout(fields[0])
        {
            let result = binop_with_overflow(layout, op, &lhs.z3_term, &rhs.z3_term);
            let mut value = VmValue::new(result.value, fields[0]);
            value.facts.init = true;
            if matches!(op, BinOp::AddWithOverflow | BinOp::SubWithOverflow)
                && !matches!(&rhs.source, ValueSource::ExposedAddress { .. })
                && matches!(&lhs.source, ValueSource::ExposedAddress { .. })
            {
                value.source = lhs.source.clone();
            }
            state.set_field_value(dest_place.local, vec![0], value);
            let mut overflow =
                VmValue::new(result.overflow.ite(&state.int(1), &state.int(0)), fields[1]);
            overflow.facts.init = true;
            state.set_field_value(dest_place.local, vec![1], overflow);
            // Like ordinary tuples, the aggregate has a placeholder term;
            // only its scalar fields participate in numeric reasoning.
            return VmValue::new(Int::fresh_const("overflow_tuple"), dest_ty);
        }
        state.record_unsupported("checked arithmetic destination");
        return VmValue::new(Int::fresh_const("checked_arithmetic"), dest_ty);
    }
    if matches!(lhs.ty.kind(), TyKind::Float(_)) || matches!(rhs.ty.kind(), TyKind::Float(_)) {
        // Integer comparisons do not preserve IEEE floating-point ordering.
        state.record_unsupported("floating-point binary operation");
        return VmValue::new(Int::fresh_const("float_binary"), dest_ty);
    }
    let bitwise_bool = matches!(lhs.ty.kind(), TyKind::Bool)
        && matches!(op, BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor);
    if let Some(layout) = state.integer_layout(lhs.ty).or_else(|| {
        bitwise_bool.then_some(IntLayout {
            signed: false,
            bits: 1,
        })
    }) {
        let term = match op {
            BinOp::Div | BinOp::Rem => {
                let nonzero = rhs.z3_term.eq(&state.int(0)).not();
                let defined = if layout.signed {
                    let overflow = Bool::and(&[
                        &lhs.z3_term.eq(&layout.min()),
                        &rhs.z3_term.eq(&Int::from_i64(-1)),
                    ]);
                    Bool::and(&[&nonzero, &overflow.not()])
                } else {
                    nonzero
                };
                let (quotient, remainder) = if layout.signed {
                    signed_div_rem(&lhs.z3_term, &rhs.z3_term)
                } else {
                    (
                        lhs.z3_term.div(&rhs.z3_term),
                        lhs.z3_term.modulo(&rhs.z3_term),
                    )
                };
                let normal = if op == BinOp::Div {
                    quotient
                } else {
                    remainder
                };
                // MIR Assert constrains the normal successor. Do not silently
                // assume definedness here if that control-flow fact is absent.
                Some(defined.ite(&normal, &Int::fresh_const("undefined_div_rem")))
            }
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                Some(layout.bitwise(op, &lhs.z3_term, &rhs.z3_term))
            }
            BinOp::Shl | BinOp::Shr | BinOp::ShlUnchecked | BinOp::ShrUnchecked => {
                let valid = Bool::and(&[
                    &rhs.z3_term.ge(&state.int(0)),
                    &rhs.z3_term.lt(&state.int(u64::from(layout.bits))),
                ]);
                if !state.path_implies(&valid) {
                    state.record_unsupported("shift amount outside operand width");
                    return VmValue::new(Int::fresh_const("shift"), dest_ty);
                }
                Some(layout.shift(op, &lhs.z3_term, &rhs.z3_term))
            }
            _ => None,
        };
        if let Some(term) = term {
            let mut value = VmValue::new(term.simplify(), dest_ty);
            value.source = ValueSource::BinaryOp {
                lhs: mir_utils::operand_place(lhs_op),
                rhs: mir_utils::operand_place(rhs_op),
                op,
            };
            return value;
        }
    }
    if matches!(
        op,
        BinOp::Div
            | BinOp::Rem
            | BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::BitXor
            | BinOp::Shl
            | BinOp::Shr
            | BinOp::ShlUnchecked
            | BinOp::ShrUnchecked
    ) {
        state.record_unsupported("numeric operand layout");
        return VmValue::new(Int::fresh_const("numeric"), dest_ty);
    }
    let raw_term = state.eval_binary_term(op, &lhs.z3_term, &rhs.z3_term);
    let term = if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
        state.wrap_integer_term(lhs.ty, &raw_term)
    } else {
        raw_term
    };
    let provenance = state.provenance_for_address_arithmetic(op, &lhs, &rhs, &term);
    let invariants = state.facts_for_binary_op(op, &lhs, &rhs);
    let lhs_pk = mir_utils::operand_place(lhs_op);
    let rhs_pk = mir_utils::operand_place(rhs_op);
    // Carry the direct boolean condition alongside the ite-encoded result so
    // `switchInt`/`Assert` can record a precise path condition (e.g.
    // `offset <= len - 16`) instead of `ite(cond, 1, 0) != 0`, which the SMT
    // solver often fails to unfold.
    let cmp_cond = state
        .pointer_index_comparison(op, &lhs, &rhs)
        .or_else(|| match op {
            BinOp::Le => Some(lhs.z3_term.le(&rhs.z3_term)),
            BinOp::Lt => Some(lhs.z3_term.lt(&rhs.z3_term)),
            BinOp::Ge => Some(lhs.z3_term.ge(&rhs.z3_term)),
            BinOp::Gt => Some(lhs.z3_term.gt(&rhs.z3_term)),
            BinOp::Eq => Some(lhs.z3_term.eq(&rhs.z3_term)),
            BinOp::Ne => Some(lhs.z3_term.eq(&rhs.z3_term).not()),
            _ => None,
        });
    VmValue {
        z3_term: term,
        ty: dest_ty,
        provenance,
        facts: invariants,
        source: match cmp_cond {
            Some(cond) => ValueSource::Comparison {
                lhs: lhs_pk,
                rhs: rhs_pk,
                op,
                cond,
            },
            None => ValueSource::BinaryOp {
                lhs: lhs_pk,
                rhs: rhs_pk,
                op,
            },
        },
    }
}

pub(crate) fn eval_unary_op<'tcx>(
    state: &mut VmExecutor<'tcx>,
    dest_place: &Place<'tcx>,
    op: UnOp,
    operand: &Operand<'tcx>,
) -> VmValue<'tcx> {
    let dest_ty = dest_place.ty(state.frame_body(), state.tcx).ty;
    let val = state.value_of_operand(operand);
    if let Some(layout) = state.integer_layout(val.ty) {
        let term = match op {
            UnOp::Not => Some(layout.bitnot(&val.z3_term)),
            UnOp::Neg => Some(layout.wrap(&(-val.z3_term.clone()))),
            _ => None,
        };
        if let Some(term) = term {
            return VmValue::new(term.simplify(), dest_ty);
        }
    }
    let mut result_ty = dest_ty;
    let term = if matches!(op, UnOp::PtrMetadata) {
        // `PtrMetadata` reads a slice's element count, preferring explicit
        // metadata over a length inferred from its allocation.
        let is_dst = mir_utils::pointee_ty(val.ty).is_some_and(|p| {
            !p.is_sized(
                state.tcx,
                crate::compat::typing_env_post_analysis(
                    state.tcx,
                    state.path_state.current_frame.current_def_id,
                ),
            )
        });
        if is_dst {
            state
                .len_from_value(&val)
                .unwrap_or_else(|| Int::fresh_const("ptr_metadata"))
        } else {
            // A *sized* pointee has `()` metadata.  Re-type the value as unit
            // so `aggregate_raw_ptr` (`Rvalue::Aggregate(RawPtr(..))`) can
            // recognize the thin-pointer case and fold it to the data pointer
            // instead of materializing a fresh fat-pointer symbol.
            result_ty = state.tcx.types.unit;
            Int::fresh_const("ptr_metadata")
        }
    } else if op == UnOp::Not && matches!(val.ty.kind(), TyKind::Bool) {
        val.z3_term
            .eq(&state.int(0))
            .ite(&state.int(1), &state.int(0))
    } else {
        state.record_unsupported("unary operation operand type");
        Int::fresh_const("unary")
    };
    // The provenance and the facts of the operand do not hold for the result: a
    // slice length can be zero although the pointer is not null.
    VmValue::new(term, result_ty)
}

/// Whether a value of type `ty` is known to hold no pointer.
pub(in crate::vm) fn pointer_free_bits<'tcx>(
    state: &VmExecutor<'tcx>,
    ty: Ty<'tcx>,
    depth: usize,
) -> bool {
    if depth > crate::limit::POINTER_FREE_DEPTH {
        return false;
    }
    match ty.kind_ref() {
        TyKind::Int(_) | TyKind::Uint(_) | TyKind::Bool | TyKind::Char => true,
        TyKind::Adt(adt, args) => adt.all_fields().all(|field| {
            pointer_free_bits(
                state,
                mir_utils::field_ty(state.tcx, field, args),
                depth + 1,
            )
        }),
        TyKind::Tuple(fields) => fields
            .iter()
            .all(|field| pointer_free_bits(state, field, depth + 1)),
        TyKind::Array(element, _) => pointer_free_bits(state, *element, depth + 1),
        _ => false,
    }
}

pub(crate) fn eval_cast<'tcx>(
    state: &mut VmExecutor<'tcx>,
    kind: CastKind,
    operand: &Operand<'tcx>,
    cast_ty: Ty<'tcx>,
) -> VmValue<'tcx> {
    let mut src_val = state.value_of_operand(operand);
    state.try_materialize_const_bytes(&mut src_val, operand);
    let src_val = if matches!(kind, CastKind::BoxDerefTransmute) {
        mir_utils::operand_mir_place(operand)
            .and_then(|place| {
                let mut path = place
                    .projection
                    .iter()
                    .map(|projection| match projection.kind() {
                        ProjectionElem::Field(field, _) => Some(field.as_usize()),
                        _ => None,
                    })
                    .collect::<Option<Vec<_>>>()?;
                let ty = place.ty(state.frame_body(), state.tcx).ty;
                path.extend(state.container_ptr_field(ty)?);
                state.field_value(place.local, &path).cloned()
            })
            .unwrap_or(src_val)
    } else {
        src_val
    };
    let src_ty = src_val.ty;
    if matches!(kind, CastKind::Transmute)
        && src_ty.is_integral()
        && let TyKind::Adt(option, args) = cast_ty.kind()
        && crate::def_ids::diagnostic_api::is_option(state.tcx, option.did())
        && let TyKind::Adt(nonzero, inner) = args.type_at(0).kind()
        && crate::def_ids::diagnostic_api::is_nonzero(state.tcx, nonzero.did())
        && inner.type_at(0) == src_ty
    {
        // The standard Option<NonZero<T>> niche encodes None as zero and
        // stores the original integer unchanged on the Some branch.
        let zero = state.int(0);
        let discriminant = src_val.z3_term.eq(&zero).ite(&zero, &state.int(1));
        let mut value = VmValue::new(src_val.z3_term, cast_ty);
        value.facts.init = src_val.facts.init;
        value.source = ValueSource::NonZeroOption(discriminant);
        return value;
    }
    // A const/mut cast with the same MIR pointee preserves the caller's
    // instantiated pointee when replaying an uninstantiated callee body.
    let cast_ty = if matches!(kind, CastKind::PtrToPtr)
        && let TyKind::RawPtr(target, mutability) = cast_ty.kind_ref()
        && let TyKind::RawPtr(source, _) = operand.ty(state.frame_body(), state.tcx).kind_ref()
        && source == target
        && let TyKind::RawPtr(pointee, _) = src_ty.kind_ref()
    {
        Ty::new_ptr(state.tcx, *pointee, *mutability)
    } else {
        cast_ty
    };
    if matches!(kind, CastKind::IntToInt)
        && matches!(src_ty.kind(), TyKind::Int(_) | TyKind::Uint(_))
        && let Some(layout) = state.integer_layout(cast_ty)
    {
        // An identity cast must not introduce a fresh modular expression.
        // Widening also preserves the value when its source representation is
        // known to be in range. Other casts keep the destination-width bits.
        let preserves_value = src_ty == cast_ty
            || state.integer_layout(src_ty).is_some_and(|source| {
                let widening = (source.signed == layout.signed && source.bits <= layout.bits)
                    || (!source.signed && layout.signed && source.bits < layout.bits);
                widening && state.path_implies(&source.in_range(&src_val.z3_term))
            });
        let term = if preserves_value {
            src_val.z3_term
        } else {
            layout.wrap(&src_val.z3_term).simplify()
        };
        // An integer cast does not establish pointer validity or provenance.
        return VmValue::new(term, cast_ty);
    }
    let nonnull_to_raw = matches!(kind, CastKind::Transmute)
        && matches!(cast_ty.kind_ref(), TyKind::RawPtr(..))
        && matches!(src_ty.kind(), TyKind::Adt(adt, _) if type_ids::is_std_nonnull(adt.did()));
    let numeric_transmute = matches!(kind, CastKind::Transmute)
        && mir_utils::is_std_crate_def_id(state.tcx, state.path_state.current_frame.current_def_id)
        && src_val.provenance.is_none()
        && (pointer_free_bits(state, src_ty, 0)
            || matches!(src_val.source, ValueSource::KnownDiscriminant(_)))
        && (matches!(cast_ty.kind_ref(), TyKind::RawPtr(..))
            || matches!(cast_ty.kind_ref(), TyKind::Adt(adt, _) if type_ids::is_std_nonnull(adt.did())));
    // A raw-pointer cast to a *different* ADT pointee reinterprets the
    // allocation's fields (e.g. `NonNull<LeafNode>::as_ptr() as *mut
    // InternalNode` in `NodeRef::as_internal_ptr`).  Lazily materialize the
    // target ADT's field view (keyed by type) so a later `(*cast_ptr).field`
    // resolves to the right field instead of the original view's field at the
    // same index.
    if let rustc_middle::ty::TyKind::RawPtr(target_ty, _) = cast_ty.kind_ref()
        && mir_utils::pointee_ty(src_ty) != Some(*target_ty)
        && (matches!(target_ty.kind(), TyKind::Tuple(_))
            || matches!(target_ty.kind_ref(), TyKind::Adt(adt_def, _) if adt_def.is_struct()))
        && let Some(alloc_id) = src_val.provenance_alloc_id()
    {
        let root = state.alloc(state.root_alloc(alloc_id));
        // A cast back to the slice's element type keeps its indexed storage.
        // Creating a separate aggregate view would alias its fields to element zero.
        if !matches!(root.kind, AllocKind::Slice { .. })
            || root.element_ty.as_ty() != Some(*target_ty)
        {
            state.decompose_pointee_fields(alloc_id, Vec::new(), *target_ty, *target_ty, 0, 0);
        }
    }
    // Array-to-slice coercion preserves the array length, including for ZSTs.
    let unsize_pointee = |ty: Ty<'tcx>| match ty.kind() {
        TyKind::Adt(adt, args) if type_ids::is_std_box(adt.did()) => args.types().next(),
        _ => mir_utils::pointee_ty(ty),
    };
    let unsized_array_len = if matches!(kind, CastKind::PointerCoercion(PointerCoercion::Unsize, _))
        && let (Some(src), Some(dst)) = (unsize_pointee(src_ty), unsize_pointee(cast_ty))
        && let (TyKind::Array(src_elem, count), TyKind::Slice(dst_elem)) =
            (src.kind_ref(), dst.kind_ref())
        && src_elem == dst_elem
    {
        Some(state.const_len_term(count))
    } else {
        None
    };
    // Transmute-like casts of single-field newtypes (e.g. NonZero::get's
    // `_0 = copy _1 as T`) yield the underlying field value, not the wrapper's
    // own term.
    let term = matches!(kind, CastKind::Transmute)
        .then_some(src_ty)
        .filter(|ty| matches!(ty.kind(), TyKind::Adt(adt, _) if adt.is_struct() && adt.non_enum_variant().fields.len() == 1))
        .and_then(|_| mir_utils::extract_local(operand))
        .and_then(|l| state.field_value(l, &[0]).map(|v| v.z3_term.clone()))
        .unwrap_or_else(|| src_val.z3_term.clone());
    // A pointer→integer cast (`ptr as usize`) yields the (always non-negative)
    // address. Record this as a *path condition* so downstream pointer
    // arithmetic (e.g. `align_up` in a free-list allocator) can discharge
    // `NonNull` on the derived pointer — `check_non_null`'s SMT query only sees
    // path conditions, not the `term >= 0` constraint `assert_value_constraints`
    // adds.
    let src_is_ptr = matches!(
        src_ty.kind(),
        rustc_middle::ty::TyKind::RawPtr(..) | rustc_middle::ty::TyKind::Ref(..)
    );
    let dest_is_int = matches!(
        cast_ty.kind_ref(),
        rustc_middle::ty::TyKind::Uint(_) | rustc_middle::ty::TyKind::Int(_)
    );
    if src_is_ptr && dest_is_int {
        state.push_path_constraint(term.ge(&state.int(0)));
        if src_val.facts.non_null {
            state.push_path_constraint(term.eq(&state.int(0)).not());
        }
    }
    VmValue {
        z3_term: term,
        ty: cast_ty,
        provenance: src_val.provenance.clone(),
        facts: ValueFacts {
            non_null: src_val.facts.non_null || nonnull_to_raw,
            read_only: src_val.facts.read_only,
            interior_mutability_scopes: src_val.facts.interior_mutability_scopes.clone(),
            dangling: src_val.facts.dangling || numeric_transmute,
            received: false,
            init: src_val.facts.init,
            // A cast to a different pointee type may need more bytes than the
            // source element, so its element-bound fact does not transfer.
            in_bounds: src_val.facts.in_bounds
                && mir_utils::pointee_ty(src_ty)
                    .is_some_and(|src| mir_utils::pointee_ty(cast_ty) == Some(src)),
            index_bounds: None,
            into_raw_id: src_val.facts.into_raw_id,
            read_by: src_val.facts.read_by,
            align_n: if mir_utils::pointee_ty(src_ty).is_some_and(|t| t.is_unit()) {
                None
            } else {
                src_val.facts.align_n
            },
        },
        source: match (&unsized_array_len, &src_val.source) {
            (Some(len), _) => ValueSource::SliceLen(len.clone()),
            (_, ValueSource::ExternalStatic(_))
                if src_is_ptr
                    && matches!(cast_ty.kind_ref(), TyKind::RawPtr(..) | TyKind::Ref(..)) =>
            {
                src_val.source.clone()
            }
            _ if src_is_ptr && dest_is_int => src_val
                .provenance
                .as_ref()
                .map(|provenance| ValueSource::ExposedAddress {
                    address: src_val.z3_term.clone(),
                    provenance: provenance.clone(),
                })
                .unwrap_or(ValueSource::None),
            (_, ValueSource::ExposedAddress { .. })
                if matches!(src_ty.kind(), TyKind::Uint(_) | TyKind::Int(_))
                    && matches!(cast_ty.kind_ref(), TyKind::RawPtr(..)) =>
            {
                src_val.source.clone()
            }
            (_, ValueSource::SliceLen(len))
                if (mir_utils::pointee_ty(src_ty).is_some()
                    || matches!(kind, CastKind::BoxDerefTransmute))
                    && mir_utils::pointee_ty(cast_ty)
                        .is_some_and(|ty| matches!(ty.kind(), TyKind::Slice(_) | TyKind::Str)) =>
            {
                ValueSource::SliceLen(len.clone())
            }
            (_, ValueSource::FieldBorrow { .. })
                if matches!(kind, CastKind::PointerCoercion(PointerCoercion::Unsize, _)) =>
            {
                src_val.source.clone()
            }
            _ => src_val.source.field_offset_only(),
        },
    }
}

pub(crate) fn eval_aggregate<'tcx>(
    state: &mut VmExecutor<'tcx>,
    dest_place: &Place<'tcx>,
    kind: &AggregateKind<'tcx>,
    operands: &IndexVec<FieldIdx, Operand<'tcx>>,
) -> VmValue<'tcx> {
    let dest_ty = dest_place.ty(state.frame_body(), state.tcx).ty;

    // `intrinsics::aggregate_raw_ptr` lowers to `Rvalue::Aggregate(RawPtr(..))`
    // (`_0 = *const T from (data, meta)`).  For a *sized* pointee the metadata
    // operand is `()` and the result *is* the data pointer (a no-op cast used by
    // `byte_add`'s `with_metadata_of`), so return operand 0 preserving its
    // provenance and non-nullness instead of a fresh `aggregate` symbol.
    if let rustc_middle::mir::AggregateKind::RawPtr(pointee_ty, _) = kind
        && let Some(data_operand) = operands.iter().next()
    {
        let sized = (!mir_utils::ty_has_type_param(*pointee_ty)
            && pointee_ty.is_sized(
                state.tcx,
                crate::compat::typing_env_post_analysis(
                    state.tcx,
                    state.path_state.current_frame.current_def_id,
                ),
            ))
            || operands
                .iter()
                .nth(1)
                .is_some_and(|meta| state.value_of_operand(meta).ty.is_unit());
        if sized {
            let data_val = state.value_of_operand(data_operand);
            let mut val = data_val.clone();
            val.ty = dest_ty;
            return val;
        }
        if let Some(metadata) = operands.iter().nth(1) {
            let metadata = state.value_of_operand(metadata);
            let mut val = state.value_of_operand(data_operand);
            val.ty = dest_ty;
            if matches!(
                pointee_ty.kind(),
                TyKind::Slice(_) | TyKind::Param(_) | TyKind::Alias(..)
            ) || metadata.ty == state.tcx.types.usize
            {
                val.source = ValueSource::SliceLen(metadata.z3_term);
            }
            return val;
        }
    }

    if dest_place.projection.iter().any(|p| {
        matches!(
            p,
            ProjectionElem::Index(_) | ProjectionElem::ConstantIndex { .. }
        )
    }) {
        return VmValue::new(Int::fresh_const("aggregate"), dest_ty);
    }

    // Preserve the operand's value and provenance when constructing a
    // transparent ADT from one field, including NonNull and MaybeUninit.
    if operands.len() == 1
        && matches!(dest_ty.kind(), TyKind::Adt(adt, _) if adt.repr().transparent())
    {
        let operand = operands.iter().next().unwrap();
        let field_val = state.value_of_operand(operand);
        let dest_local = dest_place.local;
        state.set_field_value(dest_local, vec![0], field_val.clone());
        if let Some(source) = operand.place()
            && source.projection.is_empty()
        {
            let nested = state
                .field_paths(source.local)
                .into_iter()
                .filter_map(|path| {
                    state
                        .field_value(source.local, &path)
                        .cloned()
                        .map(|value| (path, value))
                })
                .collect::<Vec<_>>();
            for (path, value) in nested {
                let mut dest_path = vec![0];
                dest_path.extend(path);
                state.set_field_value(dest_local, dest_path, value);
            }
        }
        if let Some(alloc_id) = state
            .path_state
            .current_frame
            .local_alloc
            .get(&dest_local)
            .copied()
        {
            state.content_mut(alloc_id).facts.init = true;
        }
        return VmValue {
            z3_term: field_val.z3_term,
            ty: dest_ty,
            provenance: field_val.provenance,
            facts: field_val.facts,
            source: ValueSource::None,
        };
    }
    let term = Int::fresh_const("aggregate");
    let dest_local = dest_place.local;
    let dest_prefix = if dest_place.projection.iter().all(|projection| {
        matches!(
            projection.kind(),
            rustc_middle::mir::ProjectionElem::Field(..)
                | rustc_middle::mir::ProjectionElem::Downcast(..)
        )
    }) {
        dest_place
            .projection
            .iter()
            .filter_map(|projection| match projection.kind() {
                rustc_middle::mir::ProjectionElem::Field(field, _) => Some(field.as_usize()),
                _ => None,
            })
            .collect::<Vec<_>>()
    } else {
        Vec::new()
    };
    // Prefer the pointee allocation (through a `*ptr` deref) over the base
    // local's own stack slot, so byte values land on the real buffer (e.g.
    // `((*_8).1).0 = [a, b, 0]` writes into the box).
    let dest_alloc_id = state
        .local_value(dest_local)
        .and_then(|v| v.provenance_alloc_id())
        .or_else(|| {
            state
                .path_state
                .current_frame
                .local_alloc
                .get(&dest_local)
                .copied()
        });
    let is_byte_array = mir_utils::is_u8_array_or_slice(dest_ty);
    let field_types: Vec<_> = state.aggregate_field_tys(dest_ty);
    let mut byte_offset = 0usize;
    for (i, operand) in operands.iter().enumerate() {
        let mut field_val = state.value_of_operand(operand);
        let field_ty_opt = field_types.get(i).copied();
        if let Some(field_ty) = field_ty_opt {
            let src_is_ref = matches!(field_val.ty.kind(), rustc_middle::ty::TyKind::Ref(..));
            let dst_is_raw = matches!(field_ty.kind(), rustc_middle::ty::TyKind::RawPtr(..));
            if dst_is_raw && (src_is_ref || field_val.facts.non_null) {
                field_val.facts.in_bounds = true;
                field_val.ty = field_ty;
            }
        }
        let field_sz = field_ty_opt
            .map(|ty| state.size_of_ty(ty) as usize)
            .unwrap_or(1);
        let field_term = field_val.z3_term.clone();
        let mut field_path = dest_prefix.clone();
        field_path.push(i);
        state.set_field_value(dest_local, field_path.clone(), field_val);
        if let Operand::Constant(constant) = operand {
            state.materialize_const_fields(dest_local, field_path.clone(), &constant.const_);
        }
        // Preserve fields of the payload carried by the constructed variant.
        if let Some(op_place) = operand.place()
            && op_place.projection.is_empty()
        {
            let nested: Vec<(Vec<usize>, VmValue<'tcx>)> = state
                .field_paths(op_place.local)
                .into_iter()
                .filter_map(|p| {
                    state
                        .field_value(op_place.local, &p)
                        .cloned()
                        .map(|v| (p, v))
                })
                .collect();
            for (nested_path, nested_val) in nested {
                let mut full = field_path.clone();
                full.extend_from_slice(&nested_path);
                state.set_field_value(dest_local, full, nested_val);
            }
        }
        if let Some(alloc_id) = dest_alloc_id {
            state.content_mut(alloc_id).facts.init = true;
            if is_byte_array && field_sz == 1 {
                state.record_byte_value(alloc_id, byte_offset, field_term.clone());
            }
            if let Some(int_val) = mir_utils::operand_const_u64(operand) {
                if field_sz == 1 {
                    if int_val == 0 {
                        if !is_byte_array {
                            state.record_byte_value(alloc_id, byte_offset, state.int(0));
                        }
                    } else if !is_byte_array {
                        state.record_byte_value(alloc_id, byte_offset, state.int(int_val));
                    }
                }
                for b in 0..field_sz.min(8) {
                    let byte_off = byte_offset + b;
                    let byte_val = (int_val >> (b * 8)) & 0xFF;
                    state.record_byte_value(alloc_id, byte_off, state.int(byte_val));
                }
            }
        }
        byte_offset += field_sz;
    }
    // Fat-pointer construction (inlined `from_raw_parts` /
    // `slice_from_raw_parts_mut`): the result's address and provenance are those
    // of the data pointer (field 0), so downstream `Allocated`/`Owning` checks
    // on the slice resolve against the real buffer instead of a fresh `aggregate`
    // symbol.
    let is_slice_ptr = matches!(dest_ty.kind(),
        rustc_middle::ty::TyKind::RawPtr(inner, _) | rustc_middle::ty::TyKind::Ref(_, inner, _)
            if matches!(inner.kind(), rustc_middle::ty::TyKind::Slice(_)));
    let (result_term, result_prov, facts) = if is_slice_ptr {
        match state.field_value(dest_local, &[0]).cloned() {
            Some(data) => (
                data.z3_term,
                data.provenance,
                ValueFacts {
                    read_only: data.facts.read_only,
                    interior_mutability_scopes: data.facts.interior_mutability_scopes,
                    ..Default::default()
                },
            ),
            None => (term.clone(), None, ValueFacts::default()),
        }
    } else {
        // `Box<T>` (an aggregate `Box(Unique<T>, A)`) takes its provenance from
        // the inner `Unique<T>.pointer` (`NonNull<T>` at path `[0, 0]`), which
        // the field-flattening above just recorded.  Without this,
        // `Box::assume_init`'s rebuild drops the heap provenance and a later
        // `Box::as_ptr` field read fails `NonNull`.
        let box_prov = if let rustc_middle::ty::TyKind::Adt(adt, _) = dest_ty.kind() {
            if type_ids::is_std_box(adt.did()) {
                state
                    .container_ptr_field(dest_ty)
                    .and_then(|path| state.field_value(dest_local, &path))
                    .and_then(|v| v.provenance.clone())
            } else {
                None
            }
        } else {
            None
        };
        (term.clone(), box_prov, ValueFacts::default())
    };
    let source = match kind {
        rustc_middle::mir::AggregateKind::Adt(did, variant_idx, ..)
            if state.tcx.adt_def(*did).is_enum() =>
        {
            if let Some(term) = state.variant_discriminant_term(dest_ty, *variant_idx) {
                ValueSource::KnownDiscriminant(term)
            } else {
                state.record_unsupported("enum discriminant value");
                ValueSource::None
            }
        }
        _ => ValueSource::None,
    };
    VmValue {
        z3_term: result_term,
        ty: dest_ty,
        provenance: result_prov,
        facts,
        source,
    }
}

pub(crate) fn eval_discriminant<'tcx>(
    state: &mut VmExecutor<'tcx>,
    dest_place: &Place<'tcx>,
    place: &Place<'tcx>,
) -> VmValue<'tcx> {
    let dest_ty = dest_place.ty(state.frame_body(), state.tcx).ty;
    // If the ADT's variant is known symbolically (e.g. `Iterator::next` returns
    // `Some` iff the iterator was non-empty), reuse that term so
    // `switchInt(discriminant)` branches stay tied to the real condition instead
    // of a fresh unconstrained symbol.
    let place_val = state
        .value_of_place(place)
        .or_else(|| state.local_value(place.local).cloned());
    let borrowed = match &place.projection[..] {
        [ProjectionElem::Deref] => state
            .local_value(place.local)
            .and_then(|v| match &v.source {
                ValueSource::BorrowedDiscriminant(d) => Some(d.clone()),
                _ => None,
            }),
        _ => None,
    };
    let has_discriminant = borrowed.is_some()
        || place_val
            .as_ref()
            .is_some_and(|v| v.discriminant().is_some());
    let term = borrowed
        .or_else(|| place_val.as_ref().and_then(|v| v.discriminant().cloned()))
        .unwrap_or_else(|| Int::fresh_const("discriminant"));
    // For Ordering (repr i8, values: Less=-1 Equal=0 Greater=1), the
    // discriminant index equals the repr value + 1.  Connect the fresh
    // discriminant term to the ADT value so that SwitchInt constraints propagate
    // to the stored value.
    if let Some(ref pv) = place_val
        && !matches!(pv.source, ValueSource::KnownDiscriminant(_))
        && let rustc_middle::ty::TyKind::Adt(adt_def, _) = pv.ty.kind()
        && type_ids::is_std_ordering(adt_def.did())
        && adt_def.is_enum()
    {
        let discr_minus_one = Int::sub(&[&term, &state.int(1)]);
        state.push_path_constraint(pv.z3_term.eq(&discr_minus_one));
        let two = state.int(2);
        state.push_path_constraint(term.ge(&state.int(0)));
        state.push_path_constraint(term.le(&two));
    }
    let mut value = VmValue::new(term, dest_ty);
    if has_discriminant {
        value.source = ValueSource::KnownDiscriminant(value.z3_term.clone());
    }
    value
}

pub(crate) fn eval_copy_for_deref<'tcx>(
    state: &mut VmExecutor<'tcx>,
    dest_place: &Place<'tcx>,
    place: &Place<'tcx>,
) -> VmValue<'tcx> {
    let dest_ty = dest_place.ty(state.frame_body(), state.tcx).ty;
    if let Some(val) = state.value_of_place(place) {
        val
    } else {
        let term = Int::fresh_const("copy_for_deref");
        VmValue::new(term, dest_ty)
    }
}

pub(crate) fn eval_fresh_value<'tcx>(
    state: &mut VmExecutor<'tcx>,
    dest_place: &Place<'tcx>,
    name: &str,
) -> VmValue<'tcx> {
    let dest_ty = dest_place.ty(state.frame_body(), state.tcx).ty;
    let term = Int::fresh_const(name);
    VmValue::new(term, dest_ty)
}

pub(crate) fn eval_thread_local_ref<'tcx>(
    state: &mut VmExecutor<'tcx>,
    dest_place: &Place<'tcx>,
    def_id: DefId,
) -> VmValue<'tcx> {
    let dest_ty = dest_place.ty(state.frame_body(), state.tcx).ty;
    let Some(static_ty) = mir_utils::pointee_ty(dest_ty) else {
        state.path_state.diagnostics.mark_unsupported();
        return eval_fresh_value(state, dest_place, "thread_local");
    };
    let scalar = matches!(
        static_ty.kind(),
        TyKind::Int(_) | TyKind::Uint(_) | TyKind::Bool | TyKind::Char
    );
    let mutable = state.tcx.is_mutable_static(def_id);
    let bytes = if scalar && !mutable {
        state
            .tcx
            .eval_static_initializer(def_id)
            .ok()
            .map(|allocation| {
                let allocation = allocation.inner();
                allocation
                    .inspect_with_uninit_and_ptr_outside_interpreter(0..allocation.len())
                    .to_vec()
            })
    } else {
        None
    };
    let size = state.size_of_ty(static_ty);
    if !scalar || size == 0 || size > 16 {
        state.record_unsupported("ThreadLocalRef pointee type");
        return eval_fresh_value(state, dest_place, "thread_local");
    }
    let scalar_term = if mutable {
        Some(Int::fresh_const("thread_local_initial"))
    } else {
        bytes
            .filter(|bytes| bytes.len() == size as usize)
            .and_then(|bytes| {
                let bits = if state.tcx.data_layout.endian == rustc_abi::Endian::Little {
                    bytes
                        .iter()
                        .rev()
                        .fold(0_u128, |bits, byte| (bits << 8) | u128::from(*byte))
                } else {
                    bytes
                        .iter()
                        .fold(0_u128, |bits, byte| (bits << 8) | u128::from(*byte))
                };
                state.scalar_bits_term(static_ty, bits)
            })
    };
    let Some(scalar_term) = scalar_term else {
        state.record_unsupported("ThreadLocalRef initializer");
        return eval_fresh_value(state, dest_place, "thread_local");
    };
    let (alloc_id, base) = if let Some(&alloc_id) = state.path_state.static_allocs.get(&def_id) {
        (alloc_id, state.alloc(alloc_id).base.clone())
    } else {
        let align = state.align_sym(static_ty);
        let (alloc_id, base) =
            state.allocate_with_kind(state.int(size), align, Some(static_ty), AllocKind::Object);
        state.path_state.static_allocs.insert(def_id, alloc_id);
        state.content_mut(alloc_id).facts.init = true;
        state.store_value(
            alloc_id,
            static_ty,
            Vec::new(),
            VmValue::new(scalar_term, static_ty),
        );
        (alloc_id, base)
    };
    VmValue {
        z3_term: base,
        ty: dest_ty,
        provenance: Some(Provenance {
            alloc_id,
            offset: state.int(0),
            offset_kind: None,
        }),
        facts: ValueFacts {
            non_null: true,
            init: true,
            in_bounds: true,
            ..Default::default()
        },
        source: ValueSource::None,
    }
}

pub(crate) fn eval_repeat<'tcx>(
    state: &mut VmExecutor<'tcx>,
    dest_place: &Place<'tcx>,
    operand: &Operand<'tcx>,
) -> VmValue<'tcx> {
    let dest_ty = dest_place.ty(state.frame_body(), state.tcx).ty;
    let TyKind::Array(..) = dest_ty.kind() else {
        state.path_state.diagnostics.mark_unsupported();
        return eval_fresh_value(state, dest_place, "repeat");
    };
    let value = state.value_of_operand(operand);
    if let Some((alloc_id, index, count)) = symbolic_repeat_target(state, dest_place) {
        let base = Int::mul(&[&index, &state.int(count)]);
        state.store_repeated_indexed_elements(alloc_id, base, count, value);
        return eval_fresh_value(state, dest_place, "repeat");
    }
    let mut field_path = Vec::new();
    for projection in dest_place.projection.iter() {
        let index = match projection {
            rustc_middle::mir::ProjectionElem::Field(index, _) => index.as_usize(),
            rustc_middle::mir::ProjectionElem::Index(local) => {
                let Some(index) = state
                    .local_value(local)
                    .and_then(|value| value.z3_term.simplify().as_u64())
                    .and_then(|index| usize::try_from(index).ok())
                else {
                    state.path_state.diagnostics.mark_unsupported();
                    return eval_fresh_value(state, dest_place, "repeat");
                };
                index
            }
            rustc_middle::mir::ProjectionElem::ConstantIndex {
                offset,
                from_end: false,
                ..
            } => offset as usize,
            _ => {
                state.path_state.diagnostics.mark_unsupported();
                return eval_fresh_value(state, dest_place, "repeat");
            }
        };
        field_path.push(index);
    }
    if let Some(alloc_id) = state
        .path_state
        .current_frame
        .local_alloc
        .get(&dest_place.local)
        .copied()
    {
        let view_ty = state.frame_body().local_decls[dest_place.local].ty;
        state.content_mut(alloc_id).values.retain(|(ty, path), _| {
            *ty != view_ty || path.len() <= field_path.len() || !path.starts_with(&field_path)
        });
    }
    field_path.push(ARRAY_INDEX_MAX);
    state.set_field_value(dest_place.local, field_path.clone(), value);
    if let Some(source) = operand.place()
        && source.projection.is_empty()
    {
        let nested = state
            .field_paths(source.local)
            .into_iter()
            .filter_map(|path| {
                state
                    .field_value(source.local, &path)
                    .cloned()
                    .map(|value| (path, value))
            })
            .collect::<Vec<_>>();
        for (path, value) in nested {
            let mut full = field_path.clone();
            full.extend(path);
            state.set_field_value(dest_place.local, full, value);
        }
    }
    eval_fresh_value(state, dest_place, "repeat")
}

pub(crate) fn symbolic_repeat_target<'tcx>(
    state: &VmExecutor<'tcx>,
    place: &Place<'tcx>,
) -> Option<(AllocId, Int, u64)> {
    let TyKind::Array(element_ty, length) = place.ty(state.frame_body(), state.tcx).ty.kind()
    else {
        return None;
    };
    if !matches!(
        element_ty.kind(),
        TyKind::Int(_) | TyKind::Uint(_) | TyKind::Bool | TyKind::Char
    ) || place.projection.len() != 1
    {
        return None;
    }
    let rustc_middle::mir::ProjectionElem::Index(index_local) = place.projection[0] else {
        return None;
    };
    let TyKind::Array(outer_element, _) = state.frame_body().local_decls[place.local].ty.kind_ref()
    else {
        return None;
    };
    if *outer_element != place.ty(state.frame_body(), state.tcx).ty {
        return None;
    }
    let rustc_middle::ty::ConstKind::Value(length) = length.kind() else {
        return None;
    };
    let count = length.try_to_target_usize(state.tcx)?;
    if count > 64 {
        return None;
    }
    let index = state.local_value(index_local)?.z3_term.clone();
    if index.simplify().as_u64().is_some() {
        return None;
    }
    let alloc_id = *state
        .path_state
        .current_frame
        .local_alloc
        .get(&place.local)?;
    Some((alloc_id, index, count))
}

pub(crate) fn eval_wrap_unsafe_binder<'tcx>(
    state: &mut VmExecutor<'tcx>,
    dest_place: &Place<'tcx>,
    operand: &Operand<'tcx>,
) -> VmValue<'tcx> {
    let dest_ty = dest_place.ty(state.frame_body(), state.tcx).ty;
    let mut value = state.value_of_operand(operand);
    value.ty = dest_ty;
    value
}

pub(crate) fn eval_reborrow<'tcx>(
    state: &mut VmExecutor<'tcx>,
    dest_place: &Place<'tcx>,
    source_place: &Place<'tcx>,
    mutability: rustc_middle::ty::Mutability,
) -> VmValue<'tcx> {
    let dest_ty = dest_place.ty(state.frame_body(), state.tcx).ty;
    let source_ty = source_place.ty(state.frame_body(), state.tcx).ty;
    let same_adt = matches!(
        (source_ty.kind(), dest_ty.kind()),
        (rustc_middle::ty::TyKind::Adt(source, _), rustc_middle::ty::TyKind::Adt(dest, _))
            if source.did() == dest.did()
    );
    let compatible_shared = match (source_ty.kind(), dest_ty.kind()) {
        (TyKind::Adt(source, source_args), TyKind::Adt(dest, dest_args))
            if source.did() != dest.did()
                && mutability == rustc_middle::ty::Mutability::Not
                && !source.is_enum()
                && !dest.is_enum()
                && !source.is_union()
                && !dest.is_union() =>
        {
            let source_fields = &source.non_enum_variant().fields;
            let dest_fields = &dest.non_enum_variant().fields;
            source_fields.len() == dest_fields.len()
                && source_fields
                    .iter()
                    .zip(dest_fields.iter())
                    .all(|(source_field, dest_field)| {
                        if source_field.ident(state.tcx).name != dest_field.ident(state.tcx).name {
                            return false;
                        }
                        let source_field_ty =
                            mir_utils::field_ty(state.tcx, source_field, source_args);
                        let dest_field_ty = mir_utils::field_ty(state.tcx, dest_field, dest_args);
                        source_field_ty == dest_field_ty
                            || matches!((source_field_ty.kind(), dest_field_ty.kind()),
                            (TyKind::Ref(_, source_inner, rustc_middle::ty::Mutability::Mut),
                             TyKind::Ref(_, dest_inner, rustc_middle::ty::Mutability::Not))
                                if source_inner == dest_inner)
                    })
        }
        _ => false,
    };
    let has_phantom_deref = source_place.projection.iter().any(|projection| {
        matches!(
            projection.kind(),
            rustc_middle::mir::ProjectionElem::PhantomDeref
        )
    });
    if (!same_adt && !compatible_shared) || has_phantom_deref {
        state.path_state.diagnostics.mark_unsupported();
        return eval_fresh_value(state, dest_place, "reborrow");
    }
    let mut value = state
        .value_of_place(source_place)
        .unwrap_or_else(|| eval_fresh_value(state, dest_place, "reborrow"));
    value.ty = dest_ty;
    value
}

impl<'tcx> VmExecutor<'tcx> {
    /// Keep an exposed pointer's allocation origin through address addition or subtraction.
    fn provenance_for_address_arithmetic(
        &self,
        op: BinOp,
        lhs: &VmValue<'tcx>,
        rhs: &VmValue<'tcx>,
        result: &Int,
    ) -> Option<Provenance> {
        if rhs.provenance.is_some()
            || !matches!(
                op,
                BinOp::Add
                    | BinOp::AddWithOverflow
                    | BinOp::AddUnchecked
                    | BinOp::Sub
                    | BinOp::SubWithOverflow
                    | BinOp::SubUnchecked
            )
        {
            return None;
        }
        let origin = lhs.provenance.as_ref()?;
        let base = &self.alloc(origin.alloc_id).base;
        // Derive the offset from the final term so integer wrapping stays consistent.
        Some(Provenance {
            alloc_id: origin.alloc_id,
            offset: Int::sub(&[result, base]),
            offset_kind: None,
        })
    }

    /// Compute alignment facts for an integer binary operation.
    fn facts_for_binary_op(
        &self,
        op: BinOp,
        lhs: &VmValue<'tcx>,
        rhs: &VmValue<'tcx>,
    ) -> ValueFacts {
        let align_n = match op {
            BinOp::Add
            | BinOp::AddWithOverflow
            | BinOp::AddUnchecked
            | BinOp::Sub
            | BinOp::SubWithOverflow
            | BinOp::SubUnchecked
            | BinOp::Offset => {
                match (&lhs.facts.align_n, &rhs.facts.align_n) {
                    (Some(a), Some(b)) if a == b => Some(a.clone()),
                    (Some(a), None) => match a.simplify().as_u64() {
                        Some(au) => {
                            let c = rhs.z3_term.as_u64().unwrap_or(1);
                            if c.is_multiple_of(au) {
                                Some(a.clone())
                            } else {
                                None
                            }
                        }
                        // Symbolic alignment: only a zero RHS is a guaranteed
                        // multiple of `align_T`.
                        None => {
                            if rhs.z3_term.as_u64() == Some(0) {
                                Some(a.clone())
                            } else {
                                None
                            }
                        }
                    },
                    (Some(a), _) if self.rhs_is_aligned_multiple(rhs, a) => Some(a.clone()),
                    _ => None,
                }
            }
            BinOp::Mul | BinOp::MulWithOverflow | BinOp::MulUnchecked => match rhs.z3_term.as_u64()
            {
                Some(c) => pow2_factor(c).map(|p| self.int(p)),
                None => lhs
                    .z3_term
                    .as_u64()
                    .and_then(pow2_factor)
                    .map(|p| self.int(p)),
            },
            BinOp::BitAnd | BinOp::Shl | BinOp::ShlUnchecked => lhs.facts.align_n.clone(),
            _ => None,
        };

        ValueFacts {
            align_n,
            ..Default::default()
        }
    }

    /// Check if a value is known to be a multiple of `align` (e.g. the result
    /// of a Mul by a constant factor of `align`).
    fn rhs_is_aligned_multiple(&self, val: &VmValue<'tcx>, align: &Int) -> bool {
        if let Some(au) = align.simplify().as_u64() {
            if let Some(a) = val
                .facts
                .align_n
                .as_ref()
                .and_then(|a| a.simplify().as_u64())
                && a >= au
                && a % au == 0
            {
                return true;
            }
            if let Some(c) = val.z3_term.as_u64()
                && c % au == 0
            {
                return true;
            }
        }
        false
    }
}

/// Largest power-of-two factor of a non-negative constant (the alignment
/// implied by multiplying by `c`): `c` itself if it is a power of two,
/// otherwise `2^trailing_zeros(c)`.
fn pow2_factor(c: u64) -> Option<u64> {
    if c > 0 && c.is_power_of_two() {
        Some(c)
    } else if c > 0 {
        let factor = 1u64 << c.trailing_zeros();
        if factor > 1 { Some(factor) } else { None }
    } else {
        None
    }
}
