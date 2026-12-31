//! Materialize constants, external fields, and pointee values in symbolic memory.

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{
        Const as MirConst, ConstValue, Local, Operand, Place, ProjectionElem, Rvalue, StatementKind,
    },
    ty::{
        Const as TyConst, GenericParamDefKind, IntTy, Mutability, ParamConst, Ty, TyKind, UintTy,
    },
};
use z3::ast::{Ast, Bool, Int};

use super::layout::FieldVisit;
use crate::compat::typing_env_post_analysis;
use crate::contract::type_invariants::has_json_type_invariants;
use crate::contract::{ContractExpr, Property, PropertyArg};
use crate::def_ids::{
    other_api::{SizedTypeProperty, sized_type_property},
    type_ids,
};
use crate::limit::MAX_FIELD_DEPTH;
use crate::util::{mir_scan, mir_utils};

use super::state::{
    AllocBoundFact, AllocId, AllocKind, Provenance, ValueFacts, ValueSource, VmExecutor, VmValue,
};

impl<'tcx> VmExecutor<'tcx> {
    /// Materialize a struct or tuple parameter or a modeled constructor result.
    pub(crate) fn materialize_struct(&mut self, local: Local) {
        let ty = self.frame_body().local_decls[local].ty;
        let local_idx = local.as_usize();
        self.materialize_fields(local, ty);
        self.set_local(
            local,
            VmValue {
                z3_term: Int::fresh_const(&format!("param_{}", local_idx)),
                ty,
                provenance: None,
                facts: ValueFacts {
                    init: true,
                    ..Default::default()
                },
                source: ValueSource::None,
            },
        );
    }

    /// Materialize the first `count` elements of an array parameter the way an
    /// array aggregate stores them: element `i` at field path `[i]`, with the
    /// fields of a struct element below it. Returns the scalar element terms.
    pub(crate) fn materialize_array_elements(
        &mut self,
        local: Local,
        elem_ty: Ty<'tcx>,
        count: usize,
    ) -> Vec<Int> {
        let mut scalars = Vec::new();
        for i in 0..count {
            let name = format!("array_{}_idx_{}", local.as_usize(), i);
            match elem_ty.kind() {
                TyKind::Adt(adt, _) if !adt.is_enum() => {
                    self.materialize_symbolic_field(local, vec![i], elem_ty, &name);
                    self.materialize_fields_inner(local, vec![i], elem_ty);
                }
                _ if elem_ty.is_primitive() => {
                    self.materialize_symbolic_field(local, vec![i], elem_ty, &name);
                    if let Some(value) = self.field_value(local, &[i]) {
                        scalars.push(value.z3_term.clone());
                    }
                }
                _ => {}
            }
        }
        scalars
    }

    /// Materialize reachable inline fields without following pointers.
    /// When the budget is exhausted, missing slots remain unknown.
    fn input_variant(&mut self, ty: Ty<'tcx>) -> ValueSource {
        use super::value::EnumInputNode;
        if !ty.is_enum() {
            return ValueSource::None;
        }
        let mut pending = vec![(ty, None::<(usize, (Option<usize>, usize))>)];
        let mut tree: Vec<EnumInputNode> = Vec::new();
        let mut remaining = crate::limit::MAX_AGGREGATE_FIELD_WORK;
        while let Some((ty, parent)) = pending.pop() {
            if crate::limit::verify_budget_expired() {
                break;
            }
            let aggregate = matches!(ty.kind_ref(), TyKind::Tuple(_))
                || matches!(ty.kind_ref(),TyKind::Adt(adt,_) if adt.is_struct());
            let index = tree.len();
            let term = if ty.is_integral() || ty.is_bool() {
                self.fresh_integer_input("enum_payload", ty)
            } else if ty.is_enum() || aggregate {
                Int::fresh_const("enum_input")
            } else {
                continue;
            };
            let tag = if ty.is_enum()
                && ty
                    .ty_adt_def()
                    .is_some_and(|adt| !adt.variants().is_empty())
            {
                let ValueSource::KnownDiscriminant(tag) = self.symbolic_enum_source(ty) else {
                    continue;
                };
                Some(tag)
            } else {
                None
            };
            if let Some((owner, key)) = parent {
                tree[owner].fields.insert(key, index);
            }
            tree.push(EnumInputNode {
                term,
                tag,
                fields: Default::default(),
            });
            if remaining == 0 {
                continue;
            }
            if let TyKind::Adt(adt, args) = ty.kind_ref()
                && adt.is_enum()
            {
                for (variant, def) in adt.variants().iter_enumerated() {
                    for (field, def) in def.fields.iter_enumerated().take(remaining) {
                        let key = (Some(variant.as_usize()), field.as_usize());
                        pending
                            .push((mir_utils::field_ty(self.tcx, def, args), Some((index, key))));
                        remaining -= 1;
                    }
                    if remaining == 0 {
                        break;
                    }
                }
            } else if aggregate {
                for (field, ty) in self
                    .aggregate_field_tys(ty)
                    .into_iter()
                    .enumerate()
                    .take(remaining)
                {
                    pending.push((ty, Some((index, (None, field)))));
                    remaining -= 1;
                }
            }
        }
        if tree.is_empty() {
            return ValueSource::None;
        }
        ValueSource::EnumInput {
            tree: tree.into(),
            node: 0,
        }
    }

    pub(super) fn enum_input(&mut self, ty: Ty<'tcx>) -> VmValue<'tcx> {
        let mut value = VmValue::new(Int::fresh_const("enum_input"), ty);
        value.source = self.input_variant(ty);
        value.facts.init = true;
        value
    }

    pub(crate) fn materialize_enum(&mut self, local: Local) {
        let ty = self.frame_body().local_decls[local].ty;
        let value = self.enum_input(ty);
        self.set_local(local, value);
    }

    /// An opaque result can share a reference slot only when every
    /// data-carrying variant uses the same reference type at that index.
    pub(crate) fn materialize_abstract_enum(&mut self, local: Local) {
        let ty = self.frame_body().local_decls[local].ty;
        let TyKind::Adt(adt, args) = ty.kind() else {
            return;
        };
        if !adt.is_enum() {
            return;
        }
        self.materialize_enum(local);
        let mut fields = adt
            .variants()
            .iter()
            .filter_map(|v| v.fields.iter().next())
            .map(|f| mir_utils::field_ty(self.tcx, f, args));
        let Some(field) = fields.next() else { return };
        if fields.any(|ty| ty != field) {
            return;
        }
        match field.kind_ref() {
            TyKind::Ref(_, inner, Mutability::Not) if inner.is_integral() => {
                if self.materialize_external_field(local, 0, field)
                    && let Some(id) = self
                        .field_value(local, &[0])
                        .and_then(|v| v.provenance_alloc_id())
                {
                    let payload = self.fresh_integer_input("enum_pointee", *inner);
                    self.store_value(id, *inner, vec![], VmValue::new(payload, *inner));
                }
            }
            _ => {}
        }
    }

    /// Materialize a struct result using its declared or standard-library invariants.
    /// Used for skipped constructors and SafeDrop's opaque-call recovery. Pointer
    /// fields alone do not establish ownership: only an `Owning` invariant does.
    pub(crate) fn try_materialize_struct_result(&mut self, local: Local) -> bool {
        let ty = self.frame_body().local_decls[local].ty;
        let TyKind::Adt(adt, _) = ty.kind() else {
            return false;
        };
        if !adt.is_struct()
            || !(crate::contract::attr::has_rapx_struct_invariant(self.tcx, adt.did())
                || has_json_type_invariants(self.tcx, ty))
        {
            return false;
        }
        self.materialize_struct(local);
        // Fresh scalar fields have the same machine-value ranges as parameters.
        for path in self.field_paths(local) {
            if let Some(value) = self.field_value(local, &path).cloned() {
                self.constrain_integer_input(&value.z3_term, value.ty);
                // Fat pointer wrappers in a fresh result need explicit metadata.
                // Parameter fields retain their existing external-storage model.
                if let Some(pointee) = self.transparent_wrapped_ptr_pointee(value.ty)
                    && let Some(alloc_id) = value.provenance_alloc_id()
                    && self.alloc(alloc_id).slice_len().is_none()
                {
                    let elem = match pointee.kind_ref() {
                        TyKind::Slice(elem) => Some(*elem),
                        TyKind::Str => Some(self.tcx.types.u8),
                        _ => None,
                    };
                    if let Some(elem) = elem {
                        let len =
                            self.fresh_integer_input("result_slice_len", self.tcx.types.usize);
                        let bytes = Int::mul(&[&len, &self.size_sym(elem)]);
                        let allocation = self.alloc_mut(alloc_id);
                        allocation.set_known_size(bytes);
                        allocation.set_slice_len(len);
                    }
                }
            }
        }
        self.assert_value_invariants(local);
        // Preserve the whole-value representation for a unique declared owner.
        // Multiple owners remain represented by their separate pointer fields.
        self.for_each_alternative(|state| {
            if let Some(path) = state.container_ptr_field(ty)
                && state
                    .pointer_ownership_at_path(ty, &path)
                    .is_some_and(|(_, owning)| owning)
                && let Some(mut value) = state.field_value(local, &path).cloned()
            {
                value.ty = ty;
                value.facts.init = true;
                state.set_local(local, value);
            }
        });
        true
    }

    /// Lazily materialize an external typed pointee's annotated struct fields.
    /// Temporarily bind the pointer local to a separate field view so the ordinary
    /// contract evaluator can populate the pointee without overwriting the pointer.
    pub(crate) fn materialize_typed_pointee_fields(&mut self, local: Local, pointee: Ty<'tcx>) {
        let Some(pointer) = self.local_value(local).cloned() else {
            return;
        };
        let Some(prov) = pointer.provenance.as_ref() else {
            return;
        };
        let TyKind::Adt(adt, _) = pointee.kind() else {
            return;
        };
        if !adt.is_struct()
            || prov.offset.simplify().as_u64() != Some(0)
            || !matches!(
                self.alloc(prov.alloc_id).kind,
                AllocKind::External { len: None, .. }
            )
            || self.allocation_is_dead(prov.alloc_id)
            || self.content(prov.alloc_id).indexed_elements_modified
            || !self
                .content(prov.alloc_id)
                .typed_facts
                .contains(&(prov.offset.clone(), pointee))
            || self
                .content(prov.alloc_id)
                .values
                .keys()
                .any(|(ty, _)| *ty == pointee)
        {
            return;
        }
        let mut invariants = self.declared_invariants(pointee);
        // Every assumed disjunction can double the states of a visited object, so
        // leave out those about fields that the program never reads.
        invariants.retain(|invariant| {
            !matches!(invariant, Property::Or(_))
                || self.may_read_target_field(invariant, adt.did())
        });
        if invariants.is_empty() {
            return;
        }
        self.materialize_invariant_pointee(local, &pointer, pointee, invariants);
    }

    /// Whether the verification target or the current function can read a field
    /// that `invariant` of the struct `adt` describes.
    fn may_read_target_field(&self, invariant: &Property<'tcx>, adt: DefId) -> bool {
        let mut read = false;
        invariant.visit_atoms(&mut |atom| {
            if !read
                && let Some(ContractExpr::Place(place)) =
                    atom.args.first().and_then(PropertyArg::expr)
            {
                let field = place
                    .plain_field_path()
                    .and_then(|path| path.first().copied());
                read = field.is_none_or(|field| {
                    [self.target_def_id, self.current_def_id()]
                        .into_iter()
                        .any(|root| mir_scan::may_read_struct_field(self.tcx, root, adt, field))
                });
            }
        });
        read
    }

    /// Apply pointee invariants through a temporary local view of its allocation.
    fn materialize_invariant_pointee(
        &mut self,
        local: Local,
        pointer: &VmValue<'tcx>,
        pointee: Ty<'tcx>,
        invariants: Vec<Property<'tcx>>,
    ) {
        let Some(alloc_id) = pointer.provenance_alloc_id() else {
            return;
        };
        let existing_fields: Vec<_> = self
            .content(alloc_id)
            .values
            .iter()
            .filter(|((ty, path), _)| *ty == pointee && !path.is_empty())
            .map(|((_, path), value)| (path.clone(), value.clone()))
            .collect();
        let saved = self.path_state.current_frame.local_alloc.remove(&local);
        self.set_local(local, pointer.clone());
        self.materialize_fields(local, pointee);
        for (path, value) in existing_fields {
            self.set_field_value(local, path, value);
        }
        self.assert_invariants_on_local(local, invariants);
        self.for_each_alternative(|state| {
            state.store_invariant_pointee(local, alloc_id, pointee, saved);
        });
    }

    /// Move the fields of the temporary view into the pointee allocation and
    /// restore the pointer local.
    fn store_invariant_pointee(
        &mut self,
        local: Local,
        alloc_id: AllocId,
        pointee: Ty<'tcx>,
        saved: Option<AllocId>,
    ) {
        self.assert_nested_bounded_init_invariants_for_value(local, pointee);
        let fields: Vec<_> = self
            .field_paths(local)
            .into_iter()
            .filter_map(|path| {
                self.field_value(local, &path)
                    .cloned()
                    .map(|value| (path, value))
            })
            .collect();
        self.path_state.current_frame.local_alloc.remove(&local);
        if let Some(saved) = saved {
            self.path_state
                .current_frame
                .local_alloc
                .insert(local, saved);
        }
        for (path, value) in fields {
            self.store_value(alloc_id, pointee, path, value);
        }
    }

    /// Give a symbolic enum pointer field a discriminant independent of its payload.
    fn symbolic_enum_pointer_field_source(&mut self, ty: Ty<'tcx>) -> ValueSource {
        if self.transparent_enum_ptr_pointee(ty).is_none() {
            return ValueSource::None;
        }
        self.symbolic_enum_source(ty)
    }

    pub(super) fn symbolic_enum_source(&mut self, ty: Ty<'tcx>) -> ValueSource {
        let TyKind::Adt(adt, _) = ty.kind() else {
            return ValueSource::None;
        };
        let discr = Int::fresh_const("enum_field_discriminant");
        let alternatives: Option<Vec<Bool>> = adt
            .variants()
            .iter_enumerated()
            .map(|(index, _)| {
                self.variant_discriminant_term(ty, index)
                    .map(|term| discr.eq(&term))
            })
            .collect();
        let Some(alternatives) = alternatives else {
            return ValueSource::None;
        };
        let alternatives: Vec<_> = alternatives.iter().collect();
        self.push_path_constraint(Bool::or(&alternatives));
        ValueSource::KnownDiscriminant(discr)
    }

    /// Allocate the typed extent of a reference target, including slice metadata.
    /// Shared by direct reference parameters and reference fields.
    pub(super) fn allocate_typed_referent(&mut self, pointee_ty: Ty<'tcx>) -> (AllocId, Int) {
        match pointee_ty.kind_ref() {
            TyKind::Slice(_) | TyKind::Str => {
                let elem_ty = pointee_ty.sequence_element_type(self.tcx);
                let len = self.fresh_integer_input("slice_len", self.tcx.types.usize);
                let size = self.size_sym(elem_ty);
                // Bound total bytes; a ZST slice can have `usize::MAX` elements.
                let byte_size = Int::mul(&[&len, &size]);
                self.push_path_constraint(byte_size.le(&self.isize_max()));
                let align = self.align_sym(elem_ty);
                self.allocate_slice(len, size, align, Some(elem_ty))
            }
            TyKind::Array(elem_ty, const_len) => {
                let len = self.const_len_term(const_len);
                let size = self.size_sym(*elem_ty);
                let align = self.align_sym(*elem_ty);
                self.allocate_slice(len, size, align, Some(*elem_ty))
            }
            _ => {
                let align = self.align_sym(pointee_ty);
                let size = self.size_sym(pointee_ty);
                self.allocate_with_kind(size, align, Some(pointee_ty), AllocKind::Object)
            }
        }
    }

    /// Materialize a reference, DST slice, or supported owner field as external storage.
    /// Derive the storage type and reference lifetime from the field type.
    /// Return false when the field needs another materialization strategy.
    fn materialize_external_field(&mut self, local: Local, idx: usize, field_ty: Ty<'tcx>) -> bool {
        let (pointee_ty, alive_region) = match field_ty.kind_ref() {
            TyKind::Ref(region, pointee, _) => (*pointee, Some(*region)),
            TyKind::Slice(_) => (field_ty, None),
            TyKind::Adt(adt, args)
                if type_ids::is_std_box(adt.did()) || type_ids::is_std_vec(adt.did()) =>
            {
                let Some(pointee) = args.first().and_then(|arg| arg.as_type()) else {
                    return false;
                };
                (pointee, None)
            }
            _ => return false,
        };
        let elem_ty = match pointee_ty.kind_ref() {
            TyKind::Slice(elem) => *elem,
            _ => pointee_ty,
        };
        let (alloc_id, base) = if matches!(field_ty.kind(), TyKind::Ref(..) | TyKind::Slice(_)) {
            self.allocate_typed_referent(pointee_ty)
        } else {
            let align = self.align_sym(elem_ty);
            self.allocate_external(None, align, Some(elem_ty))
        };
        let initialized = !crate::def_ids::strips_to_maybe_uninit(pointee_ty);
        self.content_mut(alloc_id).facts.init = initialized;
        if let Some(region) = alive_region {
            self.alloc_mut(alloc_id).liveness = Some(region);
        }
        let mut facts = ValueFacts {
            non_null: true,
            init: initialized,
            ..Default::default()
        };
        self.restrict_shared_writes(
            field_ty,
            &base,
            self.slice_len_of_alloc(alloc_id),
            &mut facts,
        );
        self.set_field_value(
            local,
            vec![idx],
            VmValue {
                z3_term: base,
                ty: field_ty,
                provenance: Some(Provenance {
                    alloc_id,
                    offset: self.int(0),
                    offset_kind: None,
                }),
                facts,
                source: ValueSource::None,
            },
        );
        true
    }

    /// The length metadata of a raw slice pointer input. A raw pointer may
    /// carry any `usize` length, so it gets a fresh `usize` term.
    pub(crate) fn raw_slice_len_source(&mut self, pointee: Ty<'tcx>, prefix: &str) -> ValueSource {
        match pointee.kind() {
            TyKind::Slice(_) | TyKind::Str => {
                ValueSource::SliceLen(self.fresh_integer_input(prefix, self.tcx.types.usize))
            }
            _ => ValueSource::None,
        }
    }

    /// Initialize a pointer field without inferring relationships from its type.
    /// Raw pointers remain opaque until a contract or an operation establishes provenance.
    fn init_ptr_field(&mut self, local: Local, field_path: Vec<usize>, field_ty: Ty<'tcx>) -> bool {
        if let TyKind::RawPtr(pointee, _) = field_ty.kind_ref() {
            let mut value = VmValue::new(Int::fresh_const("raw_field"), field_ty);
            value.source = self.raw_slice_len_source(*pointee, "slice_len");
            self.set_field_value(local, field_path, value);
            return true;
        }
        let Some(pointee) = self.transparent_wrapped_ptr_pointee(field_ty) else {
            return false;
        };
        let source = self.symbolic_enum_pointer_field_source(field_ty);
        let tail = self.unsized_tail_layout(pointee);
        let tail_len = tail.map(|_| Int::fresh_const("field_len"));
        let size = if let (Some((elem, offset, align)), Some(len)) = (tail, tail_len.as_ref()) {
            self.push_path_constraint(len.ge(&self.int(0)));
            let data_size = Int::mul(&[len, &self.size_sym(elem)]);
            // The complete DST includes padding up to its aggregate alignment.
            let rounded = Int::add(&[&self.int(offset + align - 1), &data_size]);
            let align = self.int(align);
            Some(Int::mul(&[&rounded.div(&align), &align]))
        } else {
            None
        };
        let (alloc_id, _) = self.allocate_external(size, self.int(1), Some(pointee));
        if let Some(len) = tail_len {
            self.alloc_mut(alloc_id).set_slice_len(len);
        }
        // Pointer wrappers alone do not establish the validity of their
        // pointees. Materialize annotated pointees after Typed is established.
        if !matches!(pointee.kind(), TyKind::Adt(adt, _) if crate::contract::attr::has_rapx_struct_invariant(self.tcx, adt.did()))
        {
            self.decompose_pointee_fields(alloc_id, Vec::new(), pointee, pointee, 0, Some(0));
            self.assert_alloc_pointee_invariants(alloc_id, pointee);
        }
        let value = VmValue {
            z3_term: Int::fresh_const("pointer_field"),
            ty: field_ty,
            provenance: Some(Provenance {
                alloc_id,
                offset: self.int(0),
                offset_kind: None,
            }),
            facts: ValueFacts {
                init: true,
                ..Default::default()
            },
            source,
        };
        self.set_field_value(local, field_path, value);
        true
    }

    /// Apply pointee invariants only after contracts establish a complete initialized object.
    pub(crate) fn assert_initialized_pointee_invariants(&mut self, local: Local) {
        let pointers: Vec<_> = self
            .field_paths(local)
            .into_iter()
            .filter_map(|path| self.field_value(local, &path).cloned())
            .collect();
        for pointer in pointers {
            let Some(alloc_id) = pointer.provenance_alloc_id() else {
                continue;
            };
            let Some(pointee) = self.alloc(alloc_id).element_ty.as_ty() else {
                continue;
            };
            if self.allocation_is_dead(alloc_id) || !self.content(alloc_id).facts.init {
                continue;
            }
            if !self.contains_bounded_init_invariants(pointee) {
                continue;
            }
            let invariants = self.bounded_init_invariants(pointee);
            let size = self.size_sym_read(pointee);
            let whole_object = self.alloc(alloc_id).bounds.iter().any(|bound| match bound {
                AllocBoundFact::Object { address, ty, .. } => {
                    address == &pointer.z3_term && *ty == pointee
                }
                AllocBoundFact::Bytes {
                    address,
                    size: bound_size,
                } => address == &pointer.z3_term && self.path_implies(&bound_size.eq(&size)),
            });
            if whole_object {
                self.materialize_invariant_pointee(local, &pointer, pointee, invariants);
            }
        }
    }

    /// Element type, tail offset, and aggregate alignment for a slice/str-tailed DST.
    fn unsized_tail_layout(&self, ty: Ty<'tcx>) -> Option<(Ty<'tcx>, u64, u64)> {
        let TyKind::Adt(adt, substs) = ty.kind() else {
            return None;
        };
        if !adt.is_struct() {
            return None;
        }
        let fields = &adt.non_enum_variant().fields;
        let index = fields.len().checked_sub(1)?;
        let tail_ty = mir_utils::field_ty(self.tcx, fields.iter().last()?, substs);
        let elem = match tail_ty.kind_ref() {
            TyKind::Slice(elem) => *elem,
            TyKind::Str => self.tcx.types.u8,
            _ => return None,
        };
        let layout = mir_utils::layout_of_ty(self.tcx, self.current_def_id(), ty)?;
        Some((
            elem,
            layout.fields.offset(index).bytes(),
            mir_utils::layout_align_bytes(&layout),
        ))
    }

    /// Give each field a stable symbolic value across repeated reads.
    fn materialize_fields(&mut self, local: Local, ty: Ty<'tcx>) {
        self.materialize_fields_inner(local, Vec::new(), ty);
    }

    /// `prefix` locates the current aggregate within the local.
    fn materialize_fields_inner(&mut self, local: Local, prefix: Vec<usize>, ty: Ty<'tcx>) {
        let mut leaves = Vec::new();
        let complete = self.visit_aggregate_fields(ty, |field, path| {
            let aggregate = matches!(field.kind(), TyKind::Tuple(_))
                || matches!(field.kind(), TyKind::Adt(adt, _) if !adt.is_enum());
            if path.is_empty() {
                return Some(if aggregate {
                    FieldVisit::Descend
                } else {
                    FieldVisit::Skip
                });
            }
            if aggregate && self.transparent_wrapped_ptr_pointee(field).is_none() {
                return Some(FieldVisit::Descend);
            }
            let mut full = prefix.clone();
            full.extend_from_slice(path);
            leaves.push((full, field));
            Some(FieldVisit::Match)
        });
        if complete.is_none() {
            self.record_unsupported_effect("incomplete aggregate field materialization");
            return;
        }
        for (path, field) in leaves {
            if !self.init_ptr_field(local, path.clone(), field) {
                self.materialize_symbolic_field(local, path, field, "field");
            }
        }
    }

    /// Materialize a referenced struct's fields, including nested JSON invariant targets.
    pub(super) fn materialize_referent_fields(&mut self, local: Local, pointee_ty: Ty<'tcx>) {
        let TyKind::Adt(adt, args) = pointee_ty.kind() else {
            return;
        };
        if adt.is_enum() {
            return;
        }
        let shared = matches!(
            self.frame_body().local_decls[local].ty.kind_ref(),
            TyKind::Ref(_, _, Mutability::Not)
        );
        let has_json_invariants = has_json_type_invariants(self.tcx, pointee_ty);
        for (index, field) in adt.non_enum_variant().fields.iter().enumerate() {
            let field_ty = mir_utils::field_ty(self.tcx, field, args);
            if self.init_ptr_field(local, vec![index], field_ty) {
                continue;
            }
            if (has_json_invariants || self.contains_bounded_init_invariants(field_ty))
                && matches!(field_ty.kind(), TyKind::Adt(..))
            {
                // Keep nested owner fields addressable by the pointee's contracts.
                self.materialize_fields_inner(local, vec![index], field_ty);
                continue;
            }
            if self.materialize_external_field(local, index, field_ty) {
                continue;
            }
            if field_ty.is_primitive() || field_ty.is_enum() {
                let name = format!("ref_field_{}_{}", local.as_usize(), index);
                self.materialize_symbolic_field(local, vec![index], field_ty, &name);
            } else if shared && matches!(field_ty.kind_ref(), TyKind::Adt(..) | TyKind::Tuple(..)) {
                // Keep nested integer reads stable across typed and byte views.
                // Do not follow pointers or interpret union storage.
                let env = typing_env_post_analysis(self.tcx, self.current_def_id());
                if !field_ty.is_freeze(self.tcx, env) {
                    continue;
                }
                let mut fields = Vec::new();
                let _ = self.visit_aggregate_fields(field_ty, |ty, path| {
                    Some(match ty.kind_ref() {
                        TyKind::Tuple(_) => FieldVisit::Descend,
                        TyKind::Adt(def, _) if def.is_struct() => FieldVisit::Descend,
                        TyKind::Int(_) | TyKind::Uint(_) => {
                            let mut full = vec![index];
                            full.extend_from_slice(path);
                            fields.push((full, ty));
                            FieldVisit::Match
                        }
                        _ => FieldVisit::Skip,
                    })
                });
                for (path, ty) in fields {
                    self.materialize_symbolic_field(local, path, ty, "ref_field");
                }
            }
        }
    }

    fn materialize_symbolic_field(
        &mut self,
        local: Local,
        path: Vec<usize>,
        ty: Ty<'tcx>,
        name: &str,
    ) {
        let source = self.input_variant(ty);
        self.set_field_value(
            local,
            path,
            VmValue {
                z3_term: Int::fresh_const(name),
                ty,
                provenance: None,
                facts: ValueFacts {
                    init: true,
                    ..Default::default()
                },
                source,
            },
        );
    }

    /// Rebuild a target-endian scalar from initialized bytes, or return `None` for gaps.
    pub(super) fn term_from_bytes(
        &self,
        alloc_id: AllocId,
        offset: &Int,
        ty: Ty<'tcx>,
    ) -> Option<Int> {
        let size = self.known_size_of_ty(ty)?;
        let mut term = self.int(0);
        let radix = self.int(256);
        for j in (0..size).rev() {
            let index = self.byte_index(size, j);
            let (root, offset) = self.storage_location(alloc_id, &(offset + self.int(index)));
            let b = self.initialized_byte(root, &offset)?;
            term = Int::add(&[&Int::mul(&[&term, &radix]), &b]);
        }
        Some(self.wrap_integer_term(ty, &term).simplify())
    }

    /// Materialize pointee fields in an allocation, including nested ADTs.
    /// `root_ty` distinguishes cast views; `byte_offset` locates prior byte writes.
    pub(crate) fn decompose_pointee_fields(
        &mut self,
        alloc_id: AllocId,
        field_prefix: Vec<usize>,
        ty: Ty<'tcx>,
        root_ty: Ty<'tcx>,
        depth: usize,
        byte_offset: Option<usize>,
    ) {
        if depth >= MAX_FIELD_DEPTH {
            return;
        }
        let fields = match ty.kind() {
            TyKind::Adt(adt_def, substs) if !adt_def.is_enum() => adt_def
                .non_enum_variant()
                .fields
                .iter()
                .map(|field| mir_utils::field_ty(self.tcx, field, substs))
                .collect::<Vec<_>>(),
            TyKind::Tuple(fields) => fields.iter().collect::<Vec<_>>(),
            _ => return,
        };
        for (idx, field_ty) in fields.into_iter().enumerate() {
            let field_off = byte_offset.and_then(|base| {
                let offset = usize::try_from(self.field_offset_in_bytes(ty, idx)?).ok()?;
                base.checked_add(offset)
            });
            let mut field_path = field_prefix.clone();
            field_path.push(idx);
            if self.load_value(alloc_id, root_ty, &field_path).is_some() {
                continue;
            }
            let mut value = if let Some(pointee) = self.transparent_wrapped_ptr_pointee(field_ty) {
                let source = self.symbolic_enum_pointer_field_source(field_ty);
                let align = self.int(1);
                let (field_alloc, _) = self.allocate_external(None, align, Some(pointee));
                self.content_mut(field_alloc).facts.init = true;
                let term = Int::fresh_const(&format!("pointee_nn_{idx}"));
                let mut value = VmValue::new(term, field_ty);
                value.provenance = Some(Provenance {
                    alloc_id: field_alloc,
                    offset: self.int(0),
                    offset_kind: None,
                });
                value.source = source;
                self.decompose_pointee_fields(
                    field_alloc,
                    Vec::new(),
                    pointee,
                    pointee,
                    depth + 1,
                    Some(0),
                );
                value
            } else {
                match field_ty.kind_ref() {
                    TyKind::Adt(_, _) | TyKind::Tuple(_) => {
                        self.decompose_pointee_fields(
                            alloc_id,
                            field_path,
                            field_ty,
                            root_ty,
                            depth + 1,
                            field_off,
                        );
                        continue;
                    }
                    TyKind::Uint(_)
                    | TyKind::Int(_)
                    | TyKind::Float(_)
                    | TyKind::Bool
                    | TyKind::Char => {
                        // Reuse bytes written through another view when available.
                        let term = field_off
                            .and_then(|off| {
                                self.term_from_bytes(alloc_id, &self.int(off as u64), field_ty)
                            })
                            .unwrap_or_else(|| Int::fresh_const(&format!("pointee_field_{idx}")));
                        VmValue::new(term, field_ty)
                    }
                    TyKind::Array(elem_ty, const_len) => {
                        let align = self.align_sym(*elem_ty);
                        let size = self.size_sym(*elem_ty);
                        // Retain the array length even when the element size is zero.
                        let (field_alloc, base) = self.allocate_slice(
                            self.const_len_term(const_len),
                            size,
                            align,
                            Some(*elem_ty),
                        );
                        self.content_mut(field_alloc).facts.init = true;
                        let mut value = VmValue::new(base, field_ty);
                        value.provenance = Some(Provenance {
                            alloc_id: field_alloc,
                            offset: self.int(0),
                            offset_kind: None,
                        });
                        value
                    }
                    _ => continue,
                }
            };
            value.facts.init = true;
            self.store_value(alloc_id, root_ty, field_path, value);
        }
    }

    /// If `operand` is a constant reference to a byte array (e.g. `b"hello\0"`),
    /// extract the raw bytes and create a tracked allocation. Updates `val`
    /// in-place with the proper provenance and invariants.
    pub(crate) fn try_materialize_const_bytes(
        &mut self,
        val: &mut VmValue<'tcx>,
        operand: &Operand<'tcx>,
    ) {
        let pointee_ty = match val.ty.kind_ref() {
            TyKind::Ref(_, inner_ty, _) | TyKind::RawPtr(inner_ty, _) => *inner_ty,
            _ => return,
        };
        match pointee_ty.kind() {
            TyKind::Ref(..) if matches!(operand, Operand::Constant(_)) => {
                let mut inner = VmValue::new(val.z3_term.clone(), pointee_ty);
                self.try_materialize_const_bytes(&mut inner, operand);
                if inner.provenance.is_none() {
                    return;
                }
                let size = self.size_sym(pointee_ty);
                let align = self.align_sym(pointee_ty);
                let (slot, base) =
                    self.allocate_with_kind(size, align, Some(pointee_ty), AllocKind::Object);
                self.store_value(slot, pointee_ty, Vec::new(), inner);
                self.content_mut(slot).facts.init = true;
                self.alloc_mut(slot).liveness = Some(self.tcx.lifetimes.re_static);
                val.z3_term = base;
                val.provenance = Some(Provenance {
                    alloc_id: slot,
                    offset: self.int(0),
                    offset_kind: None,
                });
                val.facts.non_null = true;
                val.facts.read_only = true;
                val.facts.init = true;
            }
            TyKind::Array(elem_ty, _) | TyKind::Slice(elem_ty) => {
                let is_byte = matches!(
                    elem_ty.kind(),
                    TyKind::Uint(UintTy::U8) | TyKind::Int(IntTy::I8)
                );
                if is_byte {
                    let bytes_opt = mir_utils::const_operand_bytes(self.tcx, operand)
                        .or_else(|| self.trace_to_const_bytes(operand));
                    if let Some(bytes) = bytes_opt {
                        let size = self.int(bytes.len() as u64);
                        let align = self.align_sym(pointee_ty);
                        let (alloc_id, base) = self.allocate_with_kind(
                            size,
                            align,
                            Some(pointee_ty),
                            AllocKind::Object,
                        );
                        self.content_mut(alloc_id).facts.init = true;
                        self.alloc_mut(alloc_id).liveness = Some(self.tcx.lifetimes.re_static);
                        for (i, &b) in bytes.iter().enumerate() {
                            self.record_byte_value(alloc_id, i, self.int(b as u64));
                        }
                        val.source = ValueSource::ConstBytes(bytes);
                        val.z3_term = base;
                        val.provenance = Some(Provenance {
                            alloc_id,
                            offset: self.int(0),
                            offset_kind: None,
                        });
                        // Constant bytes remain immutable after a raw-pointer cast.
                        val.facts = ValueFacts {
                            non_null: true,
                            read_only: true,
                            init: true,
                            ..Default::default()
                        };
                    }
                }
            }
            _ => {}
        }
    }

    pub(crate) fn trace_to_const_bytes(&self, operand: &Operand<'tcx>) -> Option<Vec<u8>> {
        let place = match operand {
            Operand::Copy(p) | Operand::Move(p) => p,
            _ => return None,
        };
        let base_local = if place.projection.is_empty()
            || (place.projection.len() == 1
                && matches!(
                    place.projection.first().map(|p| p.kind()),
                    Some(ProjectionElem::Deref)
                )) {
            place.local
        } else {
            return None;
        };
        for block in self.frame_body().basic_blocks.iter() {
            for stmt in &block.statements {
                if let StatementKind::Assign(assign) = &stmt.kind {
                    let (dest, rvalue) = &**assign;
                    if dest.local != base_local || !dest.projection.is_empty() {
                        continue;
                    }
                    match rvalue {
                        Rvalue::Use(op, ..) => {
                            return mir_utils::const_operand_bytes(self.tcx, op)
                                .or_else(|| self.trace_to_const_bytes(op));
                        }
                        Rvalue::Ref(_, _, p) => {
                            let op = Operand::Copy(*p);
                            return self.trace_to_const_bytes(&op);
                        }
                        _ => return None,
                    }
                }
            }
        }
        None
    }

    /// Propagate a source place's per-field values to a reference destination,
    /// shifting the field path by the source place's `Field` projection prefix.
    /// E.g. for `_3 = &(_1.0)` where `_1` is a `Handle { node: NodeRef { node:
    /// NonNull<..>, .. }, .. }`, the nested `NonNull`'s field value stored at
    /// path `[0, 1]` becomes available at `_3`'s path `[1]`, so an inlined
    /// callee that dereferences `_3` and reads its `node` field sees the
    /// provenance of the underlying allocation.
    pub(crate) fn propagate_field_values_to_ref(
        &mut self,
        source_place: &Place<'tcx>,
        dest: Local,
    ) {
        // Support both `&(local.field...)` (Field projection prefix) and
        // `&(*local)` (reborrow of a reference, pure Deref).  In the latter
        // case the reference's own per-field values already describe the
        // pointee, so they are copied unchanged.
        let only_field_deref = source_place
            .projection
            .iter()
            .all(|p| matches!(p.kind(), ProjectionElem::Field(..) | ProjectionElem::Deref));
        if !only_field_deref {
            return;
        }
        let field_prefix: Vec<usize> = source_place
            .projection
            .iter()
            .filter_map(|p| match p.kind() {
                ProjectionElem::Field(fi, _) => Some(fi.as_usize()),
                _ => None,
            })
            .collect();
        // ADT borrows expose stable scalar fields to inlined methods.
        let empty_proj = source_place.projection.is_empty();
        let (mutable_adt, shared_adt) = match self.frame_body().local_decls[dest].ty.kind_ref() {
            TyKind::Ref(_, inner, mutability) if matches!(inner.kind_ref(), TyKind::Adt(..)) => (
                *mutability == Mutability::Mut,
                *mutability == Mutability::Not,
            ),
            _ => (false, false),
        };
        let keys: Vec<Vec<usize>> = self.field_paths(source_place.local);
        for path in keys {
            let Some(rest) = path.strip_prefix(field_prefix.as_slice()) else {
                continue;
            };
            if rest.is_empty() {
                continue;
            }
            if let Some(v) = self.field_value(source_place.local, &path).cloned() {
                if v.provenance.is_none()
                    && ((empty_proj && !mutable_adt && !shared_adt)
                        || (shared_adt && !self.shared_field_is_stable(source_place.local, &path)))
                {
                    continue;
                }
                self.set_field_value(dest, rest.to_vec(), v);
            }
        }
    }

    /// A shared borrow may reuse a field snapshot only if no field on its path has interior mutability.
    fn shared_field_is_stable(&self, local: Local, path: &[usize]) -> bool {
        let root_ty = self.frame_body().local_decls[local].ty;
        let env = typing_env_post_analysis(self.tcx, self.path_state.current_frame.current_def_id);
        (1..=path.len()).all(|depth| {
            mir_utils::projected_field_ty(self.tcx, root_ty, &path[..depth])
                .is_some_and(|ty| ty.is_freeze(self.tcx, env))
        })
    }

    pub(crate) fn propagate_byte_values_to_ref(
        &mut self,
        source_place: &Place<'tcx>,
        ref_val: &VmValue<'tcx>,
    ) {
        let Some(src_alloc_id) = self
            .path_state
            .current_frame
            .local_alloc
            .get(&source_place.local)
            .copied()
        else {
            return;
        };
        let Some(ref_alloc_id) = ref_val.provenance_alloc_id() else {
            return;
        };
        if src_alloc_id == ref_alloc_id {
            return; // same allocation, bytes already there
        }
        self.copy_byte_tracking(src_alloc_id, 0, None, ref_alloc_id);
    }

    /// Return the per-field types for an aggregate's operands.
    pub(crate) fn aggregate_field_tys(&self, ty: Ty<'tcx>) -> Vec<Ty<'tcx>> {
        match ty.kind_ref() {
            TyKind::Array(elem_ty, _len) => {
                vec![*elem_ty]
            }
            TyKind::Tuple(elems) => elems.iter().collect(),
            TyKind::Adt(adt_def, substs) => {
                if adt_def.is_enum() {
                    return vec![];
                }
                let variant = adt_def.non_enum_variant();
                variant
                    .fields
                    .iter()
                    .map(|f| mir_utils::field_ty(self.tcx, f, substs))
                    .collect()
            }
            _ => vec![],
        }
    }

    /// Materialize the Vec returned by the no-MIR slice-to-Vec call effect.
    pub(super) fn materialize_vec_result(
        &mut self,
        local: Local,
        buffer: AllocId,
        base: Int,
        element: Ty<'tcx>,
        len: Int,
        capacity: Int,
    ) {
        let ty = self.frame_body().local_decls[local].ty;
        self.alloc_mut(buffer).owning = Some(base.clone());
        // The header lives on the stack, its pointer refers to the buffer.
        let pointer = |ty, id| VmValue {
            z3_term: base.clone(),
            ty,
            provenance: Some(Provenance {
                alloc_id: id,
                offset: Int::from_u64(0),
                offset_kind: None,
            }),
            facts: ValueFacts {
                non_null: true,
                init: true,
                in_bounds: true,
                ..ValueFacts::default()
            },
            source: ValueSource::None,
        };
        self.ensure_local_allocation(local);
        let slot = self.path_state.current_frame.local_alloc[&local];
        self.set_local(local, pointer(ty, slot));
        let (Some(ptr_path), Some(len_index)) =
            (self.container_ptr_field(ty), Self::vec_len_field(ty))
        else {
            self.record_unsupported_effect("unresolved Vec fields");
            return;
        };
        self.set_field_value(local, ptr_path, pointer(element, buffer));
        self.set_field_value(
            local,
            vec![len_index],
            VmValue::new(len, self.tcx.types.usize),
        );
        if let Some(path) = self.vec_capacity_path(ty)
            && let Some(field_ty) = mir_utils::projected_field_ty(self.tcx, ty, &path)
        {
            self.set_field_value(local, path, VmValue::new(capacity, field_ty));
        }
    }

    /// Return the symbolic term and Rust type of a const generic parameter.
    pub(crate) fn symbolic_const_generic(&self, index: u32) -> Option<(Int, Ty<'tcx>)> {
        let generics = self
            .tcx
            .generics_of(self.path_state.current_frame.current_def_id);
        if index as usize >= generics.count() {
            return None;
        }
        let param = generics.param_at(index as usize, self.tcx);
        if !matches!(param.kind, GenericParamDefKind::Const { .. }) {
            return None;
        }
        let ty = self
            .tcx
            .type_of(param.def_id)
            .instantiate_identity()
            .skip_norm_wip();
        let value = TyConst::new_param(self.tcx, ParamConst::new(index, param.name));
        let term = Int::new_const(format!("const_{:?}", MirConst::Ty(ty, value)));
        Some((term, ty))
    }

    pub(crate) fn materialize_const_adt(&mut self, local: Local, constant: &MirConst<'tcx>) {
        if let MirConst::Unevaluated(uneval, _) = constant
            && sized_type_property(self.tcx, uneval.def) == Some(SizedTypeProperty::Layout)
            && !uneval.args.is_empty()
            && let Some((size, align)) = self.alloc_layout_fields(constant.ty())
        {
            let ty = uneval.args.type_at(0);
            for (index, term) in [(size, self.size_sym(ty)), (align, self.align_sym(ty))] {
                if let Some(field_ty) =
                    mir_utils::projected_field_ty(self.tcx, constant.ty(), &[index])
                {
                    self.set_field_value(local, vec![index], VmValue::new(term, field_ty));
                }
            }
            return;
        }
        self.materialize_const_fields(local, Vec::new(), constant);
    }

    /// Materialize scalar fields nested inside a constant aggregate.
    pub(crate) fn materialize_const_fields(
        &mut self,
        local: Local,
        prefix: Vec<usize>,
        constant: &MirConst<'tcx>,
    ) {
        self.visit_const_fields(prefix, constant, |state, path, value| {
            state.set_field_value(local, path, value);
        });
    }

    pub(super) fn visit_const_fields(
        &mut self,
        prefix: Vec<usize>,
        constant: &MirConst<'tcx>,
        mut visit: impl FnMut(&mut Self, Vec<usize>, VmValue<'tcx>),
    ) {
        // Constant values can differ at every occurrence of the same type.
        // Destructure each active variant and charge for every stored path.
        let mut work = crate::limit::MAX_AGGREGATE_FIELD_WORK;
        let mut pending = vec![(prefix, *constant)];
        while let Some((prefix, constant)) = pending.pop() {
            if crate::limit::verify_budget_expired() {
                return;
            }
            let Some((_, fields)) = mir_utils::const_destructure(self.tcx, &constant) else {
                continue;
            };
            for (index, (value, ty)) in fields.into_iter().enumerate() {
                let Some(remaining) = work.checked_sub(prefix.len() + 1) else {
                    self.record_unsupported_effect("incomplete constant field materialization");
                    return;
                };
                work = remaining;
                let mut path = prefix.clone();
                path.push(index);
                let term = self.const_field_term(&value, ty);
                visit(self, path.clone(), VmValue::new(term, ty));
                if matches!(ty.kind(), TyKind::Tuple(..))
                    || matches!(ty.kind(), TyKind::Adt(adt, _) if adt.is_struct())
                {
                    pending.push((path, MirConst::Val(value, ty)));
                }
            }
        }
    }

    fn const_field_term(&self, val: &ConstValue, ty: Ty<'tcx>) -> Int {
        if let Some(scalar) = (*val).try_to_scalar_int() {
            if let Some(term) = self.scalar_bits_term(ty, scalar.to_bits(scalar.size())) {
                return term;
            }
        }
        let name = format!(
            "const_field_{}",
            format!("{val:?}").replace([':', '#', ' '], "_")
        );
        Int::new_const(name.as_str())
    }
}
