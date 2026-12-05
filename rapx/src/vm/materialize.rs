//! Materialize constants, external fields, and pointee values in symbolic memory.

use rustc_middle::{
    mir::{
        Const as MirConst, ConstValue, Local, Operand, Place, ProjectionElem, Rvalue, StatementKind,
    },
    ty::{
        Const as TyConst, GenericParamDefKind, IntTy, Mutability, ParamConst, Region, Ty, TyKind,
        UintTy,
    },
};
use z3::ast::{Ast, Bool, Int};

use crate::compat::{FxHashMap, typing_env_post_analysis};
use crate::def_ids::type_ids;
use crate::limit::MAX_FIELD_DEPTH;
use crate::util::mir_utils;

use super::state::{AllocId, AllocKind, OffsetKind, Provenance, ValueFacts, ValueSource, VmExecutor, VmValue};

impl<'z3, 'tcx> VmExecutor<'z3, 'tcx> {
    /// Materialize a struct parameter or a modeled constructor result.
    pub(crate) fn materialize_struct(&mut self, local: Local) {
        let ty = self.frame_body().local_decls[local].ty;
        let local_idx = local.as_usize();
        self.materialize_fields(local, ty);
        self.set_local(local, VmValue {
            z3_term: Int::fresh_const(self.z3_ctx, &format!("param_{}", local_idx)),
            ty,
            provenance: None,
            facts: ValueFacts { init: true, ..Default::default() },
            source: ValueSource::None,
        });
    }

    /// Represent an enum parameter as an opaque symbolic value.
    pub(crate) fn materialize_enum(&mut self, local: Local) {
        // TODO: Materialize enum discriminants and payloads together.
        let ty = self.frame_body().local_decls[local].ty;
        let term = Int::fresh_const(self.z3_ctx, &format!("param_{}", local.as_usize()));
        self.set_local(local, VmValue::new(term, ty));
    }

    /// Materialize a known owning container when its constructor MIR is not executed.
    /// The MIR local supplies both the container type and the symbolic value names.
    pub(crate) fn materialize_container_without_mir(&mut self, local: Local) -> bool {
        let ty = self.frame_body().local_decls[local].ty;
        let TyKind::Adt(adt_def, substs) = ty.kind() else {
            return false;
        };
        let is_vec = type_ids::is_std_vec(adt_def.did());
        let is_string = type_ids::is_std_string(adt_def.did());
        let is_cstring = type_ids::is_std_cstring(adt_def.did());
        if !(type_ids::is_std_box(adt_def.did()) || is_vec || is_string || is_cstring) {
            return false;
        }
        let local_idx = local.as_usize();
        let heap_ty = if is_string {
            self.tcx.types.u8
        } else {
            substs.first().and_then(|s| s.as_type()).unwrap_or(ty)
        };
        let slice_elem = match heap_ty.kind() {
            TyKind::Slice(elem) if !is_vec && !is_cstring => Some(*elem),
            TyKind::Str if !is_vec && !is_cstring => Some(self.tcx.types.u8),
            _ => None,
        };
        let heap_size = self.size_of_ty(heap_ty);
        let heap_align = self.align_sym(slice_elem.unwrap_or(heap_ty));
        // An unknown layout such as `Node<T>` takes its symbolic size, as a
        // parameter's pointee does.
        let heap_size_term = match self.known_size_of_ty(heap_ty) {
            Some(size) => Int::from_u64(self.z3_ctx, size.max(1)),
            None => self.size_sym(heap_ty),
        };
        let mut modeled_len = None;
        // Vec/CString can hold many elements — use an external allocation so
        // Allocated checks can pass for arbitrary capacity queries.
        let (heap_alloc_id, heap_base) = if let Some(elem) = slice_elem {
            let len = self.fresh_integer_input(
                &format!("slice_len_{}", local_idx),
                self.tcx.types.usize,
            );
            let zero = Int::from_u64(self.z3_ctx, 0);
            self.path_state.constraints.assertions.push(len.ge(&zero));
            let elem_size = self.size_sym(elem);
            self.allocate_slice(len, elem_size, heap_align, Some(elem))
        } else if is_vec || is_string {
            let cap = self.fresh_integer_input(
                &format!("vec_cap_{}", local_idx),
                self.tcx.types.usize,
            );
            let len = self.fresh_integer_input(
                &format!("vec_len_{}", local_idx),
                self.tcx.types.usize,
            );
            modeled_len = Some(len.clone());
            self.materialize_vec_len_cap(cap.clone(), len.clone(), heap_size);
            let elem_size = self.size_sym(heap_ty);
            let bytes = Int::mul(self.z3_ctx, &[&cap, &elem_size]);
            let (alloc_id, base) = self.allocate_with_kind(bytes, heap_align, Some(heap_ty), AllocKind::External);
            self.alloc_mut(alloc_id).set_slice_len(len);
            (alloc_id, base)
        } else if is_cstring {
            let max_size = Int::from_u64(self.z3_ctx, i64::MAX as u64);
            self.allocate_with_kind(max_size, heap_align.clone(), Some(heap_ty), AllocKind::External)
        } else {
            self.allocate_with_kind(heap_size_term, heap_align, Some(heap_ty), AllocKind::Object)
        };
        let facts = ValueFacts { non_null: true, init: true, ..Default::default() };
        self.content_mut(heap_alloc_id).facts.init = true;
        // Also expose the container's owning pointer field (Box's inner
        // `Unique<T>.pointer` → `NonNull<T>`, Vec's `buf.ptr.pointer`) so that
        // inlined bodies like `Box::into_non_null_with_allocator` — which reads
        // `(_1.0).0` and transmutes it to `NonNull<T>` — inherit the heap
        // pointer's non-null/aligned/allocated facts.
        let owner_path = self
            .container_ptr_field(ty)
            .expect("container parameter has no owning pointer field");
        self.set_field_value(
            local,
            owner_path,
            VmValue {
                z3_term: heap_base.clone(),
                ty,
                provenance: Some(Provenance {
                    alloc_id: heap_alloc_id,
                    offset: Int::from_u64(self.z3_ctx, 0),
                    offset_kind: None,
                }),
                facts: ValueFacts {
                    non_null: true,
                    init: true,
                    ..Default::default()
                },
                source: ValueSource::None,
            },
        );
        self.set_local(
            local,
            VmValue {
                z3_term: heap_base,
                ty,
                provenance: Some(Provenance {
                    alloc_id: heap_alloc_id,
                    offset: Int::from_u64(self.z3_ctx, 0),
                    offset_kind: None,
                }),
                facts,
                source: ValueSource::None,
            },
        );
        if let Some(len) = modeled_len {
            self.materialize_scalar_field_by_name(local, "len", VmValue::new(len, self.tcx.types.usize));
        }
        true
    }

    /// Give a symbolic enum pointer field a discriminant independent of its payload.
    fn symbolic_enum_pointer_field_source(&mut self, ty: Ty<'tcx>) -> ValueSource<'z3> {
        if self.transparent_enum_ptr_pointee(ty).is_none() {
            return ValueSource::None;
        }
        let TyKind::Adt(adt, _) = ty.kind() else {
            return ValueSource::None;
        };
        let discr = Int::fresh_const(self.z3_ctx, "enum_field_discriminant");
        let alternatives: Option<Vec<Bool<'z3>>> = adt
            .variants()
            .iter_enumerated()
            .map(|(index, _)| {
                self.enum_discriminant_term(ty, index)
                    .map(|term| discr._eq(&term))
            })
            .collect();
        let Some(alternatives) = alternatives else {
            return ValueSource::None;
        };
        let alternatives: Vec<_> = alternatives.iter().collect();
        self.path_state.constraints.assertions
            .push(Bool::or(self.z3_ctx, &alternatives));
        ValueSource::KnownDiscriminant(discr)
    }

    /// Pre-warm a shared symbolic `sizeof_T` / `align_T` for every generic type
    /// parameter of the caller, so the read-only `*_sym_read` fallback is dead.
    /// Materialize a struct field holding a reference (`&T` / `&[T]`), a DST
    /// slice (`[T]`), or a heap-backed smart pointer (`Box`/`Vec`) as an external
    /// allocation, so field access (e.g. `self.buckets.iter()`, `as_ptr()`)
    /// resolves to the *data* rather than the whole struct. The caller
    /// pre-computes `elem_ty` (the pointee / slice element). `alive_region`
    /// carries the lifetime of a reference field (`&'a T`), marking its
    /// referent alive for `'a` (a reference guarantees its referent is alive);
    /// a raw slice / `Box` / `Vec` field carries no such guarantee and passes
    /// `None`.
    pub(crate) fn materialize_external_field(
        &mut self,
        local: Local,
        idx: usize,
        field_ty: Ty<'tcx>,
        elem_ty: Ty<'tcx>,
        alive_region: Option<Region<'tcx>>,
    ) {
        let align = self.align_sym(elem_ty);
        let (alloc_id, base) = if matches!(field_ty.kind(), TyKind::Slice(_)) {
            // A DST slice field has real length metadata. Give it a stable
            // symbolic length instead of deriving one from the size placeholder.
            let len = Int::fresh_const(self.z3_ctx, "field_slice_len");
            let elem_size = self.size_sym(elem_ty);
            let bytes = Int::mul(self.z3_ctx, &[&len, &elem_size]);
            self.path_state.constraints
                .assertions
                .push(len.ge(&Int::from_u64(self.z3_ctx, 0)));
            if let Some((_, max_len, _, _)) = self.integer_limits(self.tcx.types.usize) {
                self.path_state.constraints.assertions.push(len.le(&max_len));
            }
            if let Some((_, max_bytes, _, _)) = self.integer_limits(self.tcx.types.isize) {
                self.path_state.constraints.assertions.push(bytes.le(&max_bytes));
            }
            let result = self.allocate_with_kind(bytes, align, Some(elem_ty), AllocKind::External);
            self.alloc_mut(result.0).set_slice_len(len);
            result
        } else {
            let max_size = Int::from_u64(self.z3_ctx, i64::MAX as u64);
            self.allocate_with_kind(max_size, align, Some(elem_ty), AllocKind::External)
        };
        self.content_mut(alloc_id).facts.init = true;
        if let Some(region) = alive_region {
            self.alloc_mut(alloc_id).liveness = Some(region);
        }
        self.set_field_value(
            local,
            vec![idx],
            VmValue {
                z3_term: base,
                ty: field_ty,
                provenance: Some(Provenance {
                    alloc_id,
                    offset: Int::from_u64(self.z3_ctx, 0),
                    offset_kind: None,
                }),
                facts: ValueFacts {
                    non_null: true,
                    init: true,
                    ..Default::default()
                },
                source: ValueSource::None,
            },
        );
    }

    /// The length metadata of a raw slice pointer input. A raw pointer may
    /// carry any `usize` length, so it gets a fresh `usize` term.
    pub(crate) fn raw_slice_len_source(&mut self, pointee: Ty<'tcx>, prefix: &str) -> ValueSource<'z3> {
        match pointee.kind() {
            TyKind::Slice(_) => ValueSource::SliceLen(self.fresh_integer_input(prefix, self.tcx.types.usize)),
            _ => ValueSource::None,
        }
    }

    /// Initialize a raw or transparent pointer field; return false for other fields.
    /// Raw fields can reuse a prior allocation with the same pointee type,
    /// preserving relationships such as `start` and `end_or_len`.
    pub(crate) fn init_ptr_field(
        &mut self,
        local: Local,
        field_path: Vec<usize>,
        field_ty: Ty<'tcx>,
        elem_alloc: &mut FxHashMap<Ty<'tcx>, (AllocId, Int<'z3>)>,
    ) -> bool {
        let (pointee, is_raw_ptr) = match field_ty.kind() {
            TyKind::RawPtr(inner, _) => (*inner, true),
            _ => match self.transparent_wrapped_ptr_pointee(field_ty) {
                Some(pointee) => (pointee, false),
                None => return false,
            },
        };
        let source = if is_raw_ptr {
            self.raw_slice_len_source(pointee, "slice_len")
        } else {
            self.symbolic_enum_pointer_field_source(field_ty)
        };
        let mut invariants = ValueFacts { init: !is_raw_ptr, ..Default::default() };
        // Wrapped pointers get a new allocation; raw pointers may reuse one.
        let (field_term, provenance) = if is_raw_ptr && let Some(&(existing_alloc, ref base)) = elem_alloc.get(&pointee) {
            // An element-sized offset preserves the base pointer's alignment.
            let elem_align = self.align_sym(pointee);
            let elem_size = self.size_sym(pointee);
            let len_term = Int::fresh_const(self.z3_ctx, "field_len");
            self.path_state.constraints.assertions
                .push(len_term.ge(&Int::from_u64(self.z3_ctx, 0)));
            let prost_offset = Int::mul(self.z3_ctx, &[&len_term, &elem_size]);
            let field_term = Int::add(self.z3_ctx, &[base, &prost_offset]);
            invariants.align_n = Some(elem_align);
            let provenance = Provenance {
                alloc_id: existing_alloc,
                offset: prost_offset,
                offset_kind: Some(OffsetKind::Element { index: len_term, stride: elem_size }),
            };
            (field_term, provenance)
        } else {
            let tail = if is_raw_ptr { None } else { self.unsized_tail_layout(pointee) };
            let tail_len = tail.map(|_| Int::fresh_const(self.z3_ctx, "field_len"));
            let max_size = if is_raw_ptr {
                let s = Int::fresh_const(self.z3_ctx, "raw_target_size");
                self.path_state.constraints.assertions.push(s.ge(&Int::from_u64(self.z3_ctx, 0)));
                s
            } else if let (Some((elem, offset)), Some(len)) = (tail, tail_len.as_ref()) {
                self.path_state.constraints.assertions.push(len.ge(&Int::from_u64(self.z3_ctx, 0)));
                let data_size = Int::mul(self.z3_ctx, &[len, &self.size_sym(elem)]);
                Int::add(self.z3_ctx, &[&Int::from_u64(self.z3_ctx, offset), &data_size])
            } else {
                Int::from_u64(self.z3_ctx, i64::MAX as u64)
            };
            let (field_alloc_id, field_base) = self.allocate_with_kind(max_size, Int::from_u64(self.z3_ctx, 1), Some(pointee), AllocKind::External);
            if let Some(len) = tail_len {
                self.alloc_mut(field_alloc_id).set_slice_len(len);
            }
            elem_alloc.insert(pointee, (field_alloc_id, field_base.clone()));
            self.decompose_pointee_fields(
                field_alloc_id,
                Vec::new(),
                pointee,
                pointee,
                0,
                0,
            );
            // This model assumes wrapped pointers target a materialized value.
            if !is_raw_ptr {
                self.assert_alloc_pointee_invariants(field_alloc_id, pointee);
            }
            let field_term = if is_raw_ptr {
                field_base
            } else {
                Int::fresh_const(self.z3_ctx, "pointer_field")
            };
            let provenance = Provenance {
                alloc_id: field_alloc_id,
                offset: Int::from_u64(self.z3_ctx, 0),
                offset_kind: None,
            };
            (field_term, provenance)
        };
        self.set_field_value(local, field_path, VmValue { z3_term: field_term, ty: field_ty, provenance: Some(provenance), facts: invariants, source });
        true
    }

    fn unsized_tail_layout(&self, ty: Ty<'tcx>) -> Option<(Ty<'tcx>, u64)> {
        let TyKind::Adt(adt, substs) = ty.kind() else {
            return None;
        };
        if !adt.is_struct() {
            return None;
        }
        let fields = &adt.non_enum_variant().fields;
        let index = fields.len().checked_sub(1)?;
        let tail_ty = mir_utils::field_ty(self.tcx, fields.iter().last()?, substs);
        let elem = match tail_ty.kind() {
            TyKind::Slice(elem) => *elem,
            TyKind::Str => self.tcx.types.u8,
            _ => return None,
        };
        let offset = mir_utils::field_offset_in_bytes(
            self.tcx,
            self.path_state.current_frame.current_def_id,
            ty,
            index,
        );
        (offset > 0 || index == 0).then_some((elem, offset))
    }

    /// Materialize fields using one allocation map across the nested ADT.
    fn materialize_fields(&mut self, local: Local, ty: Ty<'tcx>) {
        let mut elem_alloc = FxHashMap::default();
        self.materialize_fields_inner(local, Vec::new(), ty, &mut elem_alloc);
    }

    /// `prefix` locates the current ADT within the local.
    fn materialize_fields_inner(
        &mut self,
        local: Local,
        prefix: Vec<usize>,
        ty: Ty<'tcx>,
        elem_alloc: &mut FxHashMap<Ty<'tcx>, (AllocId, Int<'z3>)>,
    ) {
        if prefix.len() >= MAX_FIELD_DEPTH {
            return;
        }
        let TyKind::Adt(adt_def, substs) = ty.kind() else {
            return;
        };
        if adt_def.is_enum() {
            return;
        }
        let variant = adt_def.non_enum_variant();
        for (idx, field_def) in variant.fields.iter().enumerate() {
            let field_ty: Ty<'tcx> = mir_utils::field_ty(self.tcx, field_def, substs);
            let mut path = prefix.clone();
            path.push(idx);
            if self.init_ptr_field(local, path.clone(), field_ty, elem_alloc) {
                continue;
            }
            if let TyKind::Adt(inner_adt, _) = field_ty.kind()
                && !inner_adt.is_enum() {
                    self.materialize_fields_inner(local, path, field_ty, elem_alloc);
                    continue;
            }
            self.materialize_symbolic_field(local, path, field_ty, "field");
        }
    }

    /// Materialize the direct fields of a struct read through a reference.
    pub(super) fn materialize_referent_fields(&mut self, local: Local, pointee_ty: Ty<'tcx>) {
        let TyKind::Adt(adt, args) = pointee_ty.kind() else { return };
        if adt.is_enum() { return; }
        let mut elem_alloc = FxHashMap::default();
        for (index, field) in adt.non_enum_variant().fields.iter().enumerate() {
            let field_ty = mir_utils::field_ty(self.tcx, field, args);
            if self.init_ptr_field(local, vec![index], field_ty, &mut elem_alloc) {
                continue;
            }
            match field_ty.kind() {
                TyKind::Ref(region, pointee, _) => {
                    let elem_ty = match pointee.kind() {
                        TyKind::Slice(elem) => *elem,
                        _ => *pointee,
                    };
                    self.materialize_external_field(local, index, field_ty, elem_ty, Some(*region));
                }
                TyKind::Slice(elem_ty) => {
                    // A DST field needs a symbolic length, not one default element.
                    self.materialize_external_field(local, index, field_ty, *elem_ty, None);
                }
                TyKind::Adt(field_adt, field_args)
                    if type_ids::is_std_box(field_adt.did()) || type_ids::is_std_vec(field_adt.did()) =>
                {
                    if let Some(pointee) = field_args.first().and_then(|arg| arg.as_type()) {
                        let elem_ty = match pointee.kind() {
                            TyKind::Slice(elem) => *elem,
                            _ => pointee,
                        };
                        self.materialize_external_field(local, index, field_ty, elem_ty, None);
                    }
                }
                _ if field_ty.is_primitive() => {
                    let name = format!("ref_field_{}_{}", local.as_usize(), index);
                    self.materialize_symbolic_field(local, vec![index], field_ty, &name);
                }
                _ => {}
            }
        }
    }

    fn materialize_symbolic_field(&mut self, local: Local, path: Vec<usize>, ty: Ty<'tcx>, name: &str) {
        self.set_field_value(local, path, VmValue {
            z3_term: Int::fresh_const(self.z3_ctx, name),
            ty,
            provenance: None,
            facts: ValueFacts { init: true, ..Default::default() },
            source: ValueSource::None,
        });
    }

    /// Rebuild a little-endian scalar from initialized bytes, or return `None` for gaps.
    fn field_term_from_bytes(
        &self,
        alloc_id: AllocId,
        offset: usize,
        size: usize,
    ) -> Option<Int<'z3>> {
        let mut term = Int::from_u64(self.z3_ctx, 0);
        let radix = Int::from_u64(self.z3_ctx, 256);
        for j in (0..size).rev() {
            let off = offset + j;
            if !self.is_byte_init(alloc_id, off) {
                return None;
            }
            let b = self.byte_read(alloc_id, &Int::from_u64(self.z3_ctx, off as u64));
            term = Int::add(self.z3_ctx, &[&Int::mul(self.z3_ctx, &[&term, &radix]), &b]);
        }
        Some(term)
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
        byte_offset: usize,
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
            let field_off = byte_offset + self.field_offset_in_bytes(ty, idx) as usize;
            let mut field_path = field_prefix.clone();
            field_path.push(idx);
            if self.load_value(alloc_id, root_ty, &field_path).is_some() {
                continue;
            }
            if let Some(pointee) = self.transparent_wrapped_ptr_pointee(field_ty) {
                let source = self.symbolic_enum_pointer_field_source(field_ty);
                let field_align = Int::from_u64(self.z3_ctx, 1);
                let max_size = Int::from_u64(self.z3_ctx, i64::MAX as u64);
                let (field_alloc, _) = self.allocate_with_kind(max_size, field_align, Some(pointee), AllocKind::External);
                self.content_mut(field_alloc).facts.init = true;
                let term = Int::fresh_const(self.z3_ctx, &format!("pointee_nn_{idx}"));
                self.path_state.mem_units[alloc_id.0].content.values.insert(
                    (root_ty, field_path),
                    VmValue {
                        z3_term: term,
                        ty: field_ty,
                        provenance: Some(Provenance {
                            alloc_id: field_alloc,
                            offset: Int::from_u64(self.z3_ctx, 0),
                            offset_kind: None,
                        }),
                        facts: ValueFacts { init: true, ..Default::default() },
                        source,
                    },
                );
                self.decompose_pointee_fields(
                    field_alloc,
                    Vec::new(),
                    pointee,
                    pointee,
                    depth + 1,
                    0,
                );
            } else if matches!(field_ty.kind(), TyKind::Adt(_, _) | TyKind::Tuple(_)) {
                self.decompose_pointee_fields(
                    alloc_id,
                    field_path,
                    field_ty,
                    root_ty,
                    depth + 1,
                    field_off,
                );
            } else if matches!(
                field_ty.kind(),
                TyKind::Uint(_) | TyKind::Int(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Char
            ) {
                // Reuse bytes written through another view when available.
                let field_size = self.size_of_ty(field_ty) as usize;
                let field_term = self
                    .field_term_from_bytes(alloc_id, field_off, field_size)
                    .unwrap_or_else(|| Int::fresh_const(self.z3_ctx, &format!("pointee_field_{idx}")));
                self.path_state.mem_units[alloc_id.0].content.values.insert(
                    (root_ty, field_path),
                    VmValue {
                        z3_term: field_term,
                        ty: field_ty,
                        provenance: None,
                        facts: ValueFacts { init: true, ..Default::default() },
                        source: ValueSource::None,
                    },
                );
            } else if let TyKind::Array(elem_ty, const_len) = field_ty.kind() {
                let arr_align = self.align_sym(*elem_ty);
                let arr_elem_size = self.size_sym(*elem_ty);
                // Retain the array length even when the element size is zero.
                let (field_alloc, field_base) = self.allocate_slice(
                    self.const_len_term(const_len),
                    arr_elem_size,
                    arr_align,
                    Some(*elem_ty),
                );
                self.content_mut(field_alloc).facts.init = true;
                self.path_state.mem_units[alloc_id.0].content.values.insert(
                    (root_ty, field_path),
                    VmValue {
                        z3_term: field_base,
                        ty: field_ty,
                        provenance: Some(Provenance {
                            alloc_id: field_alloc,
                            offset: Int::from_u64(self.z3_ctx, 0),
                            offset_kind: None,
                        }),
                        facts: ValueFacts { init: true, ..Default::default() },
                        source: ValueSource::None,
                    },
                );
            }
        }
    }

    /// If `operand` is a constant reference to a byte array (e.g. `b"hello\0"`),
    /// extract the raw bytes and create a tracked allocation. Updates `val`
    /// in-place with the proper provenance and invariants.
    pub(crate) fn try_materialize_const_bytes(
        &mut self,
        val: &mut VmValue<'z3, 'tcx>,
        operand: &Operand<'tcx>,
    ) {
        let operand_val = self.value_of_operand(operand);
        let op_ty = operand_val.ty;
        let (pointee_ty, _is_ref) = match op_ty.kind() {
            TyKind::Ref(_, inner_ty, _) => (*inner_ty, true),
            TyKind::RawPtr(inner_ty, _) => (*inner_ty, false),
            _ => {
                let val_ty = val.ty;
                match val_ty.kind() {
                    TyKind::Ref(_, inner_ty, _) => (*inner_ty, true),
                    TyKind::RawPtr(inner_ty, _) => (*inner_ty, false),
                    _ => return,
                }
            }
        };
        match pointee_ty.kind() {
            TyKind::Array(elem_ty, _)
            | TyKind::Slice(elem_ty) => {
                let is_byte = matches!(
                    elem_ty.kind(),
                    TyKind::Uint(UintTy::U8)
                        | TyKind::Int(IntTy::I8)
                );
                if is_byte {
                    let bytes_opt =
                        mir_utils::const_operand_bytes(self.tcx, operand)
                            .or_else(|| self.trace_to_const_bytes(operand));
                    if let Some(bytes) = bytes_opt {
                        let size = z3::ast::Int::from_u64(self.z3_ctx, bytes.len() as u64);
                        let align = self.align_sym(pointee_ty);
                        let (alloc_id, base) = self.allocate_with_kind(size, align, Some(pointee_ty), AllocKind::Object);
                        self.content_mut(alloc_id).facts.init = true;
                        self.alloc_mut(alloc_id).liveness =
                            Some(self.tcx.lifetimes.re_static);
                        for (i, &b) in bytes.iter().enumerate() {
                            self.record_byte_value(
                                alloc_id,
                                i,
                                z3::ast::Int::from_u64(self.z3_ctx, b as u64),
                            );
                        }
                        val.z3_term = base;
                        val.provenance = Some(Provenance {
                            alloc_id,
                            offset: z3::ast::Int::from_u64(self.z3_ctx, 0),
                            offset_kind: None,
                        });
                        val.facts = ValueFacts {
                            non_null: true,
                            read_only: false,
                            init: true,
                            in_bounds: false,
                            index_bounds: None,
                            align_n: None,
                            dangling: false,
                            into_raw_id: None,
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
                ))
        {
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
    pub(crate) fn propagate_field_values_to_ref(&mut self, source_place: &Place<'tcx>, dest: Local) {
        // Support both `&(local.field...)` (Field projection prefix) and
        // `&(*local)` (reborrow of a reference, pure Deref).  In the latter
        // case the reference's own per-field values already describe the
        // pointee, so they are copied unchanged.
        let only_field_deref = source_place.projection.iter().all(|p| {
            matches!(
                p.kind(),
                ProjectionElem::Field(..) | ProjectionElem::Deref
            )
        });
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
        let (mutable_adt, shared_adt) = match self.frame_body().local_decls[dest].ty.kind() {
            TyKind::Ref(_, inner, mutability) if matches!(inner.kind(), TyKind::Adt(..)) =>
                (*mutability == Mutability::Mut, *mutability == Mutability::Not),
            _ => (false, false),
        };
        let keys: Vec<Vec<usize>> = self.field_paths(source_place.local);
        for path in keys {
            let matches_prefix = field_prefix.is_empty()
                || (path.len() >= field_prefix.len()
                    && path[..field_prefix.len()] == field_prefix[..]);
            if matches_prefix {
                let rest = if field_prefix.is_empty() {
                    path.clone()
                } else {
                    path[field_prefix.len()..].to_vec()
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
                    self.set_field_value(dest, rest, v);
                }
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
        ref_val: &VmValue<'z3, 'tcx>,
    ) {
        let Some(src_alloc_id) = self.path_state.current_frame.local_alloc.get(&source_place.local).copied() else {
            return;
        };
        let Some(ref_alloc_id) = ref_val.provenance_alloc_id() else {
            return;
        };
        if src_alloc_id == ref_alloc_id {
            return; // same allocation, bytes already there
        }
        self.copy_byte_tracking(src_alloc_id, 0, ref_alloc_id);
    }

    /// Return the per-field types for an aggregate's operands.
    pub(crate) fn aggregate_field_tys(&self, ty: Ty<'tcx>) -> Vec<Ty<'tcx>> {
        match ty.kind() {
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

    /// Materialize the `{ptr, cap, len}` field values of a `Vec<T>` aggregate
    /// at `local`. The backing-buffer pointer is written to the owning raw
    /// pointer field (located generically via [`Self::container_ptr_field`]);
    /// the `len` is stored in its struct field and the backing allocation;
    /// capacity is constrained by the backing allocation's size.
    ///
    /// The symbolic invariant `0 <= len <= cap` and `cap * elem_size <=
    /// isize::MAX` is asserted as a path condition so downstream `len()` /
    /// `capacity()` / `InBound` / `ValidNum` queries agree.
    pub(crate) fn materialize_vec_fields(
        &mut self,
        local: Local,
        ptr: VmValue<'z3, 'tcx>,
        cap: Int<'z3>,
        len: Int<'z3>,
    ) {
        let elem_size = self.size_of_ty(ptr.ty).max(1);
        let ty = self.frame_body().local_decls[local].ty;
        let ptr_path = self
            .container_ptr_field(ty)
            .expect("materialize_vec_fields: container has no owning pointer field");
        self.set_field_value(local, ptr_path, ptr);
        self.materialize_scalar_field_by_name(local, "len", VmValue::new(len.clone(), self.tcx.types.usize));
        self.materialize_vec_len_cap(cap, len, elem_size);
    }

    /// Store a modeled scalar in its actual ADT field, descending through single-field wrappers.
    pub(crate) fn materialize_scalar_field_by_name(&mut self, local: Local, name: &str, value: VmValue<'z3, 'tcx>) {
        let mut ty = self.frame_body().local_decls[local].ty;
        let mut path = Vec::new();
        for _ in 0..8 {
            let TyKind::Adt(adt, args) = ty.kind() else { return };
            if !adt.is_struct() { return; }
            let fields = &adt.non_enum_variant().fields;
            if let Some((index, field)) = fields.iter().enumerate().find(|(_, field)| field.name.as_str() == name) {
                if mir_utils::field_ty(self.tcx, field, args) == value.ty {
                    path.push(index);
                    self.set_field_value(local, path, value);
                }
                return;
            }
            if fields.len() != 1 { return; }
            let field = fields.iter().next().unwrap();
            ty = mir_utils::field_ty(self.tcx, field, args);
            path.push(0);
        }
    }

    /// Assert the Vec length/capacity invariants `0 <= len <= cap` and
    /// `cap * elem_size <= isize::MAX` as path conditions.
    pub(crate) fn materialize_vec_len_cap(
        &mut self,
        cap: Int<'z3>,
        len: Int<'z3>,
        elem_size: u64,
    ) {
        let zero = Int::from_u64(self.z3_ctx, 0);
        self.path_state.constraints.assertions.push(len.ge(&zero));
        self.path_state.constraints.assertions.push(len.le(&cap));
        self.path_state.constraints.assertions.push(cap.ge(&zero));
        // Language invariant: a Vec's byte length fits in `isize::MAX`, so the
        // `from_raw_parts`/`from_raw_parts_mut` precondition
        // `size_of(T) * len <= isize::MAX` is provable from the materialized
        // fields (`len <= cap` and `cap * elem_size <= isize::MAX`).
        let isize_max = Int::from_u64(self.z3_ctx, isize::MAX as u64);
        let elem_term = Int::from_u64(self.z3_ctx, elem_size.max(1));
        self.path_state.constraints.assertions
            .push(Int::mul(self.z3_ctx, &[&cap, &elem_term]).le(&isize_max));
    }

    /// Return the symbolic term and Rust type of a const generic parameter.
    pub(crate) fn symbolic_const_generic(&self, index: u32) -> Option<(Int<'z3>, Ty<'tcx>)> {
        let generics = self.tcx.generics_of(self.path_state.current_frame.current_def_id);
        if index as usize >= generics.count() {
            return None;
        }
        let param = generics.param_at(index as usize, self.tcx);
        if !matches!(param.kind, GenericParamDefKind::Const { .. }) {
            return None;
        }
        let ty = self.tcx.type_of(param.def_id).instantiate_identity().skip_norm_wip();
        let value = TyConst::new_param(self.tcx, ParamConst::new(index, param.name));
        let term = Int::new_const(self.z3_ctx, format!("const_{:?}", MirConst::Ty(ty, value)));
        Some((term, ty))
    }

    pub(crate) fn materialize_const_adt(&mut self, local: Local, constant: &MirConst<'tcx>) {
        if let MirConst::Unevaluated(uneval, _) = constant
            && mir_utils::is_sized_type_property(self.tcx, uneval.def, "LAYOUT")
            && !uneval.args.is_empty()
            && let TyKind::Adt(layout_def, layout_args) = constant.ty().kind()
        {
            let ty = uneval.args.type_at(0);
            for (index, field) in layout_def.non_enum_variant().fields.iter().enumerate() {
                let term = match field.name.as_str() {
                    "size" => self.size_sym(ty),
                    "align" => self.align_sym(ty),
                    _ => continue,
                };
                let field_ty = mir_utils::field_ty(self.tcx, field, layout_args);
                self.set_field_value(local, vec![index], VmValue::new(term, field_ty));
            }
            return;
        }
        self.materialize_const_fields(local, Vec::new(), constant, 0);
    }

    /// Materialize scalar fields nested inside a constant aggregate.
    pub(crate) fn materialize_const_fields(
        &mut self,
        local: Local,
        prefix: Vec<usize>,
        constant: &MirConst<'tcx>,
        depth: usize,
    ) {
        if depth >= 8 {
            return;
        }
        let Some((_variant, fields)) = mir_utils::const_destructure(self.tcx, constant) else {
            return;
        };
        for (idx, (field_val, field_ty)) in fields.iter().enumerate() {
            let term = self.const_field_term(field_val, *field_ty);
            let mut path = prefix.clone();
            path.push(idx);
            self.set_field_value(local, path.clone(), VmValue::new(term, *field_ty));
            let nested_aggregate = match field_ty.kind() {
                TyKind::Tuple(..) => true,
                TyKind::Adt(adt, _) => !adt.is_enum() && !adt.is_union(),
                _ => false,
            };
            if nested_aggregate {
                self.materialize_const_fields(local, path, &MirConst::Val(*field_val, *field_ty), depth + 1);
            }
        }
    }

    fn const_field_term(&self, val: &ConstValue, ty: Ty<'tcx>) -> Int<'z3> {
        if let Some(scalar) = (*val).try_to_scalar_int() {
            if let Some(term) = self.scalar_bits_term(ty, scalar.to_bits(scalar.size())) {
                return term;
            }
        }
        let name = format!("const_field_{}", format!("{val:?}").replace([':', '#', ' '], "_"));
        Int::new_const(self.z3_ctx, name.as_str())
    }
}
