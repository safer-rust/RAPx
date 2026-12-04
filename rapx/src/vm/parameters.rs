use crate::vm::state::AllocKind;
use rustc_middle::{
    mir::{Local, Operand, Rvalue, StatementKind},
    ty::{GenericParamDefKind, Mutability, Ty, TyKind},
};
use z3::ast::Int;

use crate::compat::FxHashMap;
use crate::def_ids::{strips_to_maybe_uninit, type_ids};
use crate::util::mir_utils;

use super::liveness::fn_arg_ty;
use super::state::{
    shared_ref_is_read_only, AllocId, Provenance, ValueFacts, ValueSource, VmExecutor, VmValue,
};

impl<'z3, 'tcx> VmExecutor<'z3, 'tcx> {
    /// Initialize MIR locals and their symbolic parameter constraints at function entry.
    pub(crate) fn init_parameters(&mut self) {
        let arg_count = self.body().arg_count;
        let local_count = self.body().local_decls.len();

        let generics = self.tcx.generics_of(self.current_def_id());
        for index in 0..generics.count() {
            let param = generics.param_at(index, self.tcx);
            match param.kind {
                GenericParamDefKind::Const { .. } => {
                    // Const parameters have no MIR local to carry their integer range.
                    if let Some((term, ty)) = self.symbolic_const_generic(index as u32) {
                        self.constrain_integer_input(&term, ty);
                    }
                }
                GenericParamDefKind::Type { .. } => {
                    // Create layout terms before entry facts and checks read them.
                    let ty = Ty::new_param(self.tcx, param.index, param.name);
                    self.size_sym(ty);
                    self.align_sym(ty);
                }
                _ => {}
            }
        }

        for local_idx in 1..local_count {
            let local = Local::from_usize(local_idx);
            if self.path_state.current_frame.local_alloc.contains_key(&local) {
                continue;
            }
            let decl = &self.body().local_decls[local];
            let ty = decl.ty;

            self.ensure_local_allocation(local);

            let invariants = ValueFacts::default();
            if local_idx <= arg_count {
                if let TyKind::Adt(adt_def, _) = ty.kind() {
                    if adt_def.is_struct() {
                        self.materialize_struct(local);
                        continue;
                    }
                    if adt_def.is_enum() {
                        self.materialize_enum(local);
                        continue;
                    }
                }
                if self.init_reference_param(local) {
                    continue;
                }
                let is_scalar = matches!(
                    ty.kind(),
                    TyKind::Uint(_)
                        | TyKind::Int(_)
                        | TyKind::Float(_)
                        | TyKind::Bool
                        | TyKind::Char
                );
                if is_scalar {
                    let val = Int::fresh_const(self.z3_ctx, &format!("arg_{}", local_idx));
                    self.set_local(
                        local,
                        VmValue {
                            z3_term: val,
                            ty,
                            provenance: None,
                            facts: invariants,
                            source: ValueSource::None,
                        },
                    );
                    continue;
                }
                if let TyKind::RawPtr(pointee, _mutbl) = ty.kind() {
                    let max_size = Int::from_u64(self.z3_ctx, i64::MAX as u64);
                    let pointee_align = self.align_sym(*pointee);
                    let (alloc_id, base) =
                        self.allocate_with_kind(max_size, pointee_align, Some(*pointee), AllocKind::External);
                    let source = self.raw_slice_len_source(*pointee, &format!("slice_len_{}", local_idx));
                    self.set_local(
                        local,
                        VmValue {
                            z3_term: base,
                            ty,
                            provenance: Some(Provenance {
                                alloc_id,
                                offset: Int::from_u64(self.z3_ctx, 0),
                                offset_kind: None,
                            }),
                            facts: invariants,
                            source,
                        },
                    );
                    continue;
                }
                if self.init_array_param(local) {
                    continue;
                }
                let term = Int::fresh_const(self.z3_ctx, &format!("param_{}", local_idx));
                self.set_local(
                    local,
                    VmValue {
                        z3_term: term,
                        ty,
                        provenance: None,
                        facts: invariants,
                        source: ValueSource::None,
                    },
                );
                continue;
            }
            let term = match ty.kind() {
                TyKind::Ref(..) | TyKind::RawPtr(..) => {
                    self.local_address(local)
                }
                _ => Int::fresh_const(self.z3_ctx, &format!("local_{}", local_idx)),
            };
            self.set_local(
                local,
                VmValue {
                    z3_term: term,
                    ty,
                    provenance: None,
                    facts: invariants,
                    source: ValueSource::None,
                },
            );
        }

        // Parameter values are valid inhabitants of their Rust types. Store
        // these constraints once at entry, rather than reconstructing them only
        // from whichever local happens to still contain the input at a query.
        // Include decomposed scalar fields of by-value and referenced structs.
        for local_idx in 1..=arg_count {
            let local = Local::from_usize(local_idx);
            let mut values = Vec::new();
            if let Some(value) = self.local_value(local) {
                values.push((value.z3_term.clone(), value.ty));
            }
            for path in self.field_paths(local) {
                if let Some(value) = self.field_value(local, &path) {
                    values.push((value.z3_term.clone(), value.ty));
                }
            }
            for (term, ty) in values {
                self.constrain_integer_input(&term, ty);
            }
        }

        self.propagate_entry_block_provenance();
        self.prewarm_generic_size_align();
    }

    /// Initialize an array parameter (`[T; N]`): give it a real allocation with
    /// provenance so downstream call effects can record the alloc_id.
    pub(super) fn init_array_param(&mut self, local: Local) -> bool {
        let ty = self.body().local_decls[local].ty;
        let TyKind::Array(elem_ty, const_len) = ty.kind() else {
            return false;
        };
        let local_idx = local.as_usize();
        let n: Option<usize> = mir_utils::eval_array_len(self.tcx, const_len).map(|v| v as usize);
        let elem_size = self.size_of_ty(*elem_ty);
        let step = (elem_size.max(1)) as usize;
        let align = self.align_sym(*elem_ty);
        let elem_sym = self.size_sym(*elem_ty);
        let n_term = self.const_len_term(const_len);
        let (alloc_id, base) = self.allocate_slice(n_term, elem_sym, align, Some(*elem_ty));
        self.content_mut(alloc_id).facts.initialized = true;
        self.path_state.current_frame.local_alloc.insert(local, alloc_id);
        for i in 0..n.unwrap_or(16) {
            let off = i * step;
            let elem_term = Int::fresh_const(self.z3_ctx, &format!("array_{}_idx_{}", local_idx, i));
            self.record_byte_value(alloc_id, off, elem_term);
        }
        self.set_local(
            local,
            VmValue {
                z3_term: base,
                ty,
                provenance: Some(Provenance {
                    alloc_id,
                    offset: Int::from_u64(self.z3_ctx, 0),
                    offset_kind: None,
                }),
                facts: ValueFacts { init: true, ..Default::default() },
                source: ValueSource::None,
            },
        );
        true
    }

    /// Initialize a reference parameter (`&T`, `&mut T`): create a symbolic
    /// allocation for the pointee, attach provenance, and (for a struct pointee)
    /// materialize its pointer/scalar fields.
    pub(super) fn init_reference_param(&mut self, local: Local) -> bool {
        let ty = self.body().local_decls[local].ty;
        let TyKind::Ref(_, fallback_pointee, _) = ty.kind() else {
            return false;
        };
        let local_idx = local.as_usize();
        let precise_pointee = fn_arg_ty(
            self.tcx,
            self.path_state.current_frame.current_def_id,
            local_idx - 1,
        )
        .and_then(|precise_ty| match precise_ty.kind() {
            TyKind::Ref(_, inner, _) => Some(*inner),
            _ => None,
        });
        let pointee_ty = precise_pointee.unwrap_or(*fallback_pointee);
        // `&MaybeUninit<T>` / `&[MaybeUninit<T>]` carry no validity invariant —
        // the content need not be initialized — so do not claim `Init` for them
        // (the content property reduces to `Typed`).
        let pointee_is_maybe_uninit = strips_to_maybe_uninit(pointee_ty);

        // A reference always points within a live allocation, so it carries the
        // pointer-validity facts (`NonNull`, `Allocated`, `InBound`) explicitly —
        // the content property `Init` must not be the only source of pointer
        // validity (see std-subsumption.rs).
        let facts = ValueFacts {
            read_only: shared_ref_is_read_only(ty),
            non_null: true,
            init: !pointee_is_maybe_uninit,
            in_bounds: true,
            ..Default::default()
        };

        if let TyKind::Slice(elem_ty) = pointee_ty.kind() {
            let elem_size = self.size_of_ty(*elem_ty);
            let len = self.fresh_integer_input(
                &format!("slice_len_{}", local_idx),
                self.tcx.types.usize,
            );
            let zero = Int::from_u64(self.z3_ctx, 0);
            self.path_state.constraints.assertions.push(len.ge(&zero));
            let isize_max = Int::from_i64(self.z3_ctx, i64::MAX);
            // Rust bounds the total size, not the length: a ZST slice can have
            // `usize::MAX` elements.
            let elem_size_sym = self.size_sym(*elem_ty);
            self.path_state.constraints
                .assertions
                .push(Int::mul(self.z3_ctx, &[&len, &elem_size_sym]).le(&isize_max));
            if let TyKind::Array(inner_ty, count) = elem_ty.kind() {
                let inner_size = self.size_sym(*inner_ty);
                let count = self.const_len_term(count);
                self.path_state.constraints.assertions.push(count.ge(&zero));
                let flat_len = Int::mul(self.z3_ctx, &[&len, &count]);
                self.path_state.constraints
                    .assertions
                    .push(inner_size.gt(&zero).implies(&flat_len.le(&isize_max)));
            }
            // The data allocation's byte size uses the shared symbolic `sizeof_T`
            // so `InBound` can cancel the factor (`len·S / S == len`);
            // `allocate_slice` computes `size = len * sizeof_T` and materializes
            // `len` together so the two can never diverge. The alignment is the
            // element type's alignment — symbolic (`align_T`) for a generic
            // element type, with the layout constraint `sizeof_T % align_T == 0`
            // established by `align_sym`.
            let elem_align = self.align_sym(*elem_ty);
            let (data_alloc_id, data_base) =
                self.allocate_slice(len, elem_size_sym, elem_align, Some(*elem_ty));
            if !pointee_is_maybe_uninit {
                self.content_mut(data_alloc_id).facts.initialized = true;
            }
            // Record placeholder per-byte symbols for the first few elements so
            // byte-level checkers (`ValidCStr` interior-NUL, `ValidString` UTF-8)
            // can reason over symbolic slice bytes (the length is symbolic, so
            // only a bounded prefix is materialized — mirrors the array parameter
            // handling).
            let step = (elem_size.max(1)) as usize;
            let m = 16usize;
            for i in 0..m {
                let off = i * step;
                let elem_term = Int::fresh_const(self.z3_ctx, &format!("slice_{}_idx_{}", local_idx, i));
                self.record_byte_value(data_alloc_id, off, elem_term);
            }
            self.set_local(
                local,
                VmValue {
                    z3_term: data_base,
                    ty,
                    provenance: Some(Provenance {
                        alloc_id: data_alloc_id,
                        offset: Int::from_u64(self.z3_ctx, 0),
                        offset_kind: None,
                    }),
                    facts,
                    source: ValueSource::None,
                },
            );
            return true;
        }

        let (pointee_alloc_id, pointee_base) = if let TyKind::Array(elem_ty, const_len) = pointee_ty.kind() {
            let n = self.const_len_term(const_len);
            let elem_size = self.size_sym(*elem_ty);
            let elem_align = self.align_sym(*elem_ty);
            self.allocate_slice(n, elem_size, elem_align, Some(*elem_ty))
        } else {
            let pointee_align = self.align_sym(pointee_ty);
            let pointee_size_term = self
                .struct_size_sym(pointee_ty)
                .unwrap_or_else(|| self.size_sym(pointee_ty));
            self.allocate_with_kind(pointee_size_term, pointee_align, Some(pointee_ty), AllocKind::Object)
        };
        if !pointee_is_maybe_uninit {
            self.content_mut(pointee_alloc_id).facts.initialized = true;
        }
        self.set_local(
            local,
            VmValue {
                z3_term: pointee_base,
                ty,
                provenance: Some(Provenance {
                    alloc_id: pointee_alloc_id,
                    offset: Int::from_u64(self.z3_ctx, 0),
                    offset_kind: None,
                }),
                facts,
                source: ValueSource::None,
            },
        );

        // Keep a shared symbolic value for an immutable scalar referent. A
        // dereference and a later comparison trait call must observe the same
        // value; the pointer address itself is not the scalar value.
        if matches!(ty.kind(), TyKind::Ref(_, _, Mutability::Not))
            && matches!(pointee_ty.kind(), TyKind::Uint(_) | TyKind::Int(_) | TyKind::Bool | TyKind::Char)
        {
            let scalar = self.fresh_integer_input(&format!("ref_arg_{local_idx}_value"), pointee_ty);
            let mut value = VmValue::new(scalar, pointee_ty);
            value.source = ValueSource::SharedScalarReferent;
            self.store_value(
                pointee_alloc_id,
                pointee_ty,
                Vec::new(),
                value,
            );
        }

        if let TyKind::Adt(adt_def, substs) = pointee_ty.kind()
            && !adt_def.is_enum() {
                let variant = adt_def.non_enum_variant();
                let mut elem_alloc: FxHashMap<Ty<'tcx>, (AllocId, Int<'z3>)> =
                    FxHashMap::default();
                for (idx, field_def) in variant.fields.iter().enumerate() {
                    let field_ty: Ty<'tcx> = mir_utils::field_ty(self.tcx, field_def, substs);
                    if self.init_ptr_field(local, vec![idx], field_ty, &mut elem_alloc) {
                        continue;
                    }
                    if let TyKind::Ref(region, pointee, _) = field_ty.kind() {
                        let elem_ty = match pointee.kind() {
                            TyKind::Slice(e) => *e,
                            _ => *pointee,
                        };
                        self.materialize_external_field(local, idx, field_ty, elem_ty, Some(*region));
                    } else if let TyKind::Slice(elem_ty) = field_ty.kind() {
                        // DST slice field (e.g. `CStr { inner: [u8] }`): model it
                        // as an external allocation so its length stays symbolic
                        // instead of defaulting to a single element (which would
                        // make `inner.len()` == 1).
                        self.materialize_external_field(local, idx, field_ty, *elem_ty, None);
                    } else if let TyKind::Adt(adt, substs) = field_ty.kind() {
                        // A heap-backed smart-pointer field (`Box<[T]>`, `Vec<T>`)
                        // inside a referenced struct: materialize the pointee
                        // allocation so field access (e.g. `self.buckets.iter()`)
                        // resolves to the *data* elements, not the whole struct.
                        if (type_ids::is_std_box(adt.did())
                            || type_ids::is_std_vec(adt.did()))
                            && let Some(pointee) = substs.first().and_then(|s| s.as_type())
                            {
                                let elem_ty = match pointee.kind() {
                                    TyKind::Slice(e) => *e,
                                    _ => pointee,
                                };
                                self.materialize_external_field(local, idx, field_ty, elem_ty, None);
                            }
                    } else if matches!(
                        field_ty.kind(),
                        TyKind::Uint(_)
                            | TyKind::Int(_)
                            | TyKind::Float(_)
                            | TyKind::Bool
                            | TyKind::Char
                    ) {
                        // Scalar field (e.g. `size: usize`) inside a referenced
                        // struct. Materialize a fresh symbolic value so that field
                        // reads return the correct term instead of the whole struct
                        // term. Non-scalar, non-pointer ADT fields (Box/Vec/etc.)
                        // are left unset so they keep their pre-existing heap
                        // modeling.
                        let field_term =
                            Int::fresh_const(self.z3_ctx, &format!("ref_field_{}_{}", local_idx, idx));
                        self.set_field_value(
                            local,
                            vec![idx],
                            VmValue {
                                z3_term: field_term,
                                ty: field_ty,
                                provenance: None,
                                facts: ValueFacts {
                                    init: true,
                                    ..Default::default()
                                },
                                source: ValueSource::None,
                            },
                        );
                    }
                }
            }
        true
    }

    /// Propagate parameter provenance through the entry block's simple
    /// assignments (`_tmp = _1`, `_tmp = _1 as *const T`), which the backward
    /// slicer may omit as same-block definitions.
    pub(super) fn propagate_entry_block_provenance(&mut self) {
        let Some(entry_bb) = self.body().basic_blocks.iter().next() else {
            return;
        };
        for stmt in &entry_bb.statements {
            let StatementKind::Assign(assign) = &stmt.kind else {
                continue;
            };
            let (dest, rvalue) = &**assign;
            let dest_local = dest.local;
            let src = match rvalue {
                Rvalue::Use(operand, ..) => Some(operand),
                Rvalue::Cast(_, operand, _) => Some(operand),
                _ => None,
            }
            .and_then(|operand| match operand {
                Operand::Copy(place) | Operand::Move(place) if place.projection.is_empty() => {
                    Some(place.local)
                }
                _ => None,
            });
            if let Some(src_local) = src
                && let Some(src_val) = self.local_value(src_local) {
                    let has_better_prov = src_val.provenance.is_some()
                        && src_val.facts.non_null
                        && self.local_value(dest_local).is_none_or(|d| {
                            d.provenance.is_none() || !d.facts.non_null
                        });
                    if has_better_prov {
                        self.set_local(
                            dest_local,
                            VmValue {
                                z3_term: src_val.z3_term.clone(),
                                ty: dest.ty(self.body(), self.tcx).ty,
                                provenance: src_val.provenance.clone(),
                                facts: src_val.facts.clone(),
                                source: ValueSource::None,
                            },
                        );
                    }
                }
        }
    }
}
