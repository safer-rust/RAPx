use crate::vm::state::AllocKind;
use rustc_middle::{
    mir::{Local, Operand, Rvalue, StatementKind},
    ty::{GenericParamDefKind, Mutability, Ty, TyKind},
};
use z3::ast::Int;

use crate::compat::FxHashMap;
use crate::def_ids::{strips_to_maybe_uninit, type_ids};
use crate::limit::ARRAY_LENGTH_LIMIT;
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
            let decl = &self.body().local_decls[local];
            let ty = decl.ty;

            self.ensure_local_allocation(local);

            let invariants = ValueFacts::default();
            if local_idx <= arg_count {
                match ty.kind() {
                    TyKind::Adt(adt_def, _) if adt_def.is_struct() => self.materialize_struct(local),
                    TyKind::Adt(adt_def, _) if adt_def.is_enum() => self.materialize_enum(local),
                    TyKind::Ref(..) => {
                        self.init_reference_param(local);
                    }
                    TyKind::RawPtr(pointee, _) => {
                        let max_size = Int::from_u64(self.z3_ctx, i64::MAX as u64);
                        let pointee_align = self.align_sym(*pointee);
                        let (alloc_id, base) = self.allocate_with_kind(max_size, pointee_align, Some(*pointee), AllocKind::External);
                        let source = self.raw_slice_len_source(*pointee, &format!("slice_len_{}", local_idx));
                        self.set_local(local, VmValue {
                            z3_term: base,
                            ty,
                            provenance: Some(Provenance {
                                alloc_id,
                                offset: Int::from_u64(self.z3_ctx, 0),
                                offset_kind: None,
                            }),
                            facts: invariants,
                            source,
                        });
                    }
                    TyKind::Array(..) => {
                        self.init_array_param(local);
                    }
                    TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_) => {
                        let val = Int::fresh_const(self.z3_ctx, &format!("arg_{}", local_idx));
                        self.set_local(local, VmValue {
                            z3_term: val,
                            ty,
                            provenance: None,
                            facts: invariants,
                            source: ValueSource::None,
                        });
                    }
                    _ => {
                        let term = Int::fresh_const(self.z3_ctx, &format!("param_{}", local_idx));
                        self.set_local(local, VmValue {
                            z3_term: term,
                            ty,
                            provenance: None,
                            facts: invariants,
                            source: ValueSource::None,
                        });
                    }
                }
                // Constrain this parameter and its materialized scalar fields.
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
            } else {
                let term = match ty.kind() {
                    TyKind::Ref(..) | TyKind::RawPtr(..) => self.local_address(local),
                    _ => Int::fresh_const(self.z3_ctx, &format!("local_{}", local_idx)),
                };
                self.set_local(local, VmValue {
                    z3_term: term,
                    ty,
                    provenance: None,
                    facts: invariants,
                    source: ValueSource::None,
                });
            }
        }

        self.propagate_entry_block_provenance();
    }

    /// Initialize an array parameter (`[T; N]`): give it a real allocation with
    /// provenance so downstream call effects can record the alloc_id.
    pub(super) fn init_array_param(&mut self, local: Local) {
        let ty = self.body().local_decls[local].ty;
        let TyKind::Array(elem_ty, const_len) = ty.kind() else {
            return;
        };
        let local_idx = local.as_usize();
        let elem_size = self.size_of_ty(*elem_ty);
        let step = (elem_size.max(1)) as usize;
        let align = self.align_sym(*elem_ty);
        let size = self.size_sym(*elem_ty);
        let len_term = mir_utils::eval_array_len(self.tcx, const_len)
            .map_or_else(|| self.const_len_term(const_len), |len| Int::from_u64(self.z3_ctx, len));
        let (alloc_id, base) = self.allocate_slice(len_term.clone(), size, align, Some(*elem_ty));
        self.content_mut(alloc_id).facts.initialized = true;
        self.path_state.current_frame.local_alloc.insert(local, alloc_id);
        let len_concrete = len_term.as_u64();
        for i in 0..len_concrete.map_or(ARRAY_LENGTH_LIMIT, |len| len as usize) {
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
    }

    /// Initialize a reference parameter and materialize its referent.
    pub(super) fn init_reference_param(&mut self, local: Local) {
        let ty = self.body().local_decls[local].ty;
        let TyKind::Ref(_, fallback_pointee, _) = ty.kind() else {
            return;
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
        let initialized = !strips_to_maybe_uninit(pointee_ty);

        // A reference always points within a live allocation, so it carries the
        // pointer-validity facts (`NonNull`, `Allocated`, `InBound`) explicitly —
        // the content property `Init` must not be the only source of pointer
        // validity (see std-subsumption.rs).
        let facts = ValueFacts {
            read_only: shared_ref_is_read_only(ty),
            non_null: true,
            init: initialized,
            in_bounds: true,
            ..Default::default()
        };

        let (alloc_id, base, slice_elem_size) = match pointee_ty.kind() {
            TyKind::Slice(elem_ty) => {
                let len = self.fresh_integer_input(&format!("slice_len_{local_idx}"), self.tcx.types.usize);
                let size = self.size_sym(*elem_ty);
                let isize_max = Int::from_i64(self.z3_ctx, i64::MAX);
                // Bound total bytes; a ZST slice can have `usize::MAX` elements.
                let byte_size = Int::mul(self.z3_ctx, &[&len, &size]);
                self.path_state.constraints.assertions.push(byte_size.le(&isize_max));
                if let TyKind::Array(inner_ty, count) = elem_ty.kind() {
                    let inner_size = self.size_sym(*inner_ty);
                    let count = self.const_len_term(count);
                    let zero = Int::from_u64(self.z3_ctx, 0);
                    self.path_state.constraints.assertions.push(count.ge(&zero));
                    let flat_len = Int::mul(self.z3_ctx, &[&len, &count]);
                    let bounded = inner_size.gt(&zero).implies(&flat_len.le(&isize_max));
                    self.path_state.constraints.assertions.push(bounded);
                }
                let align = self.align_sym(*elem_ty);
                let (id, base) = self.allocate_slice(len, size, align, Some(*elem_ty));
                (id, base, Some(self.size_of_ty(*elem_ty)))
            }
            TyKind::Array(elem_ty, const_len) => {
                let len = self.const_len_term(const_len);
                let size = self.size_sym(*elem_ty);
                let align = self.align_sym(*elem_ty);
                let (id, base) = self.allocate_slice(len, size, align, Some(*elem_ty));
                (id, base, None)
            }
            _ => {
                let align = self.align_sym(pointee_ty);
                let size = self.struct_size_sym(pointee_ty).unwrap_or_else(|| self.size_sym(pointee_ty));
                let (id, base) = self.allocate_with_kind(size, align, Some(pointee_ty), AllocKind::Object);
                (id, base, None)
            }
        };
        if initialized {
            self.content_mut(alloc_id).facts.initialized = true;
        }
        if let Some(elem_size) = slice_elem_size {
            // Keep a bounded byte prefix for `ValidCStr` and `ValidString` checks.
            let step = elem_size.max(1) as usize;
            for i in 0..16 {
                let offset = i * step;
                let byte = Int::fresh_const(self.z3_ctx, &format!("slice_{local_idx}_idx_{i}"));
                self.record_byte_value(alloc_id, offset, byte);
            }
        }
        self.set_local(local, VmValue {
            z3_term: base,
            ty,
            provenance: Some(Provenance {
                alloc_id,
                offset: Int::from_u64(self.z3_ctx, 0),
                offset_kind: None,
            }),
            facts,
            source: ValueSource::None,
        });
        if slice_elem_size.is_some() {
            return;
        }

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
                alloc_id,
                pointee_ty,
                Vec::new(),
                value,
            );
        }

        self.init_struct_referent_fields(local, pointee_ty);
    }

    /// Materialize fields read through a struct reference at function entry.
    fn init_struct_referent_fields(&mut self, local: Local, pointee_ty: Ty<'tcx>) {
        let TyKind::Adt(adt, args) = pointee_ty.kind() else {
            return;
        };
        if adt.is_enum() {
            return;
        }
        let mut elem_alloc: FxHashMap<Ty<'tcx>, (AllocId, Int<'z3>)> = FxHashMap::default();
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
                    let term = Int::fresh_const(self.z3_ctx, &format!("ref_field_{}_{}", local.as_usize(), index));
                    self.set_field_value(local, vec![index], VmValue {
                        z3_term: term,
                        ty: field_ty,
                        provenance: None,
                        facts: ValueFacts { init: true, ..Default::default() },
                        source: ValueSource::None,
                    });
                }
                _ => {}
            }
        }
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
