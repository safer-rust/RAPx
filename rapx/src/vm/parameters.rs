#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use rustc_middle::{
    mir::Local,
    ty::{GenericParamDefKind, Mutability, Ty, TyKind},
};
use z3::ast::{Bool, Int};

use crate::contract::type_invariants::has_json_type_invariants;
use crate::def_ids::strips_to_maybe_uninit;
use crate::limit::ARRAY_LENGTH_LIMIT;
use crate::util::mir_utils;

use super::state::{Provenance, ValueFacts, ValueSource, VmExecutor, VmValue};

impl<'tcx> VmExecutor<'tcx> {
    /// For a valid Layout, rounding the size up to its alignment fits in
    /// isize. For power-of-two a this is equivalent to size <= 2^(bits-1) - a.
    fn constrain_layout(&mut self, local: Local, ty: Ty<'tcx>) {
        let Some((size, align)) = self.alloc_layout_fields(ty) else {
            return;
        };
        let field = |index| {
            let mut leaves = self
                .field_paths(local)
                .into_iter()
                .filter(|p| p.first() == Some(&index));
            let first = leaves.next()?;
            if leaves.next().is_some() {
                return None;
            }
            Some(self.field_value(local, &first)?.z3_term.clone())
        };
        let (Some(size), Some(align)) = (field(size), field(align)) else {
            return;
        };
        let bits = self.tcx.data_layout.pointer_size().bits();
        let powers = (0..bits)
            .map(|i| align.eq(crate::vm::u128_term(1u128 << i)))
            .collect::<Vec<_>>();
        self.push_path_constraint(Bool::or(&powers));
        self.push_path_constraint(align.gt(0));
        self.push_path_constraint(size.le(crate::vm::u128_term(1u128 << (bits - 1)) - align));
    }

    /// Initialize MIR locals and their symbolic parameter constraints at function entry.
    pub(crate) fn init_parameters(&mut self) {
        let arg_count = self.frame_body().arg_count;
        let local_count = self.frame_body().local_decls.len();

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

        let mut structs = Vec::new();
        for local_idx in 1..local_count {
            let local = Local::from_usize(local_idx);
            let decl = &self.frame_body().local_decls[local];
            let ty = decl.ty;

            self.ensure_local_allocation(local);

            let invariants = ValueFacts::default();
            if local_idx <= arg_count {
                match ty.kind_ref() {
                    TyKind::Adt(adt_def, _) if adt_def.is_struct() => {
                        self.materialize_struct(local);
                        self.constrain_layout(local, ty);
                        self.init_slice_iter_param(local);
                        if !has_json_type_invariants(self.tcx, ty) {
                            self.assert_nested_input_invariants(local, ty);
                        }
                        structs.push(local);
                    }
                    TyKind::Tuple(fields) if !fields.is_empty() => self.materialize_struct(local),
                    TyKind::Adt(adt_def, _) if adt_def.is_enum() => self.materialize_enum(local),
                    TyKind::Ref(..) => {
                        self.init_reference_param(local);
                    }
                    TyKind::RawPtr(pointee, _) => {
                        let pointee_align = self.align_sym(*pointee);
                        let (alloc_id, base) =
                            self.allocate_external(None, pointee_align, Some(*pointee));
                        let source = self
                            .raw_slice_len_source(*pointee, &format!("slice_len_{}", local_idx));
                        self.set_local(
                            local,
                            VmValue {
                                z3_term: base,
                                ty,
                                provenance: Some(Provenance {
                                    alloc_id,
                                    offset: self.int(0),
                                    offset_kind: None,
                                }),
                                facts: invariants,
                                source,
                            },
                        );
                    }
                    TyKind::Array(..) => {
                        self.init_array_param(local);
                    }
                    TyKind::Bool
                    | TyKind::Char
                    | TyKind::Int(_)
                    | TyKind::Uint(_)
                    | TyKind::Float(_) => {
                        let val = Int::fresh_const(&format!("arg_{}", local_idx));
                        self.set_local(
                            local,
                            VmValue {
                                z3_term: val,
                                ty,
                                provenance: None,
                                facts: ValueFacts {
                                    init: true,
                                    ..invariants
                                },
                                source: ValueSource::None,
                            },
                        );
                    }
                    _ => {
                        let term = Int::fresh_const(&format!("param_{}", local_idx));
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
                }
                if Self::is_bound_pair(ty) {
                    self.materialize_bound_pair(local, ty);
                }
                // A by-value generic parameter supplies one initialized T.
                // Its representation can contain padding or uninitialized fields.
                if matches!(ty.kind_ref(), TyKind::Param(_))
                    && let Some(id) = self.local_alloc_id(local)
                {
                    self.content_mut(id).copied_prefix = Some((ty, self.int(1)));
                }
                self.mark_received(local);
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
                    _ => Int::fresh_const(&format!("local_{}", local_idx)),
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
        }
        // An invariant can leave alternatives of a state, so every other local
        // has to be initialized first.
        for local in structs {
            self.for_each_alternative(|state| state.assert_value_invariants(local));
        }
    }

    /// Initialize an array parameter (`[T; N]`): give it a real allocation with
    /// provenance so downstream call effects can record the alloc_id.
    pub(super) fn init_array_param(&mut self, local: Local) {
        let ty = self.frame_body().local_decls[local].ty;
        let TyKind::Array(elem_ty, const_len) = ty.kind_ref() else {
            return;
        };
        let align = self.align_sym(*elem_ty);
        let size = self.size_sym(*elem_ty);
        let len_term = mir_utils::eval_array_len(self.tcx, const_len)
            .map_or_else(|| self.const_len_term(const_len), |len| self.int(len));
        let (alloc_id, base) = self.allocate_slice(len_term.clone(), size, align, Some(*elem_ty));
        self.content_mut(alloc_id).facts.init = true;
        self.path_state
            .current_frame
            .local_alloc
            .insert(local, alloc_id);
        // Symbolic index arrays use one snapshot for the whole input.
        let count = len_term.as_u64().map_or_else(
            || {
                if elem_ty.is_usize() {
                    0
                } else {
                    ARRAY_LENGTH_LIMIT
                }
            },
            |len| len as usize,
        );
        let elements = self.materialize_array_elements(local, *elem_ty, count);
        // Like a byte-array aggregate, a byte array also keeps its bytes.
        if mir_utils::is_u8_array_or_slice(ty) {
            for (offset, byte) in elements.into_iter().enumerate() {
                self.record_byte_value(alloc_id, offset, byte);
            }
        }
        self.set_local(
            local,
            VmValue {
                z3_term: base,
                ty,
                provenance: Some(Provenance {
                    alloc_id,
                    offset: self.int(0),
                    offset_kind: None,
                }),
                facts: ValueFacts {
                    init: true,
                    ..Default::default()
                },
                source: if elem_ty.is_usize() || matches!(elem_ty.kind(), TyKind::Param(_)) {
                    ValueSource::IndexArrayInput(alloc_id)
                } else {
                    ValueSource::None
                },
            },
        );
    }

    /// Initialize a reference parameter and materialize its referent.
    pub(super) fn init_reference_param(&mut self, local: Local) {
        let ty = self.frame_body().local_decls[local].ty;
        let TyKind::Ref(_, pointee_ty, mutability) = ty.kind_ref() else {
            return;
        };
        let local_idx = local.as_usize();
        let pointee_ty = *pointee_ty;
        // References to `MaybeUninit` values do not establish `Init`.
        let initialized = !strips_to_maybe_uninit(pointee_ty);

        // Reference validity is independent of whether its contents are initialized.
        let mut facts = ValueFacts {
            non_null: true,
            init: initialized,
            ..Default::default()
        };

        let (alloc_id, base) = self.allocate_typed_referent(pointee_ty);
        if *mutability == Mutability::Mut && matches!(pointee_ty.kind_ref(), TyKind::Slice(_)) {
            let size = self.alloc(alloc_id).size.clone();
            let end = &base + &size;
            let zero = self.int(0);
            for previous in 1..local_idx {
                let Some(other) = self.local_value(Local::from_usize(previous)) else {
                    continue;
                };
                if !matches!(other.ty.kind_ref(), TyKind::Ref(_, ty, Mutability::Mut)
                    if matches!(ty.kind_ref(), TyKind::Slice(_)))
                {
                    continue;
                }
                let Some(other_id) = other.provenance_alloc_id() else {
                    continue;
                };
                let other_alloc = self.alloc(other_id);
                let other_end = &other_alloc.base + &other_alloc.size;
                self.push_path_constraint(z3::ast::Bool::or(&[
                    size.eq(&zero),
                    other_alloc.size.eq(&zero),
                    end.le(&other_alloc.base),
                    other_end.le(&base),
                ]));
            }
        }
        self.restrict_shared_writes(ty, &base, self.slice_len_of_alloc(alloc_id), &mut facts);
        // MIR erases the borrow region. Keep the signature's region on the
        // referent so casts and copies into raw pointer fields preserve it.
        if let Some(arg) =
            super::liveness::fn_arg_ty(self.tcx, self.current_def_id(), local_idx - 1)
            && let TyKind::Ref(region, _, _) = arg.kind_ref()
            && !matches!(region.kind(), rustc_middle::ty::RegionKind::ReErased)
        {
            self.alloc_mut(alloc_id).liveness = Some(*region);
        }
        let slice_elem_size = match pointee_ty.kind_ref() {
            TyKind::Slice(elem) => self.known_size_of_ty(*elem).filter(|size| *size > 0),
            _ => None,
        };
        if initialized {
            self.content_mut(alloc_id).facts.init = true;
        }
        if let Some(elem_size) = slice_elem_size {
            // Keep a bounded byte prefix for `ValidCString` and `ValidString` checks.
            let step = elem_size as usize;
            for i in 0..crate::limit::SLICE_INPUT_PREFIX {
                let offset = i * step;
                let byte = Int::fresh_const(&format!("slice_{local_idx}_idx_{i}"));
                self.record_byte_value(alloc_id, offset, byte);
            }
        }
        self.set_local(
            local,
            VmValue {
                z3_term: base,
                ty,
                provenance: Some(Provenance {
                    alloc_id,
                    offset: self.int(0),
                    offset_kind: None,
                }),
                facts,
                source: ValueSource::None,
            },
        );
        self.record_pointee_bound(local);
        // Repeated reads of a scalar referent must observe the same initial value.
        if matches!(
            pointee_ty.kind_ref(),
            TyKind::Uint(_) | TyKind::Int(_) | TyKind::Bool | TyKind::Char
        ) {
            let scalar =
                self.fresh_integer_input(&format!("ref_arg_{local_idx}_value"), pointee_ty);
            let mut value = VmValue::new(scalar, pointee_ty);
            value.facts.init = true;
            if *mutability == Mutability::Not {
                value.source = ValueSource::SharedScalarReferent;
            }
            self.store_value(alloc_id, pointee_ty, Vec::new(), value);
        }

        if pointee_ty.is_enum() {
            let value = self.enum_input(pointee_ty);
            self.store_value(alloc_id, pointee_ty, Vec::new(), value);
        }
        self.materialize_referent_fields(local, pointee_ty);
        if has_json_type_invariants(self.tcx, pointee_ty) {
            // The referent's declared initialized prefix also applies through a reference.
            self.assert_value_invariants(local);
        }
        let invariants = self.bounded_init_invariants(pointee_ty);
        if !invariants.is_empty() {
            self.assert_invariants_on_local(local, invariants);
        }
        self.assert_nested_bounded_init_invariants_for_value(local, pointee_ty);
        self.init_slice_iter_param(local);
    }
}
