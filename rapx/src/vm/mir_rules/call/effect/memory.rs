use super::*;

impl<'tcx> VmExecutor<'tcx> {
    pub(super) fn apply_memory_effect(
        &mut self,
        effect: &CallEffect,
        args: &[VmValue<'tcx>],
        arg_locals: &[Option<Local>],
        dest: Local,
        func: &Operand<'tcx>,
    ) {
        match effect {
            CallEffect::LoadMemory { pointer_arg } => {
                let pointer = args.get(*pointer_arg);
                let value = pointer.and_then(|pointer| {
                    let ty = self.frame_body().local_decls[dest].ty;
                    self.read_field_allocation(pointer, ty)
                });
                let ty = self.frame_body().local_decls[dest].ty;
                let read_by = pointer.and_then(|pointer| self.record_value_read(pointer, ty));
                if let Some(mut value) = value {
                    value.ty = ty;
                    value.facts.read_by = read_by;
                    self.set_local(dest, value);
                } else {
                    self.set_opaque_return(dest);
                    if let Some(mut value) = self.local_value(dest).cloned() {
                        value.facts.read_by = read_by;
                        self.set_local(dest, value);
                    }
                    if pointer.is_some_and(|pointer| self.is_received_pointee(pointer)) {
                        self.mark_received(dest);
                    }
                }
            }
            CallEffect::StoreMemory {
                pointer_arg,
                value_arg,
            } => {
                let Some((pointer, value)) = args.get(*pointer_arg).zip(args.get(*value_arg))
                else {
                    self.record_unsupported("volatile_store arguments");
                    return;
                };
                let mut value = value.clone();
                value.facts.init = true;
                self.track_write(pointer, &value);
                let moved = arg_locals.get(*value_arg).copied().flatten();
                self.record_value_write(pointer, value.ty, &value, moved);
                if !self.write_through_pointer(pointer, Vec::new(), value) {
                    self.record_unsupported("volatile_store target");
                }
            }
            CallEffect::AtomicRmw { pointer_arg } => {
                if self.apply_strong_count_atomic_update(args, *pointer_arg, dest, func) {
                    return;
                }
                let Some((pointer, prov)) = args
                    .get(*pointer_arg)
                    .and_then(|value| Some((value, value.provenance.as_ref()?)))
                else {
                    self.record_unsupported("atomic operation target");
                    return;
                };
                self.forget_memory_values(prov.alloc_id);
                let ty = self.frame_body().local_decls[dest].ty;
                let new = VmValue::new(Int::fresh_const("atomic_rmw_new"), ty);
                self.mark_invalid_write(pointer, &new, &self.int(1));
                let old = Int::fresh_const("atomic_rmw_old");
                self.set_local(dest, VmValue::new(old, ty));
            }
            CallEffect::CopyMemory {
                source_arg,
                destination_arg,
                count_arg,
            } => {
                if let (Some(source), Some(target), Some(count)) = (
                    args.get(*source_arg),
                    args.get(*destination_arg),
                    args.get(*count_arg),
                ) {
                    self.copy_memory_values(source, target, count);
                }
            }
            CallEffect::SwapMemory {
                left_arg,
                right_arg,
            } => {
                let Some((left, right)) = args.get(*left_arg).zip(args.get(*right_arg)) else {
                    self.record_unsupported_effect("SwapMemory arguments unavailable");
                    return;
                };
                for pointer in [left, right] {
                    if let Some(provenance) = &pointer.provenance
                        && let Some(ty) = mir_utils::pointee_ty(pointer.ty)
                    {
                        self.invalidate_dropped_values(provenance, ty, Some(1));
                    }
                }
                if !self.swap_memory_values(left, right) {
                    self.record_unsupported_effect("SwapMemory target unsupported");
                }
            }
            CallEffect::FillBytes {
                pointer_arg,
                byte_arg,
                count_arg,
            } => {
                let (Some(pointer), Some(byte), Some(count)) = (
                    args.get(*pointer_arg),
                    args.get(*byte_arg),
                    args.get(*count_arg),
                ) else {
                    self.record_unsupported_effect("FillBytes arguments unavailable");
                    return;
                };
                let concrete_count = count.z3_term.simplify().as_u64();
                if concrete_count == Some(0) {
                    return;
                }
                let (Some(ty), Some(byte_value)) = (
                    mir_utils::pointee_ty(pointer.ty),
                    byte.z3_term.simplify().as_u64(),
                ) else {
                    self.record_unsupported_effect(
                        "FillBytes pointee type or byte value unavailable",
                    );
                    return;
                };
                if let Some(provenance) = &pointer.provenance {
                    self.invalidate_dropped_values(provenance, ty, concrete_count);
                }
                let local = self
                    .find_local_by_address(&pointer.z3_term)
                    .filter(|local| self.frame_body().local_decls[*local].ty == ty);
                let inline_target =
                    self.path_state
                        .inline
                        .arg_referents
                        .iter()
                        .enumerate()
                        .any(|(i, referent)| {
                            referent.is_some()
                                && self
                                    .local_value(Local::from_usize(i + 1))
                                    .is_some_and(|value| value.z3_term == pointer.z3_term)
                        });
                if concrete_count == Some(1)
                    && byte_value <= u8::MAX as u64
                    && self.fill_byte_array(pointer, byte_value)
                {
                    return;
                }
                if concrete_count != Some(1)
                    || (local.is_none() && !inline_target)
                    || !matches!(ty.kind(), TyKind::Int(_) | TyKind::Uint(_))
                    || byte_value > u8::MAX as u64
                {
                    if matches!(ty.kind(), TyKind::Int(_) | TyKind::Uint(_))
                        && byte_value <= u8::MAX as u64
                        && let Some(bytes) = concrete_count
                            .and_then(|count| count.checked_mul(self.known_size_of_ty(ty)?))
                        && bytes <= crate::limit::MAX_EXACT_RANGE_REPEAT as u64
                        && self.fill_external_bytes(pointer, bytes, byte_value)
                    {
                        return;
                    }
                    let allocation = pointer.provenance.as_ref().map(|provenance| {
                        format!(
                            "kind={:?}, element={:?}, size={:?}",
                            self.alloc(provenance.alloc_id).kind,
                            self.alloc(provenance.alloc_id).element_ty,
                            self.allocation_size(provenance.alloc_id),
                        )
                    });
                    self.record_unsupported_effect(&format!(
                        "FillBytes target unsupported: count={concrete_count:?}, local={}, inline_target={inline_target}, pointee={ty:?}, byte={byte_value}, provenance={:?}, allocation={allocation:?}",
                        local.is_some(),
                        pointer.provenance,
                    ));
                    return;
                }
                let value_bits = if byte_value == 0 {
                    0
                } else {
                    let Some(size) = self
                        .known_size_of_ty(ty)
                        .filter(|s| matches!(ty.kind(), TyKind::Uint(_)) && (1..=8).contains(s))
                    else {
                        self.record_unsupported_effect(&format!(
                            "FillBytes nonzero fill unsupported: pointee={ty:?}"
                        ));
                        return;
                    };
                    (0..size).fold(0_u64, |bits, index| bits | (byte_value << (8 * index)))
                };
                let mut value = VmValue::new(self.int(value_bits), ty);
                value.facts.init = true;
                self.write_through_pointer(pointer, Vec::new(), value);
                if let Some(local) = local
                    && let Some(alloc_id) = self
                        .path_state
                        .current_frame
                        .local_alloc
                        .get(&local)
                        .copied()
                {
                    self.content_mut(alloc_id).facts.init = true;
                }
            }
            _ => unreachable!("non-memory call effect"),
        }
    }

    /// Preserve the `ArcInner.strong` field across an atomic add or subtract.
    /// Other atomic operations retain the conservative memory invalidation.
    fn apply_strong_count_atomic_update(
        &mut self,
        args: &[VmValue<'tcx>],
        pointer_arg: usize,
        dest: Local,
        func: &Operand<'tcx>,
    ) -> bool {
        let Some(callee) = mir_utils::dep_callee_def_id(func) else {
            return false;
        };
        use crate::def_ids::intrinsic_api::{Intrinsic, identify};
        let add = match identify(self.tcx, Some(callee)) {
            Some(Intrinsic::AtomicXadd) => true,
            Some(Intrinsic::AtomicXsub) => false,
            _ => return false,
        };
        let Some(pointer) = args.get(pointer_arg) else {
            return false;
        };
        let Some(delta) = args.get(pointer_arg + 1) else {
            return false;
        };
        let Some(provenance) = pointer.provenance.as_ref() else {
            return false;
        };
        let root = self.root_alloc(provenance.alloc_id);
        let Some(offset) = provenance.offset.simplify().as_u64() else {
            return false;
        };
        let mut matching =
            self.content(root)
                .values
                .iter()
                .filter_map(|((view_ty, path), value)| {
                    let TyKind::Adt(adt, _) = view_ty.kind() else {
                        return None;
                    };
                    if !type_ids::is_std_arc_inner(self.tcx, adt.did()) {
                        return None;
                    }
                    let field_index = adt
                        .non_enum_variant()
                        .fields
                        .iter()
                        .position(|field| field.name.as_str() == "strong")?;
                    if path != &[field_index] {
                        return None;
                    }
                    let layout =
                        mir_utils::layout_of_ty(self.tcx, self.current_def_id(), *view_ty)?;
                    (layout.fields.offset(field_index).bytes() == offset)
                        .then(|| (*view_ty, path.clone(), value.clone()))
                });
        let Some((view_ty, path, old)) = matching.next() else {
            return false;
        };
        if matching.next().is_some() {
            return false;
        }
        let next = if add {
            &old.z3_term + &delta.z3_term
        } else {
            &old.z3_term - &delta.z3_term
        };
        let mut updated = old.clone();
        updated.z3_term = self.wrap_integer_term(delta.ty, &next);
        self.store_value(root, view_ty, path, updated);
        let result_ty = self.frame_body().local_decls[dest].ty;
        self.set_local(dest, VmValue::new(old.z3_term, result_ty));
        true
    }
}
