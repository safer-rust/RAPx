//! Values that the checked function received: its parameters, constants and the
//! results of calls that only got such values.
//!
//! A received reference is valid by its type, so a check can rely on it even if
//! the VM does not know its pointee. A reference that an unsafe operation made
//! has no such guarantee. `ValueFacts::received` records the difference: it is
//! set where a value enters the function and travels with its copies.
//!
//! `ContentFacts::received` says the same of everything stored in an
//! allocation. A value read from there is received, whichever one it is. This
//! holds until another value may be written there.

use crate::util::{mir_scan, mir_utils};
use crate::vm::mir_rules::pointer_free_bits;
use crate::vm::state::{VmExecutor, VmValue};
use rustc_middle::mir::{CastKind, Local, Mutability, Place, ProjectionElem, Rvalue};
use rustc_middle::ty::{Ty, TyKind};

impl<'tcx> VmExecutor<'tcx> {
    /// Record that `local` and the memory behind it hold received values.
    pub(crate) fn mark_received(&mut self, local: Local) {
        let Some(&alloc_id) = self.path_state.current_frame.local_alloc.get(&local) else {
            return;
        };
        let mut pending = vec![alloc_id];
        while let Some(id) = pending.pop() {
            let content = self.content_mut(id);
            if std::mem::replace(&mut content.facts.received, true) {
                continue;
            }
            let mut pointees = Vec::new();
            for value in content.values.values_mut() {
                value.facts.received = true;
                pointees.extend(value.provenance_alloc_id());
            }
            pending.extend(pointees.into_iter().map(|id| self.root_alloc(id)));
        }
    }

    /// Track a call to unknown code. A callee that got only received values can
    /// only return and store such values. Otherwise it can store another one in
    /// any memory that it can write.
    pub(crate) fn track_unknown_call(
        &mut self,
        destination: Local,
        args: &[VmValue<'tcx>],
        arg_locals: &[Option<Local>],
    ) {
        for arg in arg_locals.iter().flatten() {
            self.give_away_local(*arg);
        }
        if args.iter().all(|arg| self.is_received(arg)) {
            self.mark_received(destination);
            return;
        }
        let mut pending = args.to_vec();
        for local in arg_locals.iter().flatten() {
            if let Some(&id) = self.path_state.current_frame.local_alloc.get(local) {
                pending.extend(self.content(id).values.values().cloned());
            }
        }
        let mut visited = Vec::new();
        while let Some(pointer) = pending.pop() {
            if pointer.facts.read_only || mir_utils::pointee_ty(pointer.ty).is_none() {
                continue;
            }
            let root = pointer.provenance_alloc_id().map(|id| self.root_alloc(id));
            if visited.contains(&root) {
                continue;
            }
            visited.push(root);
            self.clear_received_memory(&pointer);
            if let Some(id) = root {
                // The VM does not know which values the callee replaced.
                for value in self.content_mut(id).values.values_mut() {
                    value.facts.received = false;
                    pending.push(value.clone());
                }
            }
        }
    }

    /// Track whether `value`, the result of `rvalue`, is still a received one
    /// before it is stored in `place`.
    pub(crate) fn track_assignment(
        &mut self,
        place: &Place<'tcx>,
        rvalue: &Rvalue<'tcx>,
        value: &mut VmValue<'tcx>,
    ) {
        match rvalue {
            // rustc splits `&mut **p` into a copy of the `&mut` behind `p` and a
            // borrow through the copy. As with `&mut *p`, the result is received
            // only if `p` is a received reference: unsafe code can borrow twice
            // through a raw pointer.
            Rvalue::Use(operand, retag) => {
                let unchecked_reborrow = retag.no()
                    && value.ty.ref_mutability() == Some(Mutability::Mut)
                    && operand
                        .place()
                        .is_some_and(|place| !self.goes_through_received(&place));
                value.facts.received =
                    self.value_of_operand(operand).facts.received && !unchecked_reborrow;
            }
            Rvalue::Ref(_, _, source) => value.facts.received = self.is_received_borrow(source),
            // A transmute to another type does not make a valid value.
            Rvalue::Cast(kind, operand, ty) => {
                let source = self.value_of_operand(operand);
                value.facts.received = source.facts.received
                    && (!matches!(kind, CastKind::Transmute) || source.ty == *ty);
            }
            Rvalue::Aggregate(_, operands) => {
                value.facts.received = operands
                    .iter()
                    .all(|operand| self.is_received(&self.value_of_operand(operand)));
            }
            _ => {}
        }
        if !place.projection.is_empty() && !self.is_received(value) {
            self.clear_received_part(place);
        }
        if let Some(pointer) = self.last_dereferenced_pointer(place) {
            self.track_write(&pointer, value);
        }
        self.record_assigned_value(place, rvalue, value);
    }

    /// Track a write of `value` through `pointer`.
    pub(crate) fn track_write(&mut self, pointer: &VmValue<'tcx>, value: &VmValue<'tcx>) {
        if !self.is_received(value) {
            self.clear_received_memory(pointer);
        }
        self.mark_invalid_write(pointer, value, &self.int(1));
    }

    /// Track a copy from the memory behind `source` to the memory behind
    /// `target`, and return whether the copied values were received.
    pub(crate) fn track_copy(&mut self, source: &VmValue<'tcx>, target: &VmValue<'tcx>) -> bool {
        let received = self.is_received_pointee(source);
        if !received {
            self.clear_received_memory(target);
        }
        received
    }

    /// Whether a reference to `place` is valid because it goes through received
    /// references only.
    fn is_received_borrow(&self, place: &Place<'tcx>) -> bool {
        self.goes_through_received(place) && self.is_received_place(place)
    }

    /// Whether `place` is reached through received references only, and not
    /// through a raw pointer.
    fn goes_through_received(&self, place: &Place<'tcx>) -> bool {
        !mir_scan::place_has_raw_deref(self.frame_body(), place)
            && self
                .last_dereferenced_pointer(place)
                .is_none_or(|pointer| pointer.facts.received)
    }

    /// Whether the value at `place` is part of a received one.
    pub(crate) fn is_received_place(&self, place: &Place<'tcx>) -> bool {
        let body = self.frame_body();
        let reads_union = place
            .iter_projections()
            .any(|(base, _)| base.ty(body, self.tcx).ty.is_union());
        if reads_union {
            return false;
        }
        if let Some(pointer) = self.last_dereferenced_pointer(place)
            && pointer.provenance.is_some()
        {
            return self.is_received_pointee(&pointer);
        }
        if mir_scan::place_has_raw_deref(body, place) {
            return false;
        }
        match self.innermost_value(place.local, &direct_fields(place)) {
            Some(value) => self.is_received(value),
            // The VM only knows what is true of everything stored in the local.
            None => self
                .path_state
                .current_frame
                .local_alloc
                .get(&place.local)
                .is_some_and(|&id| self.content(id).facts.received),
        }
    }

    /// Whether everything behind `pointer` was received.
    pub(crate) fn is_received_pointee(&self, pointer: &VmValue<'tcx>) -> bool {
        let Some((id, pointee)) = pointer
            .provenance_alloc_id()
            .zip(mir_utils::pointee_ty(pointer.ty))
        else {
            return false;
        };
        let root = self.root_alloc(id);
        let element = peel_sequences(pointee);
        // A pointer cast can read a reference out of memory that holds none, but
        // generic code cannot cast to its type parameter.
        let stores_pointee = matches!(element.kind(), TyKind::Param(_))
            || [id, root].into_iter().any(|id| {
                // The buffer of a `Vec<T>` has the type `u8`. Only its
                // initialized prefix names `T`.
                let prefix_ty = self.content(id).copied_prefix.as_ref().map(|(ty, _)| *ty);
                let stored_tys = self
                    .alloc(id)
                    .element_ty
                    .as_ty()
                    .into_iter()
                    .chain(prefix_ty);
                stored_tys
                    .flat_map(|ty| ty.walk())
                    .any(|part| part.as_type() == Some(element))
            });
        pointer_free_bits(self, element, 0) || stores_pointee && self.content(root).facts.received
    }

    /// Whether the borrow checker keeps the reference at `fields` in `local`
    /// apart from all others of this kind.
    pub(crate) fn is_exclusive_reference(&self, local: Local, fields: &[usize]) -> bool {
        self.innermost_value(local, fields)
            .is_some_and(|value| self.is_received(value))
    }

    /// Whether the reference at `fields` in `local` was received and the VM does
    /// not know its pointee.
    pub(crate) fn is_received_reference(&self, local: Local, fields: &[usize]) -> bool {
        self.innermost_value(local, fields).is_some_and(|value| {
            value.facts.received && !(value.ty.is_ref() && value.provenance.is_some())
        })
    }

    /// Whether `value` was received. A value without pointers is valid anyway.
    fn is_received(&self, value: &VmValue<'tcx>) -> bool {
        value.facts.received || pointer_free_bits(self, value.ty, 0)
    }

    /// The value at `fields` in `local`, or else the innermost known value that
    /// contains it.
    fn innermost_value(&self, local: Local, fields: &[usize]) -> Option<&VmValue<'tcx>> {
        (1..=fields.len())
            .rev()
            .find_map(|len| self.field_value(local, &fields[..len]))
            .or_else(|| self.local_value(local))
    }

    /// The pointer that the last dereference in `place` reads through.
    fn last_dereferenced_pointer(&self, place: &Place<'tcx>) -> Option<VmValue<'tcx>> {
        let deref = place
            .projection
            .iter()
            .rposition(|projection| matches!(projection, ProjectionElem::Deref))?;
        let base = Place {
            local: place.local,
            projection: self.tcx.mk_place_elems(&place.projection[..deref]),
        };
        let mut pointer = self.value_of_place(&base)?;
        let ty = base.ty(self.frame_body(), self.tcx).ty;
        // After a write through a reborrow, the slot of the reference holds the
        // written value.
        if mir_utils::pointee_ty(ty) == Some(pointer.ty) {
            return None;
        }
        pointer.ty = ty;
        Some(pointer)
    }

    /// Forget that the value at `place`, its parts, and the values that contain
    /// it were received.
    fn clear_received_part(&mut self, place: &Place<'tcx>) {
        let fields = direct_fields(place);
        if let Some(&alloc_id) = self.path_state.current_frame.local_alloc.get(&place.local) {
            let content = self.content_mut(alloc_id);
            content.facts.received = false;
            for ((_, path), value) in &mut content.values {
                if path.iter().zip(&fields).all(|(a, b)| a == b) {
                    value.facts.received = false;
                }
            }
        }
    }

    /// Forget that the memory behind `pointer` holds only received values. An
    /// unknown pointer can point to any memory.
    fn clear_received_memory(&mut self, pointer: &VmValue<'tcx>) {
        let Some(id) = pointer.provenance_alloc_id() else {
            for unit in &mut self.path_state.mem_units {
                unit.content.facts.received = false;
                for value in unit.content.values.values_mut() {
                    value.facts.received = false;
                }
            }
            return;
        };
        let content = self.content_mut(self.root_alloc(id));
        content.facts.received = false;
        for ((_, path), value) in &mut content.values {
            if path.is_empty() {
                value.facts.received = false;
            }
        }
    }
}

/// The element type of nested arrays and slices.
fn peel_sequences(mut ty: Ty<'_>) -> Ty<'_> {
    while let Some(element) = ty.builtin_index() {
        ty = element;
    }
    ty
}

/// The fields that lead to `place`, up to an index.
fn direct_fields(place: &Place<'_>) -> Vec<usize> {
    place
        .projection
        .iter()
        .take_while(|projection| {
            matches!(
                projection,
                ProjectionElem::Field(..) | ProjectionElem::Downcast(..) | ProjectionElem::Deref
            )
        })
        .filter_map(|projection| match projection {
            ProjectionElem::Field(field, _) => Some(field.as_usize()),
            _ => None,
        })
        .collect()
}
