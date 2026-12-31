//! Where bitwise copies put values that need a single owner.
//!
//! `ptr::read` and `ptr::copy` copy the bytes of a value even if its type is not
//! `Copy`. Two places can then hold the same value, but only one of them may use
//! it. A function can pass through such a state, as a swap does, but must not
//! return in it: its caller could use and drop both. The copies are recorded in
//! order, so following them back from a place leads to where its value was first.
use super::whole_copy::quotient;
use super::*;
use crate::{
    contract::{Property, PropertyKind, attr::get_call_requires_from_annotation},
    util::name::short_fn_name,
};
use rustc_middle::ty::{ClauseKind, GenericArg};

/// Where a copied value is.
#[derive(Clone, Debug)]
pub(crate) enum ValuePlace {
    /// In the storage `root`, `start` units after its base.
    Memory { root: AllocId, start: Int },
    /// In no storage: the copy with this index read it into a value.
    Read(usize),
    /// Nowhere before this write.
    New,
    /// In memory that cannot be told apart from other memory.
    Unknown,
}

/// A bitwise copy of values, or a write of a value that was read or is new.
#[derive(Clone, Debug)]
pub(crate) struct ValueCopy {
    from: ValuePlace,
    to: ValuePlace,
    /// How many units were copied.
    len: Int,
    /// The size of a generic type, or else one byte.
    unit: Int,
    /// Something else than the recorded memory owns the values now.
    owned_elsewhere: bool,
}

impl ValueCopy {
    /// The storages that this copy reads or writes.
    fn roots(&self) -> impl Iterator<Item = AllocId> {
        [&self.from, &self.to]
            .into_iter()
            .filter_map(|place| match place {
                ValuePlace::Memory { root, .. } => Some(*root),
                _ => None,
            })
    }
}

impl<'tcx> VmExecutor<'tcx> {
    /// Record a read of the value of type `ty` behind `source`. The result names
    /// this copy and travels with the value.
    pub(crate) fn record_value_read(
        &mut self,
        source: &VmValue<'tcx>,
        ty: Ty<'tcx>,
    ) -> Option<usize> {
        let index = self.path_state.value_copies.len();
        let (len, unit) = self.value_extent_behind(source, ty)?;
        let from = self.value_place(source, &unit);
        self.push_value_copy(from, ValuePlace::Read(index), len, unit);
        Some(index)
    }

    /// Record what an assignment of `value`, the result of `rvalue`, to `place`
    /// reads from memory and writes to it.
    pub(crate) fn record_assigned_value(
        &mut self,
        place: &Place<'tcx>,
        rvalue: &Rvalue<'tcx>,
        value: &mut VmValue<'tcx>,
    ) {
        let in_memory = |place: &Place<'tcx>| {
            place
                .projection
                .iter()
                .any(|projection| matches!(projection, ProjectionElem::Deref))
        };
        if let Rvalue::Use(Operand::Copy(source), ..) = rvalue
            && in_memory(source)
        {
            value.facts.read_by = self
                .address_of_place(source)
                .and_then(|source| self.record_value_read(&source, source.ty));
        }
        if in_memory(place)
            && let Some(target) = self.address_of_place(place)
        {
            let operands = match rvalue {
                Rvalue::Use(operand, ..) => std::slice::from_ref(operand),
                Rvalue::Aggregate(_, operands) => &operands.raw,
                _ => &[],
            };
            let moved = operands.iter().filter_map(|operand| match operand {
                Operand::Move(place) => place.as_local(),
                _ => None,
            });
            self.record_value_write(&target, target.ty, value, moved);
            value.facts.read_by = None;
        }
    }

    /// Record a write of `value`, which was in the locals `moved`, as a value of
    /// type `ty` behind `target`.
    pub(crate) fn record_value_write(
        &mut self,
        target: &VmValue<'tcx>,
        ty: Ty<'tcx>,
        value: &VmValue<'tcx>,
        moved: impl IntoIterator<Item = Local>,
    ) {
        if self.path_state.value_copies.is_empty() {
            return;
        }
        // A read value can also be only a part of `value`.
        if value.facts.read_by.is_none() {
            for local in moved {
                self.give_away_local(local);
            }
        }
        let Some((len, unit)) = self.value_extent_behind(target, ty) else {
            return;
        };
        let from = value
            .facts
            .read_by
            .map_or(ValuePlace::New, ValuePlace::Read);
        let to = self.value_place(target, &unit);
        self.push_value_copy(from, to, len, unit);
    }

    /// Record a copy of `count` values of type `ty` from `source` to `target`.
    pub(crate) fn record_value_copy(
        &mut self,
        source: &VmValue<'tcx>,
        target: &VmValue<'tcx>,
        ty: Ty<'tcx>,
        count: &Int,
    ) {
        if let Some((len, unit)) = self
            .owned_extent(source, ty, count)
            .or_else(|| self.viewed_extent(&[source, target], ty, count))
        {
            let from = self.value_place(source, &unit);
            let to = self.value_place(target, &unit);
            self.push_value_copy(from, to, len, unit);
        }
    }

    /// Record a copy of `count` elements of type `ty` between two storages, each
    /// given with the index of the first element.
    pub(crate) fn record_element_copy(
        &mut self,
        source: (AllocId, &Int),
        target: (AllocId, &Int),
        ty: Ty<'tcx>,
        count: &Int,
    ) {
        if self.needs_single_owner(ty, self.target_def_id) {
            let (len, unit) = self.value_extent(ty, count);
            let [from, to] = [source, target].map(|(root, index)| ValuePlace::Memory {
                root,
                start: self.value_extent(ty, index).0,
            });
            self.push_value_copy(from, to, len, unit);
        }
    }

    /// Record that `left` and `right` exchange a value of type `ty`. This alone
    /// leaves every value in one place, so it only matters after other copies.
    pub(crate) fn record_value_swap(
        &mut self,
        left: &VmValue<'tcx>,
        right: &VmValue<'tcx>,
        ty: Ty<'tcx>,
    ) {
        let index = self.path_state.value_copies.len();
        if index == 0 {
            return;
        }
        if let Some((len, unit)) = self.value_extent_behind(left, ty) {
            let [a, b] = [left, right].map(|pointer| self.value_place(pointer, &unit));
            let saved = ValuePlace::Read(index);
            for (from, to) in [(a.clone(), saved.clone()), (b.clone(), a), (saved, b)] {
                self.push_value_copy(from, to, len.clone(), unit.clone());
            }
        }
    }

    fn push_value_copy(&mut self, from: ValuePlace, to: ValuePlace, len: Int, unit: Int) {
        self.path_state.value_copies.push(ValueCopy {
            from,
            to,
            len,
            unit,
            owned_elsewhere: false,
        });
    }

    /// Record that the value at `place` is dropped.
    pub(crate) fn record_value_drop(&mut self, place: &Place<'tcx>) {
        if self.path_state.value_copies.is_empty() {
            return;
        }
        if let Some(address) = self.address_of_place(place)
            && let Some(id) = address.provenance_alloc_id()
            && self.is_copied_storage(self.root_alloc(id))
            && let Some(index) = self.record_value_read(&address, address.ty)
        {
            self.path_state.value_copies[index].owned_elsewhere = true;
        }
        if place.projection.is_empty() {
            self.give_away_local(place.local);
        }
    }

    /// Record that something else than the recorded memory owns the values that were
    /// read into `local`.
    pub(crate) fn give_away_local(&mut self, local: Local) {
        if let Some(id) = self.local_alloc_id(local) {
            for index in self.dropped_reads(id) {
                self.path_state.value_copies[index].owned_elsewhere = true;
            }
        }
    }

    /// The copies that read the values that a drop of the storage `id` drops, also
    /// those in a `Box`.
    fn dropped_reads(&self, id: AllocId) -> Vec<usize> {
        let mut storages = vec![id];
        let mut reads = Vec::new();
        let mut next = 0;
        while let Some(&id) = storages.get(next) {
            next += 1;
            for ((ty, path), value) in &self.content(id).values {
                if !self.drops_field(*ty, path) {
                    continue;
                }
                reads.extend(value.facts.read_by);
                if matches!(value.ty.kind_ref(), TyKind::Adt(def, _) if type_ids::is_std_box(def.did()))
                    && let Some(content) = value.provenance_alloc_id()
                    && !storages.contains(&content)
                {
                    storages.push(content);
                }
            }
        }
        reads
    }

    /// Whether a drop of a `ty` drops the field at `path` in it. It does not drop
    /// the content of a `ManuallyDrop`.
    fn drops_field(&self, mut ty: Ty<'tcx>, path: &[usize]) -> bool {
        let env = crate::compat::typing_env_post_analysis(self.tcx, self.current_def_id());
        for &field in path {
            if !ty.needs_drop(self.tcx, env) {
                return false;
            }
            match self.aggregate_field_tys(ty).get(field) {
                Some(field) => ty = *field,
                None => return true,
            }
        }
        ty.needs_drop(self.tcx, env)
    }

    /// Whether a recorded copy reads or writes the storage `id`.
    pub(crate) fn is_copied_storage(&self, id: AllocId) -> bool {
        let mut copies = self.path_state.value_copies.iter();
        copies.any(|copy| copy.roots().any(|root| root == id))
    }

    /// The units and the unit size of the value of type `ty` behind `pointer`. A
    /// `MaybeUninit` can hold any bytes, so what it holds depends on the storage.
    fn value_extent_behind(&mut self, pointer: &VmValue<'tcx>, ty: Ty<'tcx>) -> Option<(Int, Int)> {
        let one = self.int(1);
        if ty.is_union() {
            self.viewed_extent(&[pointer], ty, &one)
        } else {
            self.owned_extent(pointer, ty, &one)
        }
    }

    /// The units and the unit size of `count` values of type `ty` behind `pointer`,
    /// or `None` if any number of places can hold such a value.
    fn owned_extent(
        &mut self,
        pointer: &VmValue<'tcx>,
        ty: Ty<'tcx>,
        count: &Int,
    ) -> Option<(Int, Int)> {
        let (ty, owner) = self.stored_value_ty(pointer, ty);
        if !self.needs_single_owner(ty, owner) {
            return None;
        }
        self.size_sym(ty);
        Some(self.value_extent(ty, count))
    }

    /// Like `owned_extent`, for the values in the storage behind `pointers`, which
    /// are accessed as `count` values of another type `ty`, such as bytes. An
    /// access to a part of a value is recorded as an unknown copy, because the parts
    /// can go anywhere.
    fn viewed_extent(
        &mut self,
        pointers: &[&VmValue<'tcx>],
        ty: Ty<'tcx>,
        count: &Int,
    ) -> Option<(Int, Int)> {
        let stored = pointers
            .iter()
            .filter_map(|pointer| self.stored_element_ty(pointer.provenance_alloc_id()?))
            .find(|stored| self.needs_single_owner(*stored, self.target_def_id))?;
        self.size_sym(stored);
        let unit = self.value_extent(stored, count).1;
        let bytes = (count * self.size_sym(ty)).simplify();
        if let Some(len) = quotient(&bytes, &unit, 32) {
            return Some((len, unit));
        }
        if !self.path_state.value_copies.is_empty() {
            let len = self.int(0);
            self.push_value_copy(ValuePlace::Unknown, ValuePlace::Unknown, len, unit);
        }
        None
    }

    /// The type of the values behind `pointer`, and the function whose bounds
    /// apply to it. An inlined generic body names its own type parameters, so its
    /// `ty` stands for the type that the storage was created with.
    fn stored_value_ty(&self, pointer: &VmValue<'tcx>, ty: Ty<'tcx>) -> (Ty<'tcx>, DefId) {
        let stored = pointer
            .provenance_alloc_id()
            .and_then(|id| self.stored_element_ty(id));
        match stored {
            Some(stored) if matches!(ty.kind(), TyKind::Param(_)) => {
                // Preserve an actual field parameter and its target Copy bounds.
                let ty = if stored.walk().skip(1).any(|part| part.as_type() == Some(ty)) {
                    ty
                } else {
                    stored
                };
                (ty, self.target_def_id)
            }
            _ => (ty, self.current_def_id()),
        }
    }

    /// Whether two places must not hold the same value of type `ty`, because both
    /// would drop it or write through it.
    fn needs_single_owner(&self, ty: Ty<'tcx>, owner: DefId) -> bool {
        let is_mut_ref = |part: GenericArg<'tcx>| {
            matches!(
                part.as_type().map(|ty| ty.kind()),
                Some(TyKind::Ref(_, _, Mutability::Mut))
            )
        };
        let env = crate::compat::typing_env_post_analysis(self.tcx, owner);
        !ty.is_union()
            && !self.tcx.type_is_copy_modulo_regions(env, ty)
            && (ty.needs_drop(self.tcx, env) || ty.walk().any(is_mut_ref))
            && !self.is_declared_copyable(ty, owner)
    }

    /// Whether a bound of `owner` or the contract of the target says that a bitwise
    /// copy of a `ty` is a value of its own.
    fn is_declared_copyable(&self, ty: Ty<'tcx>, owner: DefId) -> bool {
        let is_copyable = |property: &Property<'tcx>| {
            property.kind() == Some(PropertyKind::Trait)
                && safety_tags::spec::TraitArgs::from_property(property).is_some_and(|args| {
                    args.t == ty && matches!(args.bound, "Copy" | "TrivialClone")
                })
        };
        self.tcx
            .clauses_of(owner)
            .clauses
            .iter()
            .any(|(clause, _)| {
                matches!(clause.kind().skip_binder(), ClauseKind::Trait(bound)
                if bound.self_ty() == ty
                    && short_fn_name(self.tcx, bound.def_id()) == "TrivialClone")
            })
            || get_call_requires_from_annotation(self.tcx, self.target_def_id)
                .properties
                .iter()
                .any(|property| match property.disjuncts() {
                    [] => is_copyable(property),
                    disjuncts => disjuncts.iter().all(is_copyable),
                })
    }

    fn value_extent(&self, mut ty: Ty<'tcx>, count: &Int) -> (Int, Int) {
        let mut len = count.clone();
        while let TyKind::Array(element, count) = ty.kind_ref() {
            len = Int::mul(&[&len, &self.const_len_term(count)]);
            ty = *element;
        }
        let size = self.size_sym_read(ty).simplify();
        if size.as_u64().is_some() {
            (len * size, self.int(1))
        } else {
            (len, size)
        }
    }

    fn value_place(&self, pointer: &VmValue<'tcx>, unit: &Int) -> ValuePlace {
        pointer
            .provenance
            .as_ref()
            .and_then(|prov| {
                let (root, offset) = self.storage_location(prov.alloc_id, &prov.offset);
                let start = quotient(&offset, unit, 32)?;
                Some(ValuePlace::Memory { root, start })
            })
            .unwrap_or(ValuePlace::Unknown)
    }

    /// Whether one of the `count` values of type `ty` behind `pointer` is also in
    /// another place, `None` if this cannot be decided. The caller expects this for
    /// memory that the contract declares with `Alias`.
    pub(crate) fn shares_a_value(
        &self,
        pointer: &VmValue<'tcx>,
        ty: Ty<'tcx>,
        count: &Int,
    ) -> Option<bool> {
        let copies = &self.path_state.value_copies;
        let id = pointer.provenance_alloc_id().map(|id| self.root_alloc(id));
        if copies.is_empty() || id.is_none_or(|id| self.has_alias_hazard(id)) {
            return Some(false);
        }
        let (ty, _) = self.stored_value_ty(pointer, ty);
        let (len, unit) = self.value_extent(ty, count);
        let ValuePlace::Memory { root, start } = self.value_place(pointer, &unit) else {
            return None;
        };
        // Values of another size cannot be these values, unless they were read from
        // or written to the same memory.
        let mut roots = vec![root];
        let same_size = copies.iter().filter(|copy| copy.unit == unit);
        for id in same_size.flat_map(ValueCopy::roots) {
            if !roots.contains(&id) {
                roots.push(id);
            }
        }
        if copies.iter().any(|copy| {
            [&copy.from, &copy.to].into_iter().any(|place| match place {
                ValuePlace::Memory { root, .. } => copy.unit != unit && roots.contains(root),
                ValuePlace::Read(index) => copies[*index].unit != copy.unit,
                ValuePlace::New => false,
                ValuePlace::Unknown => true,
            })
        }) {
            return None;
        }

        let end = copies.len();
        let position = Int::fresh_const("value_position");
        let own = self.value_origin(self.int(2 * root.0 as u64), position.clone(), end);
        let in_target =
            |position: &Int| Bool::and(&[position.ge(&start), position.lt(&(&start + &len))]);
        // Positions do not depend on the addresses of the storages.
        let solver = Solver::new();
        self.assert_path_constraints(&solver);
        // Values without bytes are all the same.
        solver.assert(unit.gt(&self.int(0)));
        solver.assert(in_target(&position));

        // Another position of the same values, other memory, and the values that
        // are no longer in memory.
        let other = Int::fresh_const("other_position");
        let mut others = vec![(
            self.value_origin(self.int(2 * root.0 as u64), other.clone(), end),
            in_target(&other) & other.eq(&position).not(),
        )];
        for id in roots.into_iter().skip(1) {
            if !self.allocation_is_dead(id)
                && !self.has_alias_hazard(id)
                && !self.local_allocations().any(|(_, local)| local == id)
            {
                let size = quotient(&self.alloc(id).size, &unit, 32)?;
                others.push((
                    self.value_origin(self.int(2 * id.0 as u64), other.clone(), end),
                    other.ge(&self.int(0)) & other.lt(&size),
                ));
            }
        }
        let returned = self
            .local_alloc_id(Local::from_usize(0))
            .map(|id| self.dropped_reads(id))
            .unwrap_or_default();
        for (index, copy) in copies.iter().enumerate() {
            if copy.unit == unit && (copy.owned_elsewhere || returned.contains(&index)) {
                others.push((
                    self.value_origin(self.int(2 * index as u64 + 1), other.clone(), index + 1),
                    other.ge(&self.int(0)) & other.lt(&copy.len),
                ));
            }
        }
        let shared: Vec<_> = others
            .into_iter()
            .map(|((kind, at), exists)| exists & kind.eq(&own.0) & at.eq(&own.1))
            .collect();
        solver.assert(Bool::or(&shared));
        match crate::solver::check(&solver) {
            SatResult::Unsat => Some(false),
            SatResult::Sat => Some(true),
            SatResult::Unknown => None,
        }
    }

    /// Follow the first `end` copies back from `position` in `place`. Storage has
    /// even numbers, the copies that read a value odd ones, and new values
    /// negative ones.
    fn value_origin(&self, mut place: Int, mut position: Int, end: usize) -> (Int, Int) {
        let number = |place: &ValuePlace, index: usize| match place {
            ValuePlace::Memory { root, start } => (Int::from_u64(2 * root.0 as u64), start.clone()),
            ValuePlace::Read(index) => (Int::from_u64(2 * *index as u64 + 1), Int::from_u64(0)),
            ValuePlace::New | ValuePlace::Unknown => {
                (Int::from_i64(-(index as i64) - 1), Int::from_u64(0))
            }
        };
        for (index, copy) in self.path_state.value_copies[..end].iter().enumerate().rev() {
            let (to, to_start) = number(&copy.to, index);
            let (from, from_start) = number(&copy.from, index);
            let written = Bool::and(&[
                place.eq(&to),
                position.ge(&to_start),
                position.lt(&(&to_start + &copy.len)),
            ])
            .simplify();
            if written.as_bool() == Some(false) {
                continue;
            }
            position = written.ite(&(&position - to_start + from_start), &position);
            place = written.ite(&from, &place).simplify();
        }
        (place, position)
    }
}
