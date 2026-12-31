//! Replay consecutive, MIR-proved exchanges without exposing stale typed contents.

use std::rc::Rc;

use rustc_middle::mir::{
    BasicBlock, Body, Local, Location, NonDivergingIntrinsic, Operand, Place, ProjectionElem,
    RETURN_PLACE, Rvalue, START_BLOCK, StatementKind, TerminatorKind, visit::Visitor,
};
use rustc_middle::ty::{Mutability, TyKind};

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::compat::{FxHashMap, MirTerminatorExt as _};
use z3::ast::{Ast, Bool, Int};

use crate::util::mir_utils;

use super::{
    LoopRangeExchange, VmExecutor,
    state::{AllocId, AllocKind, MemoryContent, OffsetKind, VmValue},
};

#[derive(Clone)]
pub(super) struct PendingExchange<'tcx> {
    roots: [AllocId; 2],
    snapshots: Rc<[MemoryContent<'tcx>; 2]>,
    end: Int,
    pub(super) owner_depth: usize,
}

impl<'tcx> VmExecutor<'tcx> {
    /// Apply a proved exchange after checking the instantiated storage ranges.
    pub(crate) fn apply_range_exchange(
        &mut self,
        exchange: &LoopRangeExchange,
    ) -> Result<(), &'static str> {
        let (left, right, count) = match *exchange {
            LoopRangeExchange::Chunks { left, right, count } => (left, right, count),
            LoopRangeExchange::RestoredElements { cursor, .. } => {
                self.typed_slice_cursor(cursor)
                    .ok_or("missing typed slice for restored elements")?;
                let element = self
                    .local_value(cursor)
                    .and_then(|v| mir_utils::pointee_ty(v.ty));
                return self.permute_slices(&[cursor], element);
            }
            LoopRangeExchange::SlicePermutation(ref inputs) => {
                return self.permute_slices(inputs, None);
            }
            LoopRangeExchange::ShrinkingWindow {
                cursor,
                before,
                after,
            } => return self.shrink_window(cursor, before, after),
        };
        let count = self
            .local_value(count)
            .ok_or("mem exchange could not recover the number of chunks")?
            .z3_term
            .clone();
        let left = self.local_value(left).cloned();
        let right = self.local_value(right).cloned();
        let (left, right) = left
            .zip(right)
            .ok_or("mem exchange could not recover both pointers")?;
        self.exchange_range(left, right, count)
    }

    fn slice_cursor(
        &self,
        base: &VmValue<'tcx>,
    ) -> Result<(Int, &Int, rustc_middle::ty::Ty<'tcx>), &'static str> {
        let prov = base.provenance.as_ref().ok_or("missing range provenance")?;
        let alloc = self.alloc(prov.alloc_id);
        let AllocKind::Slice { len } = &alloc.kind else {
            return Err("missing backing slice");
        };
        let backing = alloc
            .element_ty
            .as_ty()
            .ok_or("missing slice element type")?;
        if alloc.parent.is_some() || base.facts.read_only {
            return Err("expected writable slice storage");
        }
        let index = match &prov.offset_kind {
            Some(OffsetKind::Element { index, stride })
                if Some(stride) == self.cached_size(backing)
                    || self
                        .known_size_of_ty(backing)
                        .is_some_and(|n| stride.as_u64() == Some(n)) =>
            {
                index.clone()
            }
            _ if prov.offset.simplify().as_u64() == Some(0) => self.int(0),
            _ if self.known_size_of_ty(backing) == Some(1) => prov.offset.clone(),
            _ => return Err("missing element offset for range cursor"),
        };
        Ok((index, len, backing))
    }

    /// Unlike word exchanges, individual reads must have exactly the
    /// element type of the initialized backing storage.
    pub(crate) fn typed_slice_cursor(&self, cursor: Local) -> Option<(Int, Int)> {
        let base = self.local_value(cursor)?;
        let TyKind::RawPtr(element, Mutability::Mut) = base.ty.kind_ref() else {
            return None;
        };
        let (index, len, backing) = self.slice_cursor(base).ok()?;
        (*element == backing).then(|| (index, len.clone()))
    }

    /// Express the interval in units of the backing slice. A view through
    /// MaybeUninit words must exchange whole original elements: every
    /// offset and count accepted by the proof is a copy or difference of
    /// the two input counts, so a common factor is preserved throughout.
    fn shrink_window(
        &mut self,
        cursor: Local,
        before: Local,
        after: Local,
    ) -> Result<(), &'static str> {
        let base = self
            .local_value(cursor)
            .ok_or("missing range cursor")?
            .clone();
        let TyKind::RawPtr(element, Mutability::Mut) = base.ty.kind_ref() else {
            return Err("expected mutable range cursor");
        };
        let (index, len, backing) = self.slice_cursor(&base)?;
        let alloc = self.alloc(
            base.provenance_alloc_id()
                .ok_or("missing range provenance")?,
        );
        let get = |l| {
            self.local_value(l)
                .map(|v| &v.z3_term)
                .ok_or("missing range count")
        };
        let (a, b) = (get(before)?, get(after)?);
        let stride = self.known_size_of_ty(*element);
        let (start, end, factor) = if *element == backing {
            let start = &index - a;
            let end = &index + b;
            if !self.path_implies(&(start.ge(0) & end.le(len))) {
                return Err("unproved input bounds for range permutation");
            }
            (start, end, self.int(1))
        } else {
            let TyKind::Adt(def, args) = element.kind_ref() else {
                return Err("unsupported range view");
            };
            if !crate::def_ids::type_ids::is_maybe_uninit_type(def.did())
                || !matches!(args.type_at(0).kind_ref(), TyKind::Uint(_))
            {
                return Err("expected uninitialized unsigned word view");
            }
            let word = self.int(stride.filter(|n| *n > 0).ok_or("unknown range word size")?);
            let size = self
                .cached_size(backing)
                .cloned()
                .or_else(|| self.known_size_of_ty(backing).map(|n| self.int(n)))
                .ok_or("unknown backing element size")?;
            let factor = size.div(&word);
            let valid = size.gt(0)
                & size.modulo(&word).eq(0)
                & alloc.align.ge(self.int(
                    self.known_align_of_ty(*element)
                        .ok_or("unknown range word alignment")?,
                ))
                & a.eq(&index * &factor)
                & b.eq((len - &index) * &factor);
            if !self.path_implies(&valid) {
                return Err("unproved whole-element range view");
            }
            (self.int(0), len.clone(), factor)
        };
        self.permute_slices(&[cursor], Some(backing))?;
        // Overapproximate every exit while retaining the containment relation.
        let ty = self.tcx.types.usize;
        let position = self.fresh_integer_input("window_position", ty);
        let left = self.fresh_integer_input("window_before", ty);
        let right = self.fresh_integer_input("window_after", ty);
        self.push_path_constraint((&position - &left).ge(&start) & (&position + &right).le(&end));
        self.set_local(before, VmValue::new(left * &factor, ty));
        self.set_local(after, VmValue::new(right * &factor, ty));
        let delta = VmValue::new((&position - &index) * factor, self.tcx.types.isize);
        self.apply_pointer_add(cursor, &base, &delta, stride, false);
        Ok(())
    }

    fn permute_slices(
        &mut self,
        inputs: &[Local],
        raw_window: Option<rustc_middle::ty::Ty<'tcx>>,
    ) -> Result<(), &'static str> {
        if self.path_state.memory_events.is_some()
            || self.path_state.inline.pending_exchange.is_some()
            || !self.path_state.inline.deferred_field_writes.is_empty()
            || self
                .path_state
                .caller_frames
                .iter()
                .any(|frame| !frame.deferred_writes.is_empty())
        {
            return Err("slice permutation requires all writes to be visible");
        }
        let mut roots = crate::compat::FxHashSet::default();
        for &input in inputs {
            let value = self
                .local_value(input)
                .ok_or("missing slice permutation argument")?;
            let id = value
                .provenance_alloc_id()
                .ok_or("missing slice permutation storage")?;
            let root = self.root_alloc(id);
            let content = self.content(root);
            let alloc = self.alloc(root);
            let element = match value.ty.kind_ref() {
                TyKind::Ref(_, slice, Mutability::Mut) => {
                    let TyKind::Slice(element) = slice.kind_ref() else {
                        return Err("slice permutation requires a slice");
                    };
                    element
                }
                TyKind::RawPtr(_, Mutability::Mut) => {
                    raw_window.as_ref().ok_or("unproved raw range")?
                }
                _ => return Err("slice permutation requires mutable storage"),
            };
            if alloc.element_ty.as_ty() != Some(*element) || !content.facts.received {
                return Err("slice permutation requires matching typed input storage");
            }
            if value.facts.dangling
                || self.allocation_is_dead(root)
                || !matches!(alloc.kind, AllocKind::Slice { .. })
                || !content.facts.init
                || content.facts.may_be_uninit()
                || content.facts.inner_uninit
            {
                return Err("slice permutation needs initialized live slices");
            }
            roots.insert(root);
        }
        for id in (0..self.path_state.mem_units.len()).map(AllocId) {
            if roots.contains(&self.root_alloc(id)) {
                let content = self.content(id);
                if !content.dropped_values.is_empty()
                    || content.facts.moved_out_owner.is_some()
                    || self.is_copied_storage(id)
                {
                    return Err("slice permutation cannot move tracked owners");
                }
            }
        }
        for root in roots {
            self.forget_memory_values(root);
        }
        Ok(())
    }

    pub(super) fn exchange_range(
        &mut self,
        left: VmValue<'tcx>,
        right: VmValue<'tcx>,
        count: Int,
    ) -> Result<(), &'static str> {
        let width = mir_utils::pointee_ty(left.ty)
            .and_then(|ty| self.known_size_of_ty(ty))
            .ok_or("mem exchange could not determine the chunk size")?;
        if mir_utils::pointee_ty(left.ty) != mir_utils::pointee_ty(right.ty) {
            return Err("mem exchange needs matching pointee types");
        }
        let zero = self.int(0);
        let bytes = &count * self.int(width);
        if self.path_implies(&count.eq(&zero)) {
            return Ok(());
        }
        if width == 0 {
            return Err("mem exchange replay needs a nonzero access width for a nonempty loop");
        }
        if self.path_state.memory_events.is_some() {
            return Err("mem exchange replay does not model individual memory events");
        }
        if !self.path_state.inline.deferred_field_writes.is_empty()
            || self
                .path_state
                .caller_frames
                .iter()
                .any(|frame| !frame.deferred_writes.is_empty())
        {
            return Err("mem exchange replay needs all prior writes to be visible");
        }

        let backing = |pointer: &VmValue<'tcx>| {
            let prov = pointer.provenance.as_ref()?;
            (!pointer.facts.dangling && !self.allocation_is_dead(prov.alloc_id))
                .then(|| self.storage_location(prov.alloc_id, &prov.offset))
        };
        let ((a, a_offset), (b, b_offset)) = backing(&left)
            .zip(backing(&right))
            .ok_or("mem exchange could not identify both live backing allocations")?;
        let a_alloc = self.alloc(a);
        let b_alloc = self.alloc(b);
        if a_alloc.known_extent().is_none() || b_alloc.known_extent().is_none() {
            return Err("mem exchange needs known backing extents");
        }
        let a_start = &a_alloc.base + &a_offset;
        let b_start = &b_alloc.base + &b_offset;
        let a_end = &a_start + &bytes;
        let b_end = &b_start + &bytes;
        let covers_view = |pointer: &VmValue<'tcx>| {
            let provenance = pointer
                .provenance
                .as_ref()
                .expect("mem exchange pointer provenance");
            let view = self.alloc(provenance.alloc_id);
            Bool::and(&[
                provenance.offset.ge(&zero),
                (&provenance.offset + &bytes).le(&view.size),
            ])
        };
        let solver = z3::Solver::new();
        self.assert_all(&solver);
        let within = Bool::and(&[
            bytes.ge(&zero),
            a_offset.ge(&zero),
            b_offset.ge(&zero),
            (&a_offset + &bytes).le(&a_alloc.size),
            (&b_offset + &bytes).le(&b_alloc.size),
            a_start.eq(&left.z3_term),
            b_start.eq(&right.z3_term),
            covers_view(&left),
            covers_view(&right),
        ]);
        let disjoint = Bool::or(&[bytes.eq(&zero), a_end.le(&b_start), b_end.le(&a_start)]);
        solver.push();
        solver.assert(Bool::and(&[within, disjoint]).not());
        if crate::solver::check(&solver) != z3::SatResult::Unsat {
            return Err("mem exchange could not prove that both chunk ranges fit and are disjoint");
        }
        solver.pop(1).expect("mem exchange solver scope was pushed");
        if [left, right].iter().any(|pointer| {
            self.permits_write(pointer, Some(&count), self.current_def_id()) != Some(true)
        }) {
            return Err("mem exchange could not prove that both chunk ranges are writable");
        }

        // The typed layer describes whole values and prefixes. Transfer the
        // complete stored contents together, including pointer-valued entries.
        // Partial writes and independently stored view data need an address-aware representation.
        if a == b
            || a_alloc.element_ty.as_ty().is_none()
            || a_alloc.element_ty.as_ty() != b_alloc.element_ty.as_ty()
            || !matches!(a_alloc.kind, AllocKind::Slice { .. })
            || !matches!(b_alloc.kind, AllocKind::Slice { .. })
        {
            return Err("mem exchange replay needs separate slices with the same stored type");
        }
        let views: Vec<_> = (0..self.path_state.mem_units.len())
            .map(AllocId)
            .filter(|&id| id != a && id != b && [a, b].contains(&self.root_alloc(id)))
            .collect();
        if views.iter().any(|&id| {
            let content = self.content(id);
            !content.values.is_empty()
                || !content.indexed_elements.is_empty()
                || content.byte_array.is_some()
                || content.facts.moved_out_owner.is_some()
        }) || [a, b]
            .iter()
            .chain(&views)
            .any(|&id| !self.content(id).dropped_values.is_empty() || self.is_copied_storage(id))
        {
            return Err("mem exchange replay cannot relocate independently stored view data");
        }
        let proves = |condition: Bool| {
            solver.push();
            solver.assert(condition.not());
            let proved = crate::solver::check(&solver) == z3::SatResult::Unsat;
            solver.pop(1).expect("mem exchange solver scope was pushed");
            proved
        };
        let pending = self.path_state.inline.pending_exchange.clone();
        let roots = if let Some(pending) = &pending {
            if pending.roots != [a, b] && pending.roots != [b, a] {
                return Err("mem exchange continuation uses different backing allocations");
            }
            pending.roots
        } else {
            [a, b]
        };
        let start = pending.as_ref().map_or(&zero, |pending| &pending.end);
        if !proves(Bool::and(&[a_offset.eq(start), b_offset.eq(start)])) {
            return Err("mem exchange continuation must start where the previous exchange ended");
        }
        let end = (start + &bytes).simplify();
        let complete = proves(Bool::and(&[end.eq(&a_alloc.size), end.eq(&b_alloc.size)]));
        if !complete {
            let owner_depth = if let Some(pending) = &pending {
                pending.owner_depth
            } else {
                self.path_state
                    .caller_frames
                    .len()
                    .checked_sub(1)
                    .filter(|depth| *depth != 0)
                    .ok_or("mem exchange partial exchange needs an enclosing inlined caller")?
            };
            let disjoint_backing = Bool::or(&[
                (&a_alloc.base + &a_alloc.size).le(&b_alloc.base),
                (&b_alloc.base + &b_alloc.size).le(&a_alloc.base),
                a_alloc.size.eq(&zero),
            ]);
            if !proves(Bool::and(&[
                a_alloc.size.eq(&b_alloc.size),
                disjoint_backing,
            ])) || self
                .path_state
                .current_frame
                .local_alloc
                .values()
                .chain(
                    self.path_state
                        .caller_frames
                        .iter()
                        .flat_map(|saved| saved.frame.local_alloc.values()),
                )
                .any(|id| roots.contains(&self.root_alloc(*id)))
            {
                return Err(
                    "mem exchange partial exchange needs two disjoint, equal-sized slice referents",
                );
            }
            let snapshots = pending.map_or_else(
                || {
                    Rc::new([
                        self.content(roots[0]).clone(),
                        self.content(roots[1]).clone(),
                    ])
                },
                |pending| pending.snapshots,
            );
            for id in roots {
                self.forget_loop_buffer(id);
            }
            self.path_state.inline.pending_exchange = Some(PendingExchange {
                roots,
                snapshots,
                end,
                owner_depth,
            });
            return Ok(());
        }
        let [a, b] = roots;
        let [a_contents, b_contents] = if let Some(pending) = pending {
            self.path_state.inline.pending_exchange = None;
            Rc::unwrap_or_clone(pending.snapshots)
        } else {
            [
                std::mem::take(self.content_mut(a)),
                std::mem::take(self.content_mut(b)),
            ]
        };
        self.restore_exchanged_contents([a, b], [a_contents, b_contents]);
        Ok(())
    }

    /// A branch that skips the last chunk can establish full coverage only
    /// when its condition has been replayed, even with no later exchange.
    pub(super) fn finish_pending_exchange(&mut self, depth: usize) -> Result<(), &'static str> {
        let Some(pending) = self.path_state.inline.pending_exchange.as_ref() else {
            return Ok(());
        };
        if !self.path_state.inline.deferred_field_writes.is_empty() {
            return Err("mem exchange continuation has unmodeled writes at return");
        }
        if pending.owner_depth != depth {
            return Ok(());
        }
        let [a, b] = pending.roots;
        if self.allocation_is_dead(a)
            || self.allocation_is_dead(b)
            || !self.path_implies(&Bool::and(&[
                pending.end.eq(&self.alloc(a).size),
                pending.end.eq(&self.alloc(b).size),
            ]))
        {
            return Err("mem exchange continuation did not complete the exchange before return");
        }
        let pending = self
            .path_state
            .inline
            .pending_exchange
            .take()
            .expect("matching pending exchange");
        self.restore_exchanged_contents(pending.roots, Rc::unwrap_or_clone(pending.snapshots));
        Ok(())
    }

    fn restore_exchanged_contents(
        &mut self,
        [a, b]: [AllocId; 2],
        [a_contents, b_contents]: [MemoryContent<'tcx>; 2],
    ) {
        *self.content_mut(a) = b_contents;
        *self.content_mut(b) = a_contents;
        for (id, donor) in [(a, b), (b, a)] {
            let delta = &self.alloc(id).base - &self.alloc(donor).base;
            let content = self.content_mut(id);
            content.typed_facts = std::mem::take(&mut content.typed_facts)
                .into_iter()
                .map(|(address, ty)| (address + &delta, ty))
                .collect();
            content.facts.utf8_trusted.clear();
        }
        for view in (0..self.path_state.mem_units.len()).map(AllocId) {
            if view != a && view != b && [a, b].contains(&self.root_alloc(view)) {
                *self.content_mut(view) = MemoryContent::default();
            }
        }
    }

    /// Inspect full MIR so a backward slice cannot hide an intervening write.
    pub(super) fn preserves_pending_exchange(
        &self,
        body: &Body<'tcx>,
        block: BasicBlock,
        inlined_call: bool,
    ) -> bool {
        let data = &body.basic_blocks[block];
        if data.is_cleanup {
            return false;
        }
        for (statement_index, statement) in data.statements.iter().enumerate() {
            let location = Location {
                block,
                statement_index,
            };
            let mut visit = IndirectAccess(false);
            match &statement.kind {
                StatementKind::Assign(assign) if assign.0.as_local().is_some() => {
                    if let Rvalue::Ref(_, _, place) | Rvalue::RawPtr(_, place) = &assign.1 {
                        if !place.projection.is_empty()
                            && !matches!(&place.projection[..], [ProjectionElem::Deref])
                        {
                            return false;
                        }
                    } else {
                        visit.visit_rvalue(&assign.1, location);
                    }
                }
                StatementKind::Intrinsic(intrinsic)
                    if matches!(&**intrinsic, NonDivergingIntrinsic::Assume(_)) =>
                {
                    visit.visit_statement(statement, location);
                }
                StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::Nop => {}
                _ => return false,
            }
            if visit.0 {
                return false;
            }
        }
        let term = data.rapx_terminator();
        match &term.kind {
            TerminatorKind::Goto { .. }
            | TerminatorKind::SwitchInt { .. }
            | TerminatorKind::Assert { .. }
            | TerminatorKind::Return
            | TerminatorKind::Unreachable => {}
            TerminatorKind::Call {
                func, destination, ..
            } if destination.as_local().is_some()
                && (inlined_call
                    || func.const_fn_def().is_some_and(|(callee, _)| {
                        use crate::def_ids::intrinsic_api::{Intrinsic::*, identify};
                        matches!(
                            identify(self.tcx, Some(callee)),
                            Some(Offset | ArithOffset | SizeOf | AlignOf | TransmuteUnchecked)
                        )
                    })) => {}
            _ => return false,
        }
        let mut visit = IndirectAccess(false);
        visit.visit_terminator(
            term,
            Location {
                block,
                statement_index: data.statements.len(),
            },
        );
        !visit.0
    }

    /// Replay a call that exchanges two chunks. An exchange starts here if the
    /// chunks are parts of stored values, which one chunk alone can break.
    pub(super) fn replay_exchange_leaf(&mut self) -> Result<(), &'static str> {
        let body = self.frame_body();
        if body.arg_count != 2 || !is_byte_exchange_body(body) {
            return Ok(());
        }
        let tcx = self.tcx;
        let chunk_type = |local: Local| match body.local_decls[local].ty.kind_ref() {
            TyKind::Ref(_, inner, Mutability::Mut)
                if *inner == tcx.types.u8
                    || crate::contract::loop_annotations::local_init_array(*inner)
                        .is_some_and(|(element, _)| element == tcx.types.u8) =>
            {
                Some(*inner)
            }
            _ => None,
        };
        let [left, right] = [Local::from_usize(1), Local::from_usize(2)];
        if chunk_type(left).is_none() || chunk_type(left) != chunk_type(right) {
            return Ok(());
        }
        let continues = self.path_state.inline.pending_exchange.is_some();
        let chunks = self
            .local_value(left)
            .cloned()
            .zip(self.local_value(right).cloned());
        let replayed = match chunks {
            Some((left, right))
                if !continues && self.keeps_valid(&left) && self.keeps_valid(&right) =>
            {
                return Ok(());
            }
            Some((left, right)) => self.exchange_range(left, right, self.int(1)),
            None => Err("mem exchange continuation needs both chunk references"),
        };
        // Without an earlier chunk, the writes of the call can still be replayed.
        if replayed.is_err() && !continues {
            return Ok(());
        }
        replayed?;
        self.path_state.inline.exchange_leaf_depth = Some(self.path_state.caller_frames.len());
        self.set_local(RETURN_PLACE, VmValue::new(self.int(0), self.tcx.types.unit));
        Ok(())
    }
}

struct IndirectAccess(bool);

impl<'tcx> Visitor<'tcx> for IndirectAccess {
    fn visit_place(
        &mut self,
        place: &Place<'tcx>,
        _: rustc_middle::mir::visit::PlaceContext,
        _: Location,
    ) {
        self.0 |= place
            .projection
            .iter()
            .any(|projection| matches!(projection, ProjectionElem::Deref));
    }
}

fn is_byte_exchange_body(body: &Body<'_>) -> bool {
    transfer_chunks(body, [0, 1]) == Some([1, 0])
}

/// Replay a straight-line leaf over opaque chunk values in MIR order.
/// A read after a write sees the new value, even through a temporary.
pub(crate) fn transfer_chunks<T: Clone>(body: &Body<'_>, inputs: [T; 2]) -> Option<[T; 2]> {
    if body.arg_count != 2 || body.basic_blocks.len() != 1 {
        return None;
    }
    let [left, right] = [Local::from_usize(1), Local::from_usize(2)];
    let data = &body.basic_blocks[START_BLOCK];
    if !body.local_decls[RETURN_PLACE].ty.is_unit()
        || !matches!(data.rapx_terminator().kind, TerminatorKind::Return)
    {
        return None;
    }
    let [a, b] = inputs;
    let mut chunks = [(left, a), (right, b)];
    let mut values = FxHashMap::<Local, T>::default();
    for statement in &data.statements {
        let StatementKind::Assign(assign) = &statement.kind else {
            match statement.kind {
                StatementKind::StorageLive(local) | StatementKind::StorageDead(local)
                    if local.as_usize() > body.arg_count =>
                {
                    values.remove(&local);
                }
                StatementKind::Nop => {}
                _ => return None,
            }
            continue;
        };
        let Rvalue::Use(op, ..) = &assign.1 else {
            return None;
        };
        if assign.0.as_local() == Some(RETURN_PLACE)
            && matches!(op, Operand::Constant(value) if value.const_.ty().is_unit())
        {
            continue;
        }
        let source = op.place()?;
        let value = match &source.projection[..] {
            [] => values.get(&source.local)?.clone(),
            [ProjectionElem::Deref] => chunks
                .iter()
                .find(|(arg, _)| *arg == source.local)?
                .1
                .clone(),
            _ => return None,
        };
        match &assign.0.projection[..] {
            [] if assign.0.local.as_usize() > body.arg_count => {
                values.insert(assign.0.local, value);
            }
            [ProjectionElem::Deref] => {
                chunks.iter_mut().find(|(arg, _)| *arg == assign.0.local)?.1 = value;
            }
            _ => return None,
        }
    }
    Some(chunks.map(|(_, value)| value))
}
