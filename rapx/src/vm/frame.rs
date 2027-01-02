//! Current and saved MIR frames, with inline-call scratch state.

use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{Body, Local},
    ty::{Ty, TyKind},
};
use z3::ast::Int;

use super::{
    VmExecutor,
    state::{ARRAY_INDEX_MAX, AllocId},
    value::VmValue,
};
use crate::compat::FxHashMap;
use crate::def_ids::type_ids;

/// Scratch state shared by recursive inlining and path replay.
/// Recursive inlining saves caller bindings on the Rust call stack; path replay
/// saves them with the caller frame in [`SavedCallerFrame`].
///
/// # Deferring `&mut` writes across the inline frame
///
/// While the callee runs, the caller's `local_alloc` (the name → allocation
/// binding) is parked in the saved [`FrameState`], so a write through a `&mut`
/// argument cannot resolve the caller referent local by address and land in its
/// field values immediately.  `arg_referents` pre-resolves (before `enter_frame`)
/// which caller local each `&mut` argument points at, and `deferred_field_writes`
/// collects the writes to replay once the caller is restored:
///
/// ```text
/// struct Foo { field: i32 }
/// fn bar(foo: &mut Foo) { foo.field = 1; }   // inlined callee
/// fn main() {
///     let mut x = Foo { field: 0 };
///     bar(&mut x);                            // inline `bar`
/// }
/// ```
///
/// 1. Enter `bar`: `enter_frame` parks `main`'s local_alloc; `arg_referents[0] = x`.
/// 2. Run `bar`: `foo.field = 1` (`(*foo).field`) can no longer resolve `x` by
///    address (the caller's address map is gone), so it pushes `(x, [0], 1)`.
/// 3. Exit `bar`: `restore_frame` brings `main`'s local_alloc back, then the deferred
///    write is replayed, giving `x.field == 1`.
#[derive(Default, Clone)]
pub(crate) struct InlineCtx<'tcx> {
    /// Unobserved prefix exchanged by the current inlined caller.
    pub(super) pending_exchange: Option<super::range_exchange::PendingExchange<'tcx>>,
    /// Depth of a structurally proved exchange leaf already replayed as one effect.
    pub(super) exchange_leaf_depth: Option<usize>,
    /// Recursive inlining depth, checked against the active call budget.
    pub inline_depth: usize,
    /// Extra depth certified for an acyclic call graph.
    pub extra_inline_depth: usize,
    /// The inlined callee has a generic-dependent constant call operand and an unresolved type argument.
    pub symbolic_generic_const_inline: bool,
    /// Whether a truncated inline stopped this path's MIR replay.
    pub inline_truncated: bool,
    /// Caller referent local for each inlined callee argument.
    pub arg_referents: Vec<Option<Local>>,
    /// Exact field projection borrowed from each caller referent.
    pub arg_referent_fields: Vec<Option<Vec<usize>>>,
    /// `(caller local, field path, value)` writes replayed after frame restoration.
    pub deferred_field_writes: Vec<(Local, Vec<usize>, VmValue<'tcx>)>,
    /// Alternatives of this state at the same program point, produced by inline
    /// branches, failed reallocations, and assumed disjunctions.
    pending_states: Vec<Box<VmExecutor<'tcx>>>,
}

/// Instantiated MIR and the function whose generic parameters remain in it.
#[derive(Clone, Copy, Debug)]
pub(crate) struct InstantiatedBody<'tcx> {
    pub(crate) body: &'tcx Body<'tcx>,
    pub(crate) typing_owner: DefId,
}

/// The frame-scoped subset of [`VmExecutor`]: the name → allocation binding keyed
/// by MIR `Local`, which the callee reuses, so it must be swapped out for the
/// duration of an inlined callee and swapped back afterwards.
///
/// # Agent Rules
/// Do not add new fields without human approval.
#[derive(Clone)]
pub(crate) struct FrameState<'tcx> {
    /// Function executed by this frame.
    pub(crate) current_def_id: DefId,
    /// Optimized MIR with this frame's selected generic arguments substituted, if available.
    pub(crate) instantiated_body: Option<InstantiatedBody<'tcx>>,
    /// Stack allocation backing each MIR local and its field values.
    pub(crate) local_alloc: FxHashMap<Local, AllocId>,
}

impl FrameState<'_> {
    pub(crate) fn typing_owner(&self) -> DefId {
        self.instantiated_body
            .map_or(self.current_def_id, |body| body.typing_owner)
    }
}

/// Caller state parked during inline execution or path replay.
#[derive(Clone)]
pub(crate) struct SavedCallerFrame<'tcx> {
    /// Caller MIR frame restored when the inlined callee returns.
    pub(crate) frame: FrameState<'tcx>,
    /// Caller arguments used to bind trait-method `ensures` after inlining.
    pub(crate) postcondition_args: Vec<crate::contract::place::CallArgBinding>,
    /// Caller frame's argument referents restored on return.
    pub(crate) arg_referents: Vec<Option<Local>>,
    pub(crate) arg_referent_fields: Vec<Option<Vec<usize>>>,
    /// Caller frame's pending field writes restored on return.
    pub(crate) deferred_writes: Vec<(Local, Vec<usize>, VmValue<'tcx>)>,
}

impl<'tcx> VmExecutor<'tcx> {
    /// Detach siblings before continuing one path or cloning it for a fork.
    pub(super) fn take_alternatives(&mut self) -> Vec<Box<Self>> {
        std::mem::take(&mut self.path_state.inline.pending_states)
    }

    /// A fork inherits only the current state, never its siblings.
    pub(super) fn fork_current(&mut self) -> Self {
        let pending = self.take_alternatives();
        let branch = self.clone();
        self.path_state.inline.pending_states = pending;
        branch
    }

    /// Keep alternatives flat, even when a branch itself forked during execution.
    pub(super) fn add_alternative(&mut self, mut branch: Box<Self>) {
        let nested = branch.take_alternatives();
        let pending = &mut self.path_state.inline.pending_states;
        pending.push(branch);
        pending.extend(nested);
    }

    pub(crate) fn current_def_id(&self) -> DefId {
        self.path_state.current_frame.current_def_id
    }

    /// The type that an associated type stands for, if this frame knows it.
    pub(crate) fn resolve_alias(&self, ty: Ty<'tcx>) -> Ty<'tcx> {
        if !matches!(ty.kind(), TyKind::Alias(..)) {
            return ty;
        }
        self.tcx
            .try_normalize_erasing_regions(
                crate::compat::typing_env_post_analysis(
                    self.tcx,
                    self.path_state.current_frame.typing_owner(),
                ),
                rustc_type_ir::Unnormalized::dummy(ty),
            )
            .unwrap_or(ty)
    }

    pub(crate) fn local_alloc_id(&self, local: Local) -> Option<AllocId> {
        self.path_state
            .current_frame
            .local_alloc
            .get(&local)
            .copied()
    }

    pub(crate) fn local_allocations(&self) -> impl Iterator<Item = (Local, AllocId)> + '_ {
        self.path_state
            .current_frame
            .local_alloc
            .iter()
            .map(|(&local, &id)| (local, id))
    }

    /// MIR for the current frame, preferring its selected generic instantiation.
    pub(crate) fn frame_body(&self) -> &'tcx Body<'tcx> {
        self.body_for(self.path_state.current_frame.current_def_id)
    }

    pub(crate) fn body_for(&self, def_id: DefId) -> &'tcx Body<'tcx> {
        if def_id == self.path_state.current_frame.current_def_id
            && let Some(body) = self.path_state.current_frame.instantiated_body
        {
            body.body
        } else if def_id == self.target_def_id
            && let Some(body) = &self.instantiated_target_body
        {
            body
        } else {
            self.tcx.optimized_mir(def_id)
        }
    }

    /// MIR for the verification target, preferring its selected generic instantiation.
    pub(crate) fn target_body(&self) -> &rustc_middle::mir::Body<'tcx> {
        self.instantiated_target_body
            .unwrap_or_else(|| self.tcx.optimized_mir(self.target_def_id))
    }

    /// Capture the frame-scoped state before switching to an inlined callee.
    ///
    /// Both path replay and recursive inlining swap the function identity,
    /// instantiated body, and local allocation bindings together.
    pub(crate) fn enter_frame(
        &mut self,
        callee: DefId,
        body: Option<InstantiatedBody<'tcx>>,
    ) -> FrameState<'tcx> {
        std::mem::replace(
            &mut self.path_state.current_frame,
            FrameState {
                current_def_id: callee,
                instantiated_body: body,
                local_alloc: FxHashMap::default(),
            },
        )
    }

    pub(super) fn enter_call(
        &mut self,
        callee: DefId,
        body: Option<InstantiatedBody<'tcx>>,
        referents: Vec<Option<Local>>,
        projections: Vec<Option<Vec<usize>>>,
    ) -> SavedCallerFrame<'tcx> {
        let frame = self.enter_frame(callee, body);
        let inline = &mut self.path_state.inline;
        SavedCallerFrame {
            frame,
            postcondition_args: Vec::new(),
            arg_referents: std::mem::replace(&mut inline.arg_referents, referents),
            arg_referent_fields: std::mem::replace(&mut inline.arg_referent_fields, projections),
            deferred_writes: std::mem::take(&mut inline.deferred_field_writes),
        }
    }

    fn restore_caller(
        &mut self,
        saved: Option<SavedCallerFrame<'tcx>>,
    ) -> Option<Vec<crate::contract::place::CallArgBinding>> {
        let inline = &mut self.path_state.inline;
        if let Some(saved) = saved {
            // End the callee's stack storage, leaving pointer referents untouched.
            for id in self.path_state.current_frame.local_alloc.values() {
                self.path_state.mem_units[id.0].allocation.dead = true;
            }
            self.path_state.current_frame = saved.frame;
            inline.arg_referents = saved.arg_referents;
            inline.arg_referent_fields = saved.arg_referent_fields;
            inline.deferred_field_writes = saved.deferred_writes;
            Some(saved.postcondition_args)
        } else {
            inline.arg_referents.clear();
            inline.arg_referent_fields.clear();
            None
        }
    }

    /// Capture the result before switching frames. Replay writes in the caller
    /// before assigning the destination, which may alias a modified argument.
    pub(super) fn leave_call(
        &mut self,
        saved: Option<SavedCallerFrame<'tcx>>,
        dest: Local,
        on_return: impl FnOnce(&mut Self),
    ) -> Option<Vec<crate::contract::place::CallArgBinding>> {
        // Truncated calls have no return value or completed write-back.
        if self.inline_truncated() {
            return self.restore_caller(saved);
        }
        self.recover_leaked_owner_shares(self.current_def_id());
        let result = rustc_middle::mir::RETURN_PLACE;
        let ret = self.local_value(result).cloned();
        let payload = self.initialized_payload_ty(result);
        let inner_uninit = self
            .local_alloc_id(result)
            .is_some_and(|id| self.content(id).facts.inner_uninit);
        let fields: Vec<_> = self
            .field_paths(result)
            .into_iter()
            .filter_map(|path| self.field_value(result, &path).cloned().map(|v| (path, v)))
            .collect();
        let writes = std::mem::take(&mut self.path_state.inline.deferred_field_writes);
        let args = self.restore_caller(saved);
        self.replay_deferred_writes(writes);
        if let Some(mut value) = ret {
            value.ty = self.frame_body().local_decls[dest].ty;
            self.set_local(dest, value);
            on_return(self);
            if let Some(id) = self.local_alloc_id(dest) {
                let facts = &mut self.content_mut(id).facts;
                if inner_uninit {
                    facts.inner_uninit = true;
                } else if payload.is_some() {
                    facts.written_pointee_ty = payload;
                }
                facts.init = true;
            }
        }
        for (path, value) in fields {
            self.set_field_value(dest, path, value);
        }
        self.materialize_slice_ref_return(dest);
        args
    }

    /// Only transfer evidence for the actual payload type of a live slot.
    pub(crate) fn initialized_payload_ty(&self, local: Local) -> Option<Ty<'tcx>> {
        let id = self.local_alloc_id(local)?;
        let facts = &self.content(id).facts;
        let written = facts.written_pointee_ty?;
        if self.allocation_is_dead(id) || facts.inner_uninit || facts.may_be_uninit() {
            return None;
        }
        let layout = self.maybe_uninit_layout(self.frame_body().local_decls[local].ty)?;
        (layout.inner == written).then_some(written)
    }

    /// Look up the whole value bound to a MIR local (its `path == []` slot in
    /// the allocation backing the local).
    pub(crate) fn local_value(&self, local: Local) -> Option<&VmValue<'tcx>> {
        let alloc_id = *self.path_state.current_frame.local_alloc.get(&local)?;
        let view_ty = self.frame_body().local_decls[local].ty;
        self.load_value(alloc_id, view_ty, &[])
    }

    /// Resolve a local at the checkpoint even when replay stops inside a callee.
    pub(crate) fn local_in_function(&self, owner: DefId, local: Local) -> Option<&VmValue<'tcx>> {
        if self.current_def_id() == owner {
            return self.local_value(local);
        }
        let caller = self
            .path_state
            .caller_frames
            .iter()
            .rev()
            .find(|saved| saved.frame.current_def_id == owner)?;
        self.frame_local_value(&caller.frame, local)
    }

    /// Bind a whole value to a MIR local (store it at `path == []` in the
    /// allocation backing the local, allocating that stack slot on demand).
    pub(crate) fn set_local(&mut self, local: Local, value: VmValue<'tcx>) {
        self.ensure_local_allocation(local);
        let alloc_id = self.path_state.current_frame.local_alloc[&local];
        let view_ty = self.frame_body().local_decls[local].ty;
        let content = self.content_mut(alloc_id);
        content.facts.invalidated.clear();
        content.dropped_values.clear();
        // A scalar store at offset zero may only cover the first array element.
        if view_ty == value.ty && view_ty.is_primitive() {
            content.facts.init = value.facts.init;
        }
        if matches!(view_ty.kind(), TyKind::Adt(def, _)
            if type_ids::is_maybe_uninit_type(def.did()))
        {
            self.clear_write_evidence(alloc_id);
            self.content_mut(alloc_id).facts.inner_uninit = false;
        }
        self.store_value(alloc_id, view_ty, vec![], value);
    }

    pub(crate) fn invalidate_indexed_array(&mut self, local: Local) {
        let view_ty = self.frame_body().local_decls[local].ty;
        if matches!(view_ty.kind(), TyKind::Array(..))
            && let Some(&alloc_id) = self.path_state.current_frame.local_alloc.get(&local)
        {
            let content = self.content_mut(alloc_id);
            content.indexed_elements.clear();
            content
                .values
                .retain(|(ty, path), _| *ty != view_ty || path.is_empty());
        }
    }

    /// Get the symbolic address of a MIR local (its stack allocation's base).
    pub(crate) fn local_address(&mut self, local: Local) -> Int {
        self.ensure_local_allocation(local);
        let id = self.path_state.current_frame.local_alloc[&local];
        self.path_state.mem_units[id.0].allocation.base.clone()
    }

    /// Get the value of a specific field within an aggregate local.
    ///
    /// Field values live in the allocation backing the local (the
    /// memory-contents layer (`MemoryContent::values`), keyed by the local's declared
    /// type as the view type.  Returns `None` if the local has no allocation
    /// (the field was never materialized).
    pub(crate) fn field_value(&self, local: Local, path: &[usize]) -> Option<&VmValue<'tcx>> {
        let alloc_id = *self.path_state.current_frame.local_alloc.get(&local)?;
        let view_ty = self.frame_body().local_decls[local].ty;
        self.load_value(alloc_id, view_ty, path).or_else(|| {
            // Match only materialized repeats. Preserve the previous priority:
            // an exact outer index beats a wildcard regardless of inner indices.
            self.content(alloc_id)
                .values
                .iter()
                .filter(|((ty, key), _)| {
                    *ty == view_ty
                        && key.len() == path.len()
                        && key.iter().zip(path).all(|(stored, requested)| {
                            stored == requested || *stored == ARRAY_INDEX_MAX
                        })
                })
                .min_by_key(|((_, key), _)| key)
                .map(|(_, value)| value)
        })
    }

    /// Enumerate the field paths materialized for a local: every non-empty
    /// `path` for which [`Self::field_value`] currently returns a value (the
    /// local's allocation's fields under its declared view type).  The whole
    /// value (`path == []`) is deliberately excluded — it is read via
    /// [`Self::local_value`], not as a "field", so callers iterating fields do
    /// not accidentally treat the whole value as a field projection.
    pub(crate) fn field_paths(&self, local: Local) -> Vec<Vec<usize>> {
        let Some(&alloc_id) = self.path_state.current_frame.local_alloc.get(&local) else {
            return Vec::new();
        };
        let view_ty = self.frame_body().local_decls[local].ty;
        self.path_state.mem_units[alloc_id.0]
            .content
            .values
            .keys()
            .filter(|(t, p)| *t == view_ty && !p.is_empty())
            .map(|(_, p)| p.clone())
            .collect()
    }

    /// The declared type of `local` in `frame`'s body.
    pub(crate) fn frame_local_ty(&self, frame: &FrameState<'tcx>, local: Local) -> Ty<'tcx> {
        let body = frame
            .instantiated_body
            .map(|body| body.body)
            .or_else(|| {
                (frame.current_def_id == self.target_def_id)
                    .then_some(self.instantiated_target_body)
                    .flatten()
            })
            .unwrap_or_else(|| self.tcx.optimized_mir(frame.current_def_id));
        body.local_decls[local].ty
    }

    /// Enumerate the field paths materialized for `local` in a saved caller
    /// `frame`. Field values live in the path-scoped `MemoryContent::values`, so they
    /// are read via `frame`'s `local_alloc` and declared type.
    pub(crate) fn frame_field_paths(
        &self,
        frame: &FrameState<'tcx>,
        local: Local,
    ) -> Vec<Vec<usize>> {
        let Some(&alloc_id) = frame.local_alloc.get(&local) else {
            return Vec::new();
        };
        let view_ty = self.frame_local_ty(frame, local);
        self.path_state.mem_units[alloc_id.0]
            .content
            .values
            .keys()
            .filter(|(t, p)| *t == view_ty && !p.is_empty())
            .map(|(_, p)| p.clone())
            .collect()
    }

    /// Read a field of `local` in a saved caller `frame`.
    pub(crate) fn frame_field_value(
        &self,
        frame: &FrameState<'tcx>,
        local: Local,
        path: &[usize],
    ) -> Option<&VmValue<'tcx>> {
        let alloc_id = *frame.local_alloc.get(&local)?;
        let view_ty = self.frame_local_ty(frame, local);
        self.load_value(alloc_id, view_ty, path)
    }

    /// Read the whole value of `local` in a saved caller `frame` (its
    /// `path == []` slot). The value lives in the path-scoped `MemoryContent::values`,
    /// while the name → allocation binding lives in the saved `frame`.
    pub(crate) fn frame_local_value(
        &self,
        frame: &FrameState<'tcx>,
        local: Local,
    ) -> Option<&VmValue<'tcx>> {
        let alloc_id = *frame.local_alloc.get(&local)?;
        let view_ty = self.frame_local_ty(frame, local);
        self.load_value(alloc_id, view_ty, &[])
    }

    /// Enumerate `(local, whole value)` for every local with a materialized
    /// whole value (its `path == []` slot). This is the whole-value counterpart
    /// to [`Self::field_paths`], used where code used to iterate `locals`.
    pub(crate) fn all_local_values(&self) -> Vec<(Local, &VmValue<'tcx>)> {
        self.path_state
            .current_frame
            .local_alloc
            .keys()
            .copied()
            .filter_map(|local| self.local_value(local).map(|value| (local, value)))
            .collect()
    }

    /// The field carrying an owned value's heap pointer (`Box`/`Vec`/`String`'s
    /// owning pointer field), located generically via
    /// [`Self::container_ptr_field`] (e.g. `Box` → `[0, 0]`, `Vec` → `[0, 0, 0]`).
    /// Falls back to a unique materialized field with heap provenance for
    /// owners whose deep `NonNull` leaf was not explicitly materialized (e.g. a
    /// `Box` produced by `into_boxed_slice`, which only records the whole value).
    pub(crate) fn owner_ptr_field(&self, local: Local) -> Option<&VmValue<'tcx>> {
        let ty = self.frame_body().local_decls[local].ty;
        let path = self.container_ptr_field(ty)?;
        self.pointer_ownership_at_path(ty, &path)?;
        if let Some(v) = self
            .field_value(local, &path)
            .filter(|v| v.provenance_alloc_id().is_some())
        {
            return Some(v);
        }
        let mut fields = self
            .field_paths(local)
            .into_iter()
            .filter_map(|path| self.field_value(local, &path))
            .filter(|value| value.provenance_alloc_id().is_some());
        let field = fields.next()?;
        fields.next().is_none().then_some(field)
    }

    /// Invalidate `local`'s owner-field provenance (mark it moved-out after a
    /// whole-place move), so a later `Owning` check does not treat it as a
    /// second owner of the heap allocation it no longer owns.
    pub(crate) fn invalidate_owner_field(&mut self, local: Local) {
        let ty = self.frame_body().local_decls[local].ty;
        let moved_owner = self
            .container_ptr_field(ty)
            .filter(|path| {
                self.pointer_ownership_at_path(ty, path)
                    .is_some_and(|(_, owning)| owning)
            })
            .and_then(|_| self.owner_ptr_field(local))
            .and_then(VmValue::provenance_alloc_id);
        for path in self.pointer_fields_for_effect(ty) {
            if self.pointer_ownership_at_path(ty, &path).is_none() {
                continue;
            }
            if let Some(mut field) = self.field_value(local, &path).cloned() {
                field.provenance = None;
                self.set_field_value(local, path, field);
            }
        }
        if let Some(owner) = moved_owner
            && let Some(slot) = self.local_alloc_id(local)
        {
            self.content_mut(slot).facts.moved_out_owner = Some(owner);
        }
    }

    /// Set the value of a specific field within an aggregate local.
    ///
    /// Ensures the local has a backing allocation, then stores into the
    /// memory-contents layer (`MemoryContent::values`) keyed by the local's declared
    /// type as the view type.
    pub(crate) fn set_field_value(&mut self, local: Local, path: Vec<usize>, value: VmValue<'tcx>) {
        let view_ty = self.frame_body().local_decls[local].ty;
        self.ensure_local_allocation(local);
        let alloc_id = self.path_state.current_frame.local_alloc[&local];
        self.store_value(alloc_id, view_ty, path, value);
    }

    /// Discard slice bounds tied to a local whose index fields are being changed.
    pub(crate) fn clear_index_bounds(&mut self, local: Local) {
        let Some(&alloc_id) = self.path_state.current_frame.local_alloc.get(&local) else {
            return;
        };
        let view_ty = self.frame_body().local_decls[local].ty;
        if let Some(whole) = self
            .content_mut(alloc_id)
            .values
            .get_mut(&(view_ty, Vec::new()))
        {
            whole.facts.index_bounds = None;
        }
    }

    pub(crate) fn write_local_path(
        &mut self,
        local: Local,
        path: Vec<usize>,
        value: VmValue<'tcx>,
    ) {
        let written_ty = value.ty;
        let written_inner = !path.is_empty()
            && value.facts.init
            && self
                .maybe_uninit_layout(self.frame_body().local_decls[local].ty)
                .is_some_and(|layout| path == layout.path && value.ty == layout.inner);
        if !path.is_empty() {
            self.clear_index_bounds(local);
        }
        if path.is_empty() {
            self.invalidate_indexed_array(local);
            self.invalidate_field_descendants(local, &[]);
            // A write deferred by an inlined callee is replayed after the callee
            // marked the storage.
            let ty = self.frame_body().local_decls[local].ty;
            let marked = self
                .local_alloc_id(local)
                .is_some_and(|id| self.content(id).facts.may_be_uninit())
                && !(value.facts.init
                    && (value.ty == ty
                        || self
                            .known_size_of_ty(value.ty)
                            .zip(self.known_size_of_ty(ty))
                            .is_some_and(|(written, storage)| written >= storage))
                    && self.accepts_write(ty, &self.int(0), value.ty, Some(&value), &self.int(1)));
            let invalidated = marked.then(|| {
                self.content(self.local_alloc_id(local).unwrap())
                    .facts
                    .invalidated
                    .clone()
            });
            self.set_local(local, value);
            if let Some(invalidated) = invalidated
                && let Some(id) = self.local_alloc_id(local)
            {
                self.content_mut(id).facts.invalidated = invalidated;
            }
        } else {
            self.invalidate_field_descendants(local, &path);
            self.set_field_value(local, path, value);
            if written_inner
                && let Some(&alloc_id) = self.path_state.current_frame.local_alloc.get(&local)
            {
                self.content_mut(alloc_id).facts.written_pointee_ty = Some(written_ty);
            }
        }
    }

    pub(crate) fn invalidate_field_descendants(&mut self, local: Local, path: &[usize]) {
        if let Some(&alloc_id) = self.path_state.current_frame.local_alloc.get(&local) {
            let view_ty = self.frame_body().local_decls[local].ty;
            self.content_mut(alloc_id)
                .values
                .retain(|(ty, stored_path), _| {
                    *ty != view_ty
                        || stored_path.len() <= path.len()
                        || !stored_path.starts_with(path)
                });
        }
    }
}
