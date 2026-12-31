//! Allocation and memory-content state used by the symbolic VM.

use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::Local,
    ty::{Region, RegionKind, Ty},
};
use z3::ast::{Array, Ast, Int};

pub(crate) use super::VmExecutor;
use super::diagnostics::ActiveMirLocation;
pub(crate) use super::{
    constraints::Constraints,
    frame::{FrameState, InlineCtx, SavedCallerFrame},
    value::{IndexBoundFact, OffsetKind, Provenance, ValueFacts, ValueSource, VmValue},
};
use crate::compat::{FxHashMap, FxHashSet};
use crate::def_ids::{
    lang_api::{self, LangItem},
    other_api, type_ids,
};
use crate::util::mir_utils;

/// Reserved field-path index for array repeats, not a valid element bound.
pub(crate) const ARRAY_INDEX_MAX: usize = usize::MAX;

/// Unique identifier for a VM allocation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct AllocId(pub usize);

/// Memory operations observed while executing a MIR path.
#[derive(Clone, Copy, Debug)]
pub(crate) enum MemoryEventKind {
    Drop,
    Use,
    UseAfterDrop {
        drop: ActiveMirLocation,
        local: usize,
    },
}

#[derive(Clone, Copy)]
pub(crate) struct DroppedValue {
    pub(crate) end: u64,
    pub(crate) site: ActiveMirLocation,
    pub(crate) local: usize,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct MemoryEvent {
    /// Allocation accessed by this event.
    pub alloc_id: AllocId,
    /// Whether this event drops or uses the allocation.
    pub kind: MemoryEventKind,
    /// Whether the allocation was already dead when this operation occurred.
    pub was_dead: bool,
    /// MIR item that caused the access, when known.
    pub site: Option<ActiveMirLocation>,
    /// MIR local used for the access.
    pub local: usize,
}

/// Allocation category and optional element count.
#[derive(Clone, Debug)]
pub(crate) enum AllocKind {
    /// A modeled object, such as a struct, scalar, or heap pointee.
    Object,
    /// Externally supplied storage with an optional element count.
    External { len: Option<Int>, size_known: bool },
    /// A slice/array buffer with a known element count.
    Slice { len: Int },
    /// Storage returned by a modeled allocation or reallocation call.
    Allocator { len: Option<Int> },
}

/// The element type of an allocation's contents, either a concrete [`Ty`] or
/// symbolic (`Generic`).
///
/// `Typed` carries a concrete `Ty` — the element type of a slice, the object
/// type of a `Box<T>`/struct, or `u8` for a raw byte buffer — while `Generic`
/// marks a symbolic element type whose concrete `Ty` cannot be determined
/// (e.g. `from_raw_parts::<T>`; its `size` uses the shared symbolic `sizeof_T`
/// and its length must be materialized via `set_slice_len`).
#[derive(Clone, Debug)]
pub(crate) enum ElementTy<'tcx> {
    Typed(Ty<'tcx>),
    Generic,
}

impl<'tcx> ElementTy<'tcx> {
    /// The concrete type, if known.
    pub(crate) fn as_ty(&self) -> Option<Ty<'tcx>> {
        match self {
            ElementTy::Typed(t) => Some(*t),
            ElementTy::Generic => None,
        }
    }
}

impl<'tcx> From<Option<Ty<'tcx>>> for ElementTy<'tcx> {
    fn from(o: Option<Ty<'tcx>>) -> Self {
        match o {
            Some(t) => ElementTy::Typed(t),
            None => ElementTy::Generic,
        }
    }
}

/// Properties shared by every pointer element in the stored contents.
#[derive(Clone, Debug, Default)]
pub(crate) struct ElementPointerFacts<'tcx> {
    /// Every element pointer points at a valid value of this type.
    pub target_ty: Option<Ty<'tcx>>,
    /// Every element pointer is aligned for this type.
    pub aligned_ty: Option<Ty<'tcx>>,
    /// Every element pointer backs at least this many values of the given type.
    pub allocated: Option<(Ty<'tcx>, Int)>,
    /// Every element pointer has trusted ownership; aliasing is checked separately.
    pub own_pointees: bool,
}

/// An object or byte-range bound recorded on an allocation.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum AllocBoundFact<'tcx> {
    /// Object bound; `len` is present only for slices and strings.
    Object {
        address: Int,
        ty: Ty<'tcx>,
        len: Option<Int>,
    },
    /// Byte range beginning at `address` with length `size`.
    Bytes { address: Int, size: Int },
}

/// Per-allocation *content* facts: whether the allocation's contents are
/// readable (initialized), whether they were asserted to be a valid C string /
/// UTF-8, and whether they were licensed for `SubsliceTransmute` re-interpretation.
/// These describe the stored bytes/values, so they live on [`MemoryContent`]
/// next to that data, rather than on [`Allocation`].
#[derive(Clone, Debug, Default)]
pub(crate) struct ContentFacts<'tcx> {
    /// The allocation formerly owned by a moved-out value in this slot.
    pub moved_out_owner: Option<AllocId>,
    /// Whether the allocation contains a readable value.
    pub init: bool,
    /// Whether some explored branch may leave this allocation uninitialized or
    /// with an invalid value of its type.
    pub may_be_uninit: bool,
    /// Whether the inner `T` is still uninitialized after `MaybeUninit::uninit`.
    pub inner_uninit: bool,
    /// Type of a complete initialized write at offset zero; cleared by invalidating writes.
    pub written_pointee_ty: Option<Ty<'tcx>>,
    /// Trusted `ValidCString` contract or invariant evidence.
    pub cstr_trusted: Vec<(Int, safety_tags::strings::CStrInput<Int>)>,
    /// Byte ranges trusted as UTF-8 by `ValidString` contracts.
    pub utf8_trusted: Vec<(Int, Int)>,
    /// Destination element type licensed by `SubsliceTransmute`; `None` grants none.
    pub subslice_transmute_to: Option<Ty<'tcx>>,
    /// Everything stored here was received by the checked function, so every
    /// value read from here is valid by its type.
    pub received: bool,
}

/// A memory allocation: a stack local, a heap object, or external storage.
///
/// The allocation is stored in a [`MemoryUnit`] at index `AllocId.0` (an
/// `AllocId` is a monotonic counter that doubles as the vector index).
#[derive(Clone, Debug)]
pub(crate) struct Allocation<'tcx> {
    /// Allocation category and optional element count.
    pub kind: AllocKind,
    /// Storage created by Box::new with a statically nonzero layout.
    pub fresh_box: bool,
    /// Symbolic base address.
    pub base: Int,
    /// Size in bytes, possibly symbolic.
    pub size: Int,
    /// Alignment in bytes, possibly symbolic for a generic type.
    pub align: Int,
    /// Element type of the stored object or slice.
    pub element_ty: ElementTy<'tcx>,
    /// Pointer term licensed by an `Owning` precondition.
    pub owning: Option<Int>,
    /// Region guaranteed by a reference parameter or contract. `None` grants no lifetime.
    pub liveness: Option<Region<'tcx>>,
    /// Object and byte-range bounds licensed by contracts.
    pub bounds: Vec<AllocBoundFact<'tcx>>,
    /// Backing storage and byte offset of a view.
    pub parent: Option<Provenance>,
    /// Whether the allocation is dead after storage ends or a drop.
    pub dead: bool,
    /// Whether an unresolved `Fn*` call may have freed this allocation.
    pub function_var_may_free: bool,
    /// A destructor may have freed this allocation.
    pub drop_may_free: bool,
}

impl<'tcx> Allocation<'tcx> {
    /// Construct a fresh allocation with all live/dead/invariant flags in
    /// their initial state.
    pub(crate) fn new(
        base: Int,
        size: Int,
        align: Int,
        element_ty: Option<Ty<'tcx>>,
        kind: AllocKind,
    ) -> Self {
        Allocation {
            fresh_box: false,
            kind,
            base,
            size,
            align,
            element_ty: element_ty.into(),
            owning: None,
            liveness: None,
            bounds: Vec::new(),
            parent: None,
            dead: false,
            function_var_may_free: false,
            drop_may_free: false,
        }
    }

    pub(crate) fn record_bound(&mut self, bound: AllocBoundFact<'tcx>) {
        if !self.bounds.contains(&bound) {
            self.bounds.push(bound);
        }
    }

    /// Storage whose nullability and validity require explicit evidence.
    pub(crate) fn is_raw_storage(&self) -> bool {
        matches!(
            self.kind,
            AllocKind::External { .. } | AllocKind::Allocator { .. }
        )
    }

    /// A symbolic length times a stride is a known extent. A fresh variable
    /// for an external pointer is not evidence of coverage.
    pub(crate) fn known_extent(&self) -> Option<&Int> {
        match self.kind {
            AllocKind::External {
                size_known: false, ..
            } => None,
            _ => Some(&self.size),
        }
    }

    pub(super) fn set_known_size(&mut self, size: Int) {
        if let AllocKind::External { size_known, .. } = &mut self.kind {
            *size_known = true;
        }
        self.size = size;
    }

    /// The slice/array element count, if this allocation is slice data.
    ///
    /// The length may be smaller than the allocation's capacity (for example,
    /// for `Vec`); `slice_len_from_value` can infer it from size when absent.
    pub(crate) fn slice_len(&self) -> Option<&Int> {
        match &self.kind {
            AllocKind::Slice { len } => Some(len),
            AllocKind::External { len, .. } | AllocKind::Allocator { len } => len.as_ref(),
            _ => None,
        }
    }

    /// Record a slice's logical length without changing its allocated size.
    pub(crate) fn set_slice_len(&mut self, len: Int) {
        match &mut self.kind {
            AllocKind::Allocator { len: slot } | AllocKind::External { len: slot, .. } => {
                *slot = Some(len);
            }
            _ => self.kind = AllocKind::Slice { len },
        }
    }
}

/// A single allocation: its shape metadata ([`Allocation`]) plus its contents
/// ([`MemoryContent`]).  Splitting the two keeps the identity/layout facts apart
/// from the mutable memory the values live in, while colocating them in one
/// unit so no parallel table can drift out of sync.  Facts live in three
/// anchored layers — lifecycle ([`Allocation`]), content ([`ContentFacts`]),
/// and value ([`ValueFacts`] on each [`VmValue`]) — see each type's doc.
#[derive(Clone)]
pub(crate) struct MemoryUnit<'tcx> {
    /// Allocation identity, layout, and lifecycle facts.
    pub(crate) allocation: Allocation<'tcx>,
    /// Bytes, typed values, and content facts stored in the allocation.
    pub(crate) content: MemoryContent<'tcx>,
}

/// The per-allocation byte and typed-value layers. Typed values use a view type
/// so fields from different casts do not collide. Unwritten bytes read as the
/// `UNINIT` sentinel.
#[derive(Default, Clone)]
pub(crate) struct MemoryContent<'tcx> {
    /// Symbolic byte array; absent until the first byte write.
    pub(crate) byte_array: Option<Array>,
    /// Concrete written byte offsets; symbolic writes update only `byte_array`.
    pub(crate) byte_written: FxHashSet<usize>,
    /// Typed values keyed by view type and field path; `[]` is the whole value.
    pub(crate) values: FxHashMap<(Ty<'tcx>, Vec<usize>), VmValue<'tcx>>,
    /// Ended values keyed by offset and type in the backing allocation.
    pub(crate) dropped_values: FxHashMap<(u64, Ty<'tcx>), DroppedValue>,
    /// `(address, type)` facts established by `Typed` contracts.
    pub(crate) typed_facts: FxHashSet<(Int, Ty<'tcx>)>,
    /// Values written at symbolic array indices.
    pub(crate) indexed_elements: Vec<(Int, VmValue<'tcx>)>,
    /// Whether indexed writes invalidate fallback reads from typed fields.
    pub(crate) indexed_elements_modified: bool,
    /// Typed prefix known to be initialized by a copy or a contract.
    pub(crate) copied_prefix: Option<(Ty<'tcx>, Int)>,
    /// Initialization and validity facts about the stored contents.
    pub(crate) facts: ContentFacts<'tcx>,
    /// Properties of every pointer element stored here.
    pub(crate) element_facts: ElementPointerFacts<'tcx>,
}

impl MemoryContent<'_> {
    pub(crate) fn clear_byte_writes(&mut self) {
        self.byte_array = None;
        self.byte_written.clear();
    }
}

/// A raw pointer's ownership share; pointer copies refer to the same entry.
#[derive(Clone)]
pub(crate) struct RawOwnerShare {
    /// Root allocation whose ownership was passed to a raw pointer.
    alloc_id: AllocId,
    /// Owner type reconstructed from this raw pointer.
    owner: DefId,
    /// Shares still available for reconstructing an owner.
    remaining_shares: usize,
}

impl<'tcx> VmExecutor<'tcx> {
    pub(crate) fn ownership_share(&self, value: &VmValue<'tcx>, owner: DefId) -> Option<usize> {
        let transfer = self
            .path_state
            .raw_owner_shares
            .get(value.facts.into_raw_id?)?;
        safety_tags::spec::PtrFrom::matching_shares(
            owner,
            value.provenance_alloc_id().map(|id| self.root_alloc(id)),
            transfer.owner,
            transfer.alloc_id,
            transfer.remaining_shares,
        )
    }

    pub(crate) fn has_available_transfer(&self, alloc_id: AllocId) -> bool {
        let root = self.root_alloc(alloc_id);
        self.path_state
            .raw_owner_shares
            .iter()
            .any(|transfer| transfer.alloc_id == root && transfer.remaining_shares > 0)
    }

    /// A live allocation base with its one outstanding raw Box transfer.
    /// A borrowed view or an interior pointer cannot carry this ownership.
    pub(crate) fn has_exclusive_box_transfer(&self, value: &VmValue<'tcx>) -> bool {
        if !(value.ty.is_raw_ptr()
            || value
                .ty
                .ty_adt_def()
                .is_some_and(|adt| type_ids::is_std_nonnull(adt.did())))
        {
            return false;
        }
        self.has_exclusive_box_share_at_base(value)
    }

    pub(crate) fn has_exclusive_box_share_at_base(&self, value: &VmValue<'tcx>) -> bool {
        let Some(owner) = lang_api::get(self.tcx, LangItem::OwnedBox) else {
            return false;
        };
        let Some(id) = value.provenance_alloc_id() else {
            return false;
        };
        let root = self.root_alloc(id);
        let alloc = self.alloc(root);
        self.ownership_share(value, owner) == Some(1)
            && !value.facts.read_only
            && !self.allocation_is_dead(id)
            && !alloc.drop_may_free
            && !alloc.function_var_may_free
            && self.path_implies(&value.z3_term.eq(&alloc.base))
            && self
                .path_state
                .raw_owner_shares
                .iter()
                .filter(|transfer| transfer.alloc_id == root && transfer.remaining_shares > 0)
                .count()
                == 1
    }

    pub(crate) fn record_raw_owner_return(&mut self, local: Local, callee: DefId) {
        let owner =
            if other_api::box_method(self.tcx, callee) == Some(other_api::BoxMethod::IntoRaw) {
                if !self.bind_raw_box_base(local) {
                    return;
                }
                lang_api::get(self.tcx, LangItem::OwnedBox)
            } else {
                crate::analysis::dataflow::shared_owner::shared_raw_owner_type(self.tcx, callee)
            };
        if let Some(owner) = owner {
            self.begin_ownership_transfer(local, owner, callee);
        }
    }

    pub(crate) fn box_leak_source(
        &self,
        callee: DefId,
        args: &[crate::compat::Spanned<rustc_middle::mir::Operand<'tcx>>],
    ) -> Option<AllocId> {
        use rustc_middle::ty::TyKind;
        if other_api::box_method(self.tcx, callee) != Some(other_api::BoxMethod::Leak) {
            return None;
        }
        let [arg] = args else { return None };
        let local = arg.node.place()?.as_local()?;
        let TyKind::Adt(adt, substs) = self.frame_body().local_decls[local].ty.kind() else {
            return None;
        };
        if !type_ids::is_std_box(adt.did())
            || !type_ids::is_global_allocator(self.tcx, substs.type_at(1))
        {
            return None;
        }
        let id = self.root_alloc(self.owner_ptr_field(local)?.provenance_alloc_id()?);
        (!self.allocation_is_dead(id) && !self.has_available_transfer(id)).then_some(id)
    }

    /// `Box::leak` releases the Box's ownership and returns its unique reference.
    /// Keep the share on the reference so a subsequent raw conversion can use it.
    pub(crate) fn record_box_leak(&mut self, local: Local, source: AllocId, callee: DefId) {
        if !self.has_available_transfer(source)
            && self.local_value(local).is_some_and(|value| {
                matches!(
                    value.ty.kind(),
                    rustc_middle::ty::TyKind::Ref(_, _, rustc_middle::ty::Mutability::Mut)
                ) && value.provenance_alloc_id() == Some(source)
            })
            && let Some(owner) = lang_api::get(self.tcx, LangItem::OwnedBox)
            && self.bind_raw_box_base(local)
        {
            self.begin_ownership_transfer(local, owner, callee);
        }
    }

    /// Box::into_raw returns the original allocation base. Even when the
    /// VM materializes a pointer field with a separate symbolic address,
    /// this operation equates it with its backing allocation.
    fn bind_raw_box_base(&mut self, local: Local) -> bool {
        let Some(value) = self.local_value(local) else {
            return false;
        };
        let Some(provenance) = &value.provenance else {
            return false;
        };
        let id = provenance.alloc_id;
        if self.root_alloc(id) != id || provenance.offset.simplify().as_u64() != Some(0) {
            return false;
        }
        let base = value.z3_term.eq(self.allocation_base(id));
        if self.path_implies(&base.not()) {
            return false;
        }
        self.push_path_constraint(base);
        true
    }

    fn begin_ownership_transfer(&mut self, local: Local, owner: DefId, callee: DefId) {
        let Some(alloc_id) = self
            .local_value(local)
            .and_then(|value| value.provenance_alloc_id())
        else {
            return;
        };
        let id = self.path_state.raw_owner_shares.len();
        self.path_state.raw_owner_shares.push(RawOwnerShare {
            alloc_id: self.root_alloc(alloc_id),
            owner,
            remaining_shares: 1,
        });
        if let Some(mut value) = self.local_value(local).cloned() {
            value.facts.into_raw_id = Some(id);
            if other_api::is_shared_owner_into_raw(self.tcx, callee)
                && let Some(pointee) = mir_utils::pointee_ty(value.ty)
            {
                // A standard shared owner's raw result points to its payload.
                // The payload is aligned even when the input owner was symbolic.
                value.facts.align_n = Some(self.align_sym(pointee));
            }
            self.set_local(local, value);
        }
    }

    pub(crate) fn grant_ownership_share(&mut self, value: &VmValue<'tcx>, owner: DefId) {
        if self.ownership_share(value, owner).is_some()
            && let Some(id) = value.facts.into_raw_id
        {
            self.path_state.raw_owner_shares[id].remaining_shares += 1;
        }
    }

    pub(crate) fn consume_ownership_share(
        &mut self,
        value: Option<&VmValue<'tcx>>,
        owner: DefId,
        may_free: bool,
    ) {
        if type_ids::is_std_box(owner) {
            // Reconstructing a Box takes the allocation back even if casts
            // erased the transfer ID on the pointer passed to from_raw.
            let has_transfer =
                value.is_some_and(|value| self.ownership_share(value, owner).is_some());
            let root = value
                .and_then(VmValue::provenance_alloc_id)
                .map(|id| self.root_alloc(id))
                .filter(|&id| {
                    has_transfer || !matches!(self.alloc(id).kind, AllocKind::External { .. })
                });
            for transfer in &mut self.path_state.raw_owner_shares {
                if transfer.owner == owner && root.is_none_or(|root| transfer.alloc_id == root) {
                    transfer.remaining_shares = 0;
                }
            }
        } else if let Some(value) = value
            && self.ownership_share(value, owner).is_some()
            && let Some(id) = value.facts.into_raw_id
        {
            self.path_state.raw_owner_shares[id].remaining_shares =
                self.path_state.raw_owner_shares[id]
                    .remaining_shares
                    .saturating_sub(1);
        }
        if may_free && let Some(alloc_id) = value.and_then(VmValue::provenance_alloc_id) {
            let root = self.root_alloc(alloc_id);
            self.alloc_mut(root).drop_may_free = true;
        }
    }

    pub(crate) fn record_memory_drop(&mut self, alloc_id: AllocId, local: Local) {
        self.record_memory_event(alloc_id, local, MemoryEventKind::Drop);
        self.alloc_mut(alloc_id).dead = true;
    }

    pub(crate) fn record_memory_use(&self, alloc_id: AllocId, local: Local) {
        self.record_memory_event(alloc_id, local, MemoryEventKind::Use);
    }

    pub(crate) fn record_memory_event(
        &self,
        alloc_id: AllocId,
        local: Local,
        kind: MemoryEventKind,
    ) {
        if let Some(events) = &self.path_state.memory_events {
            events.borrow_mut().push(MemoryEvent {
                alloc_id,
                kind,
                was_dead: self.allocation_is_dead(alloc_id),
                site: self.path_state.diagnostics.active_mir,
                local: local.as_usize(),
            });
        }
    }

    /// Allocate a slice/array data allocation with a known (possibly symbolic)
    /// element count. Computes `size = len * elem_size` and materializes `len`
    /// in one step, so `size` and the slice length can never diverge (the
    /// `size == len * elem_size` invariant is established here instead of being
    /// re-derived by every caller).
    pub(crate) fn allocate_slice(
        &mut self,
        len: Int,
        elem_size: Int,
        align: Int,
        element_ty: Option<Ty<'tcx>>,
    ) -> (AllocId, Int) {
        let size = Int::mul(&[&len, &elem_size]);
        let (id, base) = self.allocate_with_kind(size, align, element_ty, AllocKind::Object);
        self.alloc_mut(id).set_slice_len(len);
        (id, base)
    }

    /// Unknown external storage has a symbolic extent independent of its
    /// logical slice length and the ranges guaranteed by contracts.
    pub(super) fn allocate_external(
        &mut self,
        size: Option<Int>,
        align: Int,
        element_ty: Option<Ty<'tcx>>,
    ) -> (AllocId, Int) {
        let kind = AllocKind::External {
            len: None,
            size_known: size.is_some(),
        };
        let size = size.unwrap_or_else(|| {
            let extent = Int::fresh_const("external_size");
            self.push_path_constraint(extent.ge(0));
            self.push_path_constraint(extent.le(self.isize_max()));
            extent
        });
        self.allocate_with_kind(size, align, element_ty, kind)
    }

    /// Allocate symbolic storage of `kind` and return its ID and base address.
    pub(crate) fn allocate_with_kind(
        &mut self,
        size: Int,
        align: Int,
        element_ty: Option<Ty<'tcx>>,
        kind: AllocKind,
    ) -> (AllocId, Int) {
        let id = AllocId(self.path_state.mem_units.len());
        let base = {
            let prefix = if matches!(
                kind,
                AllocKind::External { .. } | AllocKind::Allocator { .. }
            ) {
                "ext"
            } else {
                "heap"
            };
            let name = format!("{prefix}_{}", id.0);
            Int::new_const(name.as_str())
        };
        let alloc = Allocation::new(base.clone(), size, align, element_ty, kind);
        self.path_state.mem_units.push(MemoryUnit {
            allocation: alloc,
            content: MemoryContent::default(),
        });
        (id, base)
    }

    /// Access an allocation by its `AllocId` while keeping VM storage private.
    pub(crate) fn alloc(&self, id: AllocId) -> &Allocation<'tcx> {
        &self.path_state.mem_units[id.0].allocation
    }

    /// Mutably access an allocation by its `AllocId`.
    pub(crate) fn alloc_mut(&mut self, id: AllocId) -> &mut Allocation<'tcx> {
        &mut self.path_state.mem_units[id.0].allocation
    }

    /// Indexed access to an allocation's contents by its `AllocId`.
    pub(crate) fn content(&self, id: AllocId) -> &MemoryContent<'tcx> {
        &self.path_state.mem_units[id.0].content
    }

    /// Mutable indexed access to an allocation's contents by its `AllocId`.
    pub(crate) fn content_mut(&mut self, id: AllocId) -> &mut MemoryContent<'tcx> {
        &mut self.path_state.mem_units[id.0].content
    }

    /// Whether a contract established UTF-8 validity for this exact byte range.
    pub(crate) fn is_utf8_trusted(&self, id: AllocId, start: &Int, len: &Int) -> bool {
        self.content(id)
            .facts
            .utf8_trusted
            .iter()
            .any(|(trusted_start, trusted_len)| {
                self.path_implies(&safety_tags::spec::ValidString::same_range(
                    self,
                    start,
                    len,
                    trusted_start,
                    trusted_len,
                ))
            })
    }

    /// The ultimate root allocation, following `parent` chains (sub-allocations
    /// created by `from_raw_parts` / `split_at` / `as_chunks`, whose `parent`
    /// points at the allocation they were split from).
    pub(crate) fn root_alloc(&self, id: AllocId) -> AllocId {
        let mut cur = id;
        let mut guard = 0;
        while let Some(parent) = &self.alloc(cur).parent {
            cur = parent.alloc_id;
            guard += 1;
            // A parent chain as long as the total allocation count means a
            // cycle; stop rather than loop forever.
            if guard >= self.path_state.mem_units.len() {
                break;
            }
        }
        cur
    }

    /// Whether `id` is `ancestor` or a view split from it, following the same
    /// `parent` chain as [`Self::root_alloc`].
    pub(crate) fn alloc_derives_from(&self, id: AllocId, ancestor: AllocId) -> bool {
        let mut cur = id;
        for _ in 0..=self.path_state.mem_units.len() {
            if cur == ancestor {
                return true;
            }
            match &self.alloc(cur).parent {
                Some(parent) => cur = parent.alloc_id,
                None => return false,
            }
        }
        false
    }

    /// The region that the memory of `id` is live for, if the signature tells. A
    /// view lives as long as the allocation it was split from.
    pub(crate) fn source_region(&self, id: AllocId) -> Option<Region<'tcx>> {
        let mut current = id;
        for _ in 0..self.path_state.mem_units.len() {
            let alloc = self.alloc(current);
            if let Some(region) = alloc.liveness {
                return (!matches!(region.kind(), RegionKind::ReErased)).then_some(region);
            }
            current = alloc.parent.as_ref()?.alloc_id;
        }
        None
    }

    /// A view is dead when its own storage or any backing allocation is dead.
    pub(crate) fn allocation_is_dead(&self, id: AllocId) -> bool {
        let mut current = id;
        for _ in 0..self.path_state.mem_units.len() {
            let alloc = self.alloc(current);
            if alloc.dead {
                return true;
            }
            let Some(parent) = &alloc.parent else {
                return false;
            };
            current = parent.alloc_id;
        }
        false
    }
}
