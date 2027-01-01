//! Read-only queries over the symbolic VM state used by property checks.

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::contract::{ContractExpr, ContractPlace, ContractProjection, PlaceBase, Property};
use crate::def_ids::type_ids;
use crate::util::mir_utils;
use crate::vm::query_context::QueryContext;
use crate::vm::state::{AllocBoundFact, AllocId, AllocKind, VmExecutor, VmValue};
use rustc_abi::VariantIdx;
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{Local, Operand},
    ty::{Region, Ty, TyKind},
};
use safety_tags::formula;
use safety_tags::spec::{Allocated, NonOverlap, PointerOperands};
use z3::ast::{Ast, Bool, Int};

impl formula::Logic for VmExecutor<'_> {
    type Int = Int;
    type Bool = Bool;

    fn truth(&self) -> Bool {
        Bool::from_bool(true)
    }
    fn constant(&self, value: u64) -> Option<Int> {
        Some(self.int(value))
    }
    fn remainder(&self, address: &Int, alignment: &Int) -> Option<Int> {
        Some(address.rem(alignment))
    }
    fn utf8_valid(&self, bytes: &[Int]) -> Option<Self::Bool> {
        Some(safety_tags::strings::valid_utf8(self, bytes))
    }
    fn zero(&self) -> Int {
        self.int(0)
    }
    fn add(&self, a: &Int, b: &Int) -> Int {
        a + b
    }
    fn sub(&self, a: &Int, b: &Int) -> Int {
        a - b
    }
    fn mul(&self, a: &Int, b: &Int) -> Int {
        a * b
    }
    fn equal(&self, a: &Int, b: &Int) -> Bool {
        a.eq(b)
    }
    fn less(&self, a: &Int, b: &Int) -> Bool {
        a.lt(b)
    }
    fn at_most(&self, a: &Int, b: &Int) -> Bool {
        a.le(b)
    }
}

impl<'tcx> formula::MemoryLogic for VmExecutor<'tcx> {
    type Ptr = VmValue<'tcx>;
    type Allocation = AllocId;

    fn allocation(&self, p: &Self::Ptr) -> Option<AllocId> {
        p.provenance_alloc_id()
    }

    fn addr<'p>(&self, p: &'p Self::Ptr) -> &'p Int {
        &p.z3_term
    }

    fn alive(&self, id: AllocId) -> bool {
        !self.allocation_is_dead(id)
    }

    fn base(&self, id: AllocId) -> &Int {
        self.allocation_base(id)
    }

    fn size(&self, id: AllocId) -> Option<&Int> {
        self.alloc(id).known_extent()
    }
}

impl<'tcx> VmExecutor<'tcx> {
    /// Resolve a property's target using the query's call arguments.
    pub(crate) fn callsite_contract_target_value(
        &self,
        args: &[Operand<'tcx>],
        property: &Property<'tcx>,
    ) -> Option<VmValue<'tcx>> {
        self.callsite_contract_target_expr(args, property.args().first()?.expr()?)
    }

    pub(crate) fn callsite_contract_target_expr(
        &self,
        args: &[Operand<'tcx>],
        target: &ContractExpr<'tcx>,
    ) -> Option<VmValue<'tcx>> {
        match target {
            ContractExpr::IndexAccess { slice, .. } => match slice.as_ref() {
                ContractExpr::Place(place) => self.callsite_contract_place_value(args, place),
                _ => None,
            },
            expr => self.callsite_contract_operand_value(args, expr),
        }
    }

    /// Resolve a contract operand that names a place or a positional argument.
    pub(crate) fn callsite_contract_operand_value(
        &self,
        args: &[Operand<'tcx>],
        expr: &ContractExpr<'tcx>,
    ) -> Option<VmValue<'tcx>> {
        match expr {
            ContractExpr::Const(index) => args
                .get(usize::try_from(*index).ok()?)
                .map(|arg| self.value_of_operand(arg)),
            ContractExpr::Place(place) => self.callsite_contract_place_value(args, place),
            _ => None,
        }
    }

    /// One guard for each downcast, with `None` for an unknown discriminant.
    pub(crate) fn contract_variant_conditions(
        &self,
        args: &[Operand<'tcx>],
        place: &ContractPlace,
    ) -> Vec<Option<Bool>> {
        place
            .projections
            .iter()
            .enumerate()
            .filter_map(|(index, projection)| match projection {
                ContractProjection::Downcast { variant_index, .. } => Some((index, *variant_index)),
                _ => None,
            })
            .map(|(index, variant_index)| {
                let mut container = place.clone();
                container.projections.truncate(index);
                let value = self.callsite_contract_place_value(args, &container)?;
                let variant = VariantIdx::from_usize(variant_index);
                let target = self.variant_discriminant_term(value.ty, variant)?;
                Some(value.discriminant()?.eq(&target))
            })
            .collect()
    }

    /// A symbolic struct layout must still fit every known field.
    pub(crate) fn contract_size_possible(&self, ty: Ty<'tcx>, bytes: u64) -> bool {
        if let Some(actual) = self.known_size_of_ty(ty) {
            return actual == bytes;
        }
        let TyKind::Adt(adt, args) = ty.kind_ref() else {
            return true;
        };
        !adt.is_struct()
            || safety_tags::spec::Size::check_fields(
                bytes,
                adt.non_enum_variant()
                    .fields
                    .iter()
                    .map(|field| self.known_size_of_ty(mir_utils::field_ty(self.tcx, field, args))),
            )
    }

    /// Exact size of a type, without substituting an element size for a DST
    /// or a default byte width when layout information is unavailable.
    pub(crate) fn contract_type_size(&self, ty: Ty<'tcx>) -> Option<Int> {
        if let Some(bytes) = self.known_size_of_ty(ty) {
            return Some(self.int(bytes));
        }
        match ty.kind_ref() {
            TyKind::Slice(_) | TyKind::Str | TyKind::Dynamic(..) => None,
            TyKind::Array(elem, len) => {
                Some(self.contract_type_size(*elem)? * self.const_len_term(len))
            }
            _ => self.cached_size(ty).cloned(),
        }
    }

    /// Whether the two resolved pointer ranges of a `NonOverlap` atom overlap.
    pub(crate) fn pointer_ranges_overlap(
        &self,
        pair: PointerOperands<'_, Ty<'tcx>, DefId, Region<'tcx>>,
        query: Option<&QueryContext<'tcx>>,
        first: &VmValue<'tcx>,
        second: &VmValue<'tcx>,
    ) -> Option<Bool> {
        let count = match pair.count {
            Some(arg) => match query {
                Some(query) => self.eval_contract_tree(arg, Some(query))?,
                None => self.eval_contract_expr_simple(arg)?,
            },
            None => self.int(1),
        };
        if count.simplify().as_u64() == Some(0) {
            return Some(Bool::from_bool(false));
        }
        let elem_size = match pair.ty {
            Some(ty) => {
                let ty = query.map_or(ty, |query| self.instantiate_callsite_ty(query, ty));
                self.contract_type_size(ty)?
            }
            None => {
                let size = self
                    .pointee_elem_size(first.ty)?
                    .max(self.pointee_elem_size(second.ty)?);
                if size == 0 {
                    return None;
                }
                self.int(size)
            }
        };
        Some(
            NonOverlap::check_elements(self, &first.z3_term, &second.z3_term, &elem_size, &count)
                .not(),
        )
    }

    /// Resolve a bound place, including its enum payload, at a call site.
    pub(crate) fn callsite_contract_place_value(
        &self,
        args: &[Operand<'tcx>],
        place: &ContractPlace,
    ) -> Option<VmValue<'tcx>> {
        if place.projections.is_empty() {
            return match place.base {
                PlaceBase::Return => self.local_value(Local::from_usize(0)).cloned(),
                PlaceBase::Arg(index) => args.get(index).map(|arg| self.value_of_operand(arg)),
                PlaceBase::Local(index) => self.local_value(Local::from_usize(index)).cloned(),
            };
        }
        let local = match place.base {
            PlaceBase::Return => Local::from_usize(0),
            PlaceBase::Arg(index) => match args.get(index)? {
                Operand::Copy(operand_place) | Operand::Move(operand_place) => operand_place.local,
                _ => return None,
            },
            PlaceBase::Local(index) => Local::from_usize(index),
        };
        let mut fields = Vec::new();
        let mut storage = None;
        let mut selected_payload = None;
        for (position, projection) in place.projections.iter().enumerate() {
            let read = |fields: &[usize]| match storage {
                Some((allocation, ty)) => self.load_value(allocation, ty, fields),
                None if fields.is_empty() => self.local_value(local),
                None => self.field_value(local, fields),
            };
            match projection {
                ContractProjection::Field { index } => {
                    fields.push(*index);
                    selected_payload = None;
                }
                ContractProjection::Deref => {
                    let pointer = selected_payload.as_ref().or_else(|| read(&fields))?;
                    storage = Some(self.contract_pointee_storage(pointer)?);
                    fields.clear();
                    selected_payload = None;
                }
                ContractProjection::Downcast {
                    variant_index,
                    field_index,
                    ..
                } => {
                    let enum_value = selected_payload.as_ref().or_else(|| read(&fields))?;
                    let mut payload_path = fields.clone();
                    payload_path.push(*field_index);
                    let TyKind::Adt(adt, adt_args) = enum_value.ty.kind() else {
                        return None;
                    };
                    if !adt.is_enum() {
                        return None;
                    }
                    let variant = adt.variants().get(VariantIdx::from_usize(*variant_index))?;
                    if place.projections[position + 1..].contains(&ContractProjection::Deref) {
                        let target = self.variant_discriminant_term(
                            enum_value.ty,
                            VariantIdx::from_usize(*variant_index),
                        )?;
                        if !self.path_implies(&enum_value.discriminant()?.eq(&target)) {
                            return None;
                        }
                    }
                    let payload_ty = mir_utils::field_ty(
                        self.tcx,
                        variant.fields.iter().nth(*field_index)?,
                        adt_args,
                    );
                    let payload = enum_value
                        .nonzero_payload(*variant_index, *field_index)
                        .or_else(|| {
                            read(&payload_path)
                                // A reference from a generic callee can name its
                                // pointee by the callee's types.
                                .filter(|field| {
                                    field.ty == payload_ty
                                        || field.ty.is_ref() && payload_ty.is_ref()
                                })
                                .cloned()
                        })
                        .or_else(|| {
                            enum_value.input_payload(self.tcx, Some(*variant_index), *field_index)
                        })
                        .or_else(|| {
                            self.transparent_enum_payload_value(enum_value, *variant_index)
                        })?;
                    if position + 1 == place.projections.len() {
                        return Some(payload);
                    }
                    fields.push(*field_index);
                    selected_payload = Some(payload);
                }
                ContractProjection::ForEach => {
                    if storage.is_some() {
                        return None;
                    }
                    if let Some(value) = self.field_value(local, &fields) {
                        return Some(value.clone());
                    }
                    if let Some(base_value) = self.local_value(local)
                        && base_value.provenance.is_some()
                    {
                        return Some(VmValue {
                            z3_term: base_value.z3_term.clone(),
                            ty: base_value.ty,
                            provenance: base_value.provenance.clone(),
                            facts: base_value.facts.clone(),
                            source: base_value.source.field_offset_only(),
                        });
                    }
                    return None;
                }
            }
        }
        if let Some((allocation, ty)) = storage {
            return self.load_value(allocation, ty, &fields).cloned();
        }
        if let Some(value) = self.field_value(local, &fields) {
            return Some(value.clone());
        }
        if !fields.is_empty() && local == Local::from_usize(0) {
            for block in self.frame_body().basic_blocks.iter() {
                for statement in &block.statements {
                    if let rustc_middle::mir::StatementKind::Assign(assign) = &statement.kind {
                        let (target, value) = &**assign;
                        if let rustc_middle::mir::Rvalue::Aggregate(_, operands) = value
                            && target.local == local
                            && let Some(operand) =
                                operands.get(rustc_abi::FieldIdx::from_usize(fields[0]))
                            && fields.len() == 1
                        {
                            return Some(self.value_of_operand(operand));
                        }
                    }
                }
            }
        }
        let base_value = self.local_value(local)?;
        // A method receiver borrows the wrapper's storage. Read that stored
        // value before projecting its pointer; the receiver's provenance is
        // the address of the wrapper, not the address carried by the wrapper.
        let referent = match base_value.ty.kind_ref() {
            TyKind::Ref(_, inner, _) => self.read_field_allocation(base_value, *inner),
            _ => None,
        };
        let base_value = referent.as_ref().unwrap_or(base_value);
        // Recover an explicitly requested field only when a transparent pointer
        // wrapper already carries provenance for the field's pointee.
        let struct_ty = match base_value.ty.kind_ref() {
            TyKind::Adt(..) => base_value.ty,
            TyKind::Ref(_, inner, _) => *inner,
            _ => return None,
        };
        let (index, field_ty) = self.transparent_field(struct_ty)?;
        if fields != [index] {
            return None;
        }
        let pointee = self.transparent_struct_ptr_pointee(struct_ty)?;
        let alloc_id = base_value.provenance_alloc_id()?;
        let stored_ty = self.alloc(alloc_id).element_ty.as_ty();
        if stored_ty != Some(pointee)
            && !matches!(pointee.kind_ref(), TyKind::Slice(elem) if stored_ty == Some(*elem))
        {
            return None;
        }
        Some(VmValue {
            z3_term: base_value.z3_term.clone(),
            ty: field_ty,
            provenance: base_value.provenance.clone(),
            facts: base_value.facts.clone(),
            source: base_value.source.field_offset_only(),
        })
    }

    pub(crate) fn has_bounded_object_span(
        &self,
        alloc_id: AllocId,
        value: &VmValue<'tcx>,
        ty: Ty<'tcx>,
    ) -> bool {
        self.bounded_span(value, ty)
            .is_some_and(|span| self.alloc(alloc_id).bounds.contains(&span))
    }

    /// Match a forward access against a recorded object or a prefix of a
    /// recorded slice. The allocation's lifetime is checked separately.
    pub(crate) fn has_bounded_access(
        &self,
        value: &VmValue<'tcx>,
        required: Option<Ty<'tcx>>,
        count: &Int,
    ) -> bool {
        let (Some(id), Some(ty)) = (value.provenance_alloc_id(), value.access_ty(required)) else {
            return false;
        };
        if count.simplify().as_u64() == Some(1) && self.has_bounded_object_span(id, value, ty) {
            return true;
        }
        if let Some(slice) = mir_utils::pointee_ty(value.ty)
            && matches!(slice.kind_ref(), TyKind::Slice(elem) if *elem == ty)
            && self.has_bounded_object_span(id, value, slice)
            && let Some(len) = self.len_from_value(value)
        {
            return self.path_implies(&(count.ge(0) & count.le(&len)));
        }
        false
    }

    pub(crate) fn has_bounded_range(&self, alloc_id: AllocId, address: &Int, bytes: &Int) -> bool {
        let ranges = &self.alloc(alloc_id).bounds;
        if ranges.is_empty() {
            return false;
        }
        let solver = z3::Solver::new();
        self.assert_path_constraints(&solver);
        ranges.iter().any(|bound| {
            let AllocBoundFact::Bytes {
                address: start,
                size,
            } = bound
            else {
                return false;
            };
            let covered = Allocated::check_subrange(self, start, size, address, bytes);
            solver.push();
            // A recorded byte range has nonnegative length, including when
            // its usize count is no longer a live local in this frame.
            solver.assert(&size.ge(&self.int(0)));
            solver.assert(&covered.not());
            let proved = crate::solver::check(&solver) == z3::SatResult::Unsat;
            solver.pop(1).expect("solver scope was pushed");
            proved
        })
    }

    pub(crate) fn callsite_operand_for_local<'a>(
        &self,
        query: &'a QueryContext<'tcx>,
        local: usize,
    ) -> Option<&'a Operand<'tcx>> {
        let callee = query.callee?;
        let index = mir_utils::callee_param_index_for_local(self.tcx, callee, local)?;
        query.args.get(index)
    }

    /// Bind a contract place to a term at this query. A callee parameter
    /// local refers to its callsite operand when one is available.
    pub(crate) fn contract_place_term_at(
        &self,
        query: &QueryContext<'tcx>,
        place: &ContractPlace,
    ) -> Option<Int> {
        if !place.projections.is_empty() {
            let fields = place.plain_field_path()?;
            let local = match place.base {
                PlaceBase::Arg(index) => query.args.get(index)?.place()?.local,
                PlaceBase::Local(index) => self
                    .callsite_operand_for_local(query, index)
                    .and_then(|operand| operand.place())
                    .map(|place| place.local)
                    .unwrap_or(Local::from_usize(index)),
                PlaceBase::Return => Local::from_usize(0),
            };
            return self.contract_field_term(local, &fields);
        }
        match place.base {
            PlaceBase::Arg(index) => query
                .args
                .get(index)
                .map(|operand| self.value_of_operand(operand).z3_term),
            PlaceBase::Local(index) => {
                let operand = self.callsite_operand_for_local(query, index);
                if let Some(operand) = operand {
                    Some(self.value_of_operand(operand).z3_term)
                } else {
                    self.local_value(Local::from_usize(index))
                        .map(|value| value.z3_term.clone())
                }
            }
            PlaceBase::Return => None,
        }
    }

    /// A contract may inspect a tracked, initialized object through its base pointer.
    fn contract_pointee_storage(&self, pointer: &VmValue<'tcx>) -> Option<(AllocId, Ty<'tcx>)> {
        let ty = mir_utils::pointee_ty(pointer.ty)?;
        let provenance = pointer.provenance.as_ref()?;
        let (id, offset) = self.storage_location(provenance.alloc_id, &provenance.offset);
        let allocation = self.alloc(id);
        (offset.simplify().as_u64() == Some(0)
            && matches!(allocation.kind, AllocKind::Object)
            && allocation.element_ty.as_ty() == Some(ty)
            && !self.allocation_is_dead(provenance.alloc_id)
            && !allocation.drop_may_free
            && !allocation.function_var_may_free
            && self.content(id).facts.init
            && self.path_implies(&pointer.z3_term.eq(&allocation.base)))
        .then_some((id, ty))
    }

    /// Penetrate a reference/raw-pointer target down to the owned heap behind
    /// it.  A target like `&mut ManuallyDrop<Box<T>>` or `*mut Box<T>` carries
    /// the *stack* provenance of the referent; the properties that matter
    /// (`Allocated`/`Owning`/`ValidPtr`) concern the heap object inside, so
    /// resolve through the referent local's owned heap field.
    pub(crate) fn resolve_pointer_provenance(&self, mut value: VmValue<'tcx>) -> VmValue<'tcx> {
        if matches!(
            value.ty.kind(),
            rustc_middle::ty::TyKind::Ref(..) | rustc_middle::ty::TyKind::RawPtr(..)
        ) && let Some(owner) = self.find_local_by_address(&value.z3_term)
            && let Some(heap_field) = self.owner_ptr_field(owner)
            && heap_field.provenance.is_some()
        {
            value.z3_term = heap_field.z3_term.clone();
            value.provenance = heap_field.provenance.clone();
            value.facts = heap_field.facts.clone();
        }
        value
    }

    /// Whether `value` has tracked alignment or sits at a base with known alignment above 1.
    pub(crate) fn is_value_aligned(&self, value: &VmValue<'tcx>) -> bool {
        value.facts.align_n.is_some()
            || value.provenance.as_ref().is_some_and(|p| {
                p.offset.simplify().as_u64() == Some(0)
                    && self
                        .alloc(p.alloc_id)
                        .align
                        .simplify()
                        .as_u64()
                        .is_some_and(|align| align > 1)
            })
    }

    /// Whether `value` is a `MaybeUninit`-typed pointer access into `alloc_id`.
    ///
    /// `assume_init_drop` / `as_mut_ptr` (and friends) legitimately consume an
    /// initialized element from storage that may be going out of scope, so the
    /// `Init`/`Allocated` requirement concerns the write, not the allocation's
    /// live/dead flag.
    pub(crate) fn is_maybe_uninit_ptr(&self, value: &VmValue<'tcx>, alloc_id: AllocId) -> bool {
        value.facts.init
            && value.facts.non_null
            && self.is_value_aligned(value)
            && (matches!(value.ty.kind(), TyKind::RawPtr(..))
                || matches!(value.ty.kind(), TyKind::Ref(_, inner, _)
                    if matches!(inner.kind(), TyKind::Adt(adt, _)
                        if type_ids::is_maybe_uninit_type(adt.did()))))
            && {
                let a = self.alloc(alloc_id);
                !a.is_raw_storage()
                    && a.element_ty.as_ty().is_some_and(|ty| {
                        if let TyKind::Adt(adt, _) = ty.kind() {
                            type_ids::is_maybe_uninit_type(adt.did())
                        } else {
                            false
                        }
                    })
            }
    }

    /// Element count of one object when the access is to an unsized `[T]`:
    /// the slice length from the pointer's metadata. An unknown length stays
    /// unknown. Other objects return `None`.
    pub(crate) fn unsized_slice_len(
        &self,
        value: &VmValue<'tcx>,
        required_ty: Option<Ty<'tcx>>,
    ) -> Option<Int> {
        let accessed = value.access_ty(required_ty)?;
        if !matches!(accessed.kind(), TyKind::Slice(_) | TyKind::Str) {
            return None;
        }
        Some(
            self.len_from_value(value)
                .unwrap_or_else(|| Int::fresh_const("slice_access_len")),
        )
    }

    /// Byte span requested by a pointer property, using the VM's element-size
    /// model for concrete and generic pointee types.
    pub(crate) fn access_bytes(
        &self,
        value: &VmValue<'tcx>,
        required_ty: Option<Ty<'tcx>>,
        count: Int,
    ) -> Int {
        // A known zero-size access remains empty even through a cast.
        // Only unresolved projections need the checked pointer's pointee type.
        let elem_ty = value.access_ty(required_ty);
        let elem_size = elem_ty
            .map(|ty| self.size_sym_read(ty))
            .unwrap_or_else(|| Int::fresh_const("unknown_access_size"));
        let count = match self.unsized_slice_len(value, required_ty) {
            Some(len)
                if len.simplify().as_u64() == Some(0)
                    || elem_ty.is_some_and(|ty| self.known_size_of_ty(ty) == Some(0)) =>
            {
                return self.int(0);
            }
            Some(len) => Int::mul(&[&count, &len]),
            None => count,
        };
        if let (Some(elem), Some(count)) =
            (elem_size.simplify().as_u64(), count.simplify().as_u64())
        {
            if let Some(bytes) = elem.checked_mul(count) {
                return self.int(bytes);
            }
        }
        formula::byte_len(self, &count, &elem_size)
    }
}
