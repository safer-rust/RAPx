//! Read-only queries over the symbolic VM state used by property checks.

use crate::compat::FxHashSet;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::contract::{
    ContractExpr, ContractPlace, ContractProjection, PlaceBase, Property, PropertyArg,
    place::{option_payload, owned_list_field},
};
use crate::def_ids::type_ids;
use crate::util::mir_utils;
use crate::vm::query_context::QueryContext;
use crate::vm::state::{AllocBoundFact, AllocId, AllocKind, VmExecutor, VmValue};
use rustc_abi::VariantIdx;
use rustc_middle::{
    mir::{Local, Operand},
    ty::{Ty, TyKind},
};
use z3::ast::{Ast, Bool, Int};

impl<'tcx> VmExecutor<'tcx> {
    /// Resolve a property's target using the query's call arguments.
    pub(crate) fn callsite_contract_target_value(
        &self,
        args: &[Operand<'tcx>],
        property: &Property<'tcx>,
    ) -> Option<VmValue<'tcx>> {
        match property.args().first()?.expr()? {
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

    /// Whether the two resolved pointer ranges of a `NonOverlap` atom overlap.
    pub(crate) fn pointer_ranges_overlap(
        &self,
        property: &Property<'tcx>,
        query: Option<&QueryContext<'tcx>>,
        first: &VmValue<'tcx>,
        second: &VmValue<'tcx>,
    ) -> Option<Bool> {
        let count = match property.args().get(3) {
            Some(arg) => match query {
                Some(query) => self.eval_contract_tree(arg.expr()?, Some(query))?,
                None => self.eval_contract_expr_simple(arg.expr()?)?,
            },
            None => self.int(1),
        };
        if count.simplify().as_u64() == Some(0) {
            return Some(Bool::from_bool(false));
        }
        let elem_size = match property.args().get(2) {
            Some(PropertyArg::Ty(ty)) => {
                let ty = query.map_or(*ty, |query| self.instantiate_callsite_ty(query, *ty));
                self.known_size_of_ty(ty)
                    .map(|size| self.int(size))
                    .or_else(|| self.cached_size(ty).cloned())?
            }
            None => {
                let size = self
                    .pointee_elem_size(first.ty)
                    .max(self.pointee_elem_size(second.ty));
                if size == 0 {
                    return None;
                }
                self.int(size)
            }
            _ => return None,
        };
        let bytes = Int::mul(&[&elem_size, &count]);
        Some(Bool::and(&[
            &bytes.gt(self.int(0)),
            &first.z3_term.lt(&second.z3_term + &bytes),
            &second.z3_term.lt(&first.z3_term + &bytes),
        ]))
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
        let TyKind::Adt(adt, _) = struct_ty.kind() else {
            return None;
        };
        if !adt.is_struct()
            || !adt.repr().transparent()
            || adt.non_enum_variant().fields.len() != 1
            || fields != [0]
        {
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
        let field_ty = mir_utils::projected_field_ty(self.tcx, struct_ty, &fields)?;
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

    pub(crate) fn has_bounded_range(&self, alloc_id: AllocId, address: &Int, bytes: &Int) -> bool {
        let ranges = &self.alloc(alloc_id).bounds;
        if ranges.is_empty() {
            return false;
        }
        let solver = z3::Solver::new();
        self.assert_path_constraints(&solver);
        let end = Int::add(&[address, bytes]);
        ranges.iter().any(|bound| {
            let AllocBoundFact::Bytes {
                address: start,
                size,
            } = bound
            else {
                return false;
            };
            let limit = Int::add(&[start, size]);
            let covered = z3::ast::Bool::and(&[
                &address.ge(start),
                &address.le(&limit),
                &end.ge(start),
                &end.le(&limit),
            ]);
            solver.push();
            // A recorded byte range has nonnegative length, including when
            // its usize count is no longer a live local in this frame.
            solver.assert(&size.ge(&self.int(0)));
            solver.assert(&covered.not());
            let proved = crate::vm::solver::check(&solver) == z3::SatResult::Unsat;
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
            return self
                .field_value(local, &fields)
                .map(|value| value.z3_term.clone());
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

    /// Check a fully tracked chain without inferring any links from unknown memory.
    /// A repeated or released allocation refutes the chain.
    pub(crate) fn owned_list(
        &self,
        args: &[Operand<'tcx>],
        property: &Property<'tcx>,
    ) -> Option<bool> {
        let [
            PropertyArg::Expr(ContractExpr::Place(cursor)),
            PropertyArg::Ident(next),
        ] = property.args()
        else {
            return None;
        };
        let mut link = self.callsite_contract_place_value(args, cursor)?;
        let link_ty = link.ty;
        let field = owned_list_field(self.tcx, link_ty, next)?;
        let (some, pointer_ty) = option_payload(self.tcx, link_ty)?;
        let ContractProjection::Downcast {
            variant_index,
            field_index,
            ..
        } = some
        else {
            return None;
        };
        let mut first_payload = cursor.clone();
        first_payload.projections.push(some);
        let none_discr = self.variant_discriminant_term(link_ty, VariantIdx::from_usize(0))?;
        let some_discr =
            self.variant_discriminant_term(link_ty, VariantIdx::from_usize(variant_index))?;
        let mut parent = None;
        let mut owned = true;
        let mut seen = FxHashSet::default();
        loop {
            let discr = link.discriminant()?;
            let present = discr.eq(&some_discr);
            match present.simplify().as_bool() {
                Some(false) if self.path_implies(&discr.eq(&none_discr)) => {
                    return owned.then_some(true);
                }
                Some(true) => {}
                None if self.path_implies(&present) => {}
                None if self.path_implies(&discr.eq(&none_discr)) => return owned.then_some(true),
                _ => return None,
            }
            let pointer = match parent {
                None => self.callsite_contract_place_value(args, &first_payload)?,
                Some((id, ty)) => self
                    .load_value(id, ty, &[field, field_index])
                    .filter(|value| value.ty == pointer_ty)
                    .cloned()
                    .or_else(|| self.transparent_enum_payload_value(&link, variant_index))?,
            };
            if pointer.provenance_alloc_id().is_some_and(|id| {
                matches!(self.alloc(self.root_alloc(id)).kind, AllocKind::Object)
                    && self.allocation_is_dead(id)
            }) {
                return Some(false);
            }
            let (id, ty) = self.contract_pointee_storage(&pointer)?;
            if !seen.insert(id) {
                return Some(false);
            }
            owned &= self.has_exclusive_box_transfer(&pointer);
            link = self.load_value(id, ty, &[field])?.clone();
            if link.ty != link_ty {
                return None;
            }
            parent = Some((id, ty));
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
        let accessed = required_ty
            .filter(|ty| !matches!(ty.kind(), TyKind::Alias(..)))
            .or_else(|| mir_utils::pointee_ty(value.ty))?;
        if !matches!(accessed.kind(), TyKind::Slice(_)) {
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
        // An array's size is its length times its element size, even when the
        // layout is unknown (`[T; N]`).
        let elem_ty = required_ty
            .filter(|ty| self.size_of_ty(*ty) > 0 || matches!(ty.kind(), TyKind::Array(..)))
            .or_else(|| {
                mir_utils::pointee_ty(value.ty).map(|ty| match ty.kind_ref() {
                    TyKind::Slice(elem) | TyKind::Array(elem, _) => *elem,
                    _ => ty,
                })
            });
        let elem_size = elem_ty
            .map(|ty| self.size_sym_read(ty))
            .unwrap_or_else(|| self.int(1));
        let count = match self.unsized_slice_len(value, required_ty) {
            Some(len) => Int::mul(&[&count, &len]),
            None => count,
        };
        if let (Some(elem), Some(count)) =
            (elem_size.simplify().as_u64(), count.simplify().as_u64())
        {
            if let Some(bytes) = elem.max(1).checked_mul(count.max(1)) {
                return self.int(bytes);
            }
        }
        Int::mul(&[&elem_size, &count])
    }
}
