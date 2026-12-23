//! Contract expression evaluation and facts established by calls and invariants.

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::contract::MirBase as _;
use rustc_abi::VariantIdx;
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::Local,
    ty::{Ty, TyKind},
};
use safety_tags::formula;
use safety_tags::predicate::AddressPredicate;
use safety_tags::spec::{InBound, Init, Size, ValidString};
use safety_tags::strings::{CStrInput, Utf8Input};
use z3::ast::{Ast, Bool, Int};

use crate::{
    compat::{FxHashSet, GenericArgsRef},
    contract::{
        BinOp, ContractExpr, ContractKind, ContractPlace, ContractProjection, PlaceBase, Property,
        PropertyArg, PropertyKind, UnaryOp,
        annotation::{instantiate_alive_regions, instantiated_invariants},
        ensures::get_call_ensures,
        place::{
            CallArgBinding, bind_call_property, index_access_locals, instantiate_call_property,
            rebind_property_place_at, slice_offset_literal, slice_offset_locals,
        },
        type_invariants::get_type_invariants_from_json,
    },
    def_ids::{lang_api, type_ids},
    limit::{ARRAY_LENGTH_LIMIT, MAX_FIELD_DEPTH},
    util::mir_utils,
    vm::{
        ByteOrder,
        liveness::fn_arg_ty,
        state::{
            AllocBoundFact, AllocId, AllocKind, ElementTy, IndexBoundFact, Provenance, ValueFacts,
            ValueSource, VmExecutor, VmValue,
        },
    },
};

/// Bind a call argument for a callee contract: a plain local, an integer
/// literal, or unknown.
pub(crate) fn call_arg_binding<'tcx>(
    operand: &rustc_middle::mir::Operand<'tcx>,
    value: &VmValue<'tcx>,
) -> CallArgBinding {
    use rustc_middle::mir::Operand;
    match operand {
        Operand::Copy(place) | Operand::Move(place) if place.projection.is_empty() => {
            CallArgBinding::Local(place.local)
        }
        Operand::Constant(_) if matches!(value.ty.kind(), TyKind::Int(_) | TyKind::Uint(_)) => {
            value
                .z3_term
                .simplify()
                .to_string()
                .parse::<u128>()
                .map(CallArgBinding::Literal)
                .unwrap_or(CallArgBinding::Unknown)
        }
        _ => CallArgBinding::Unknown,
    }
}

impl<'tcx> VmExecutor<'tcx> {
    pub(crate) fn assert_contract_fact(&mut self, property: &Property<'tcx>) {
        if property.contract_kind() == ContractKind::Postcond {
            return;
        }
        // Record the allocations named by every `Alias` atom (hazard like
        // `Alias(self, ret)`, or a `Ptr2Ref` precondition like `Alias(self.0)`),
        // so the alias checker discharges only those — not every alias.
        let mut allocs = FxHashSet::default();
        self.collect_alias_hazard_allocs(property, &mut allocs);
        self.path_state.alias_hazard_allocs.extend(allocs);
        match property {
            Property::Atom(atom) => {
                if atom.contract_kind == ContractKind::Hazard {
                    return;
                }
                self.assert_atom_direct(property);
                for sub in crate::contract::compound::subsumption_closure(atom) {
                    self.assert_atom_direct(&Property::Atom(sub));
                }
            }
            Property::And(and) => {
                for conj in &and.conjuncts {
                    self.assert_contract_fact(conj);
                }
            }
            Property::Or(or) => {
                // A nullable pointer does not imply the non-null branch.
                // Keep the whole disjunction whenever every arm has a formula.
                if let Some(formula) = self.contract_formula(property) {
                    self.push_path_constraint(formula);
                    return;
                }
                // Two guard patterns are materialized by asserting the
                // *non-guard* disjuncts (the guard is vacuous for the case the
                // deref actually runs in):
                //   `any(Null(p), (atoms…))`  — nullable pointer.
                //   `Size(T, 0) || Deref`     — ZST vs non-ZST (`ValidPtr`).
                // A general `Or` without such a guard disjunct is left to the
                // checker (only one disjunct holds, so no fact is sound to
                // assert unconditionally).
                let is_guard = |d: &Property<'tcx>| matches!(d, Property::Atom(a) if a.kind == PropertyKind::Null || a.kind == PropertyKind::Size);
                if !or.disjuncts.iter().any(is_guard) {
                    return;
                }
                for disj in &or.disjuncts {
                    if is_guard(disj) {
                        continue;
                    }
                    self.assert_contract_fact(disj);
                }
            }
        }
    }

    pub(crate) fn unwrap_condition(
        &self,
        value: &VmValue<'tcx>,
        property: &Property<'tcx>,
    ) -> Option<Bool> {
        let [_, PropertyArg::Ident(name)] = property.args() else {
            return None;
        };
        let def = value.ty.ty_adt_def().filter(|def| def.is_enum())?;
        let (index, _) = def
            .variants()
            .iter_enumerated()
            .find(|(_, v)| v.name.as_str() == name.as_str())?;
        let expected = self.variant_discriminant_term(value.ty, index)?;
        Some(safety_tags::spec::Unwrap::matches(
            self,
            value.discriminant()?,
            &expected,
        ))
    }

    /// Translate a logical fact without applying either branch as a side effect.
    /// An unsupported disjunct makes the whole assumption unavailable.
    fn contract_formula(&self, property: &Property<'tcx>) -> Option<Bool> {
        match property {
            Property::Atom(atom)
                if atom.kind.predicate().is_some() && property.for_each().is_none() =>
            {
                let value = self.contract_target_value(property)?;
                let alignment = property
                    .try_type_arg_at(1)
                    .map(|ty| self.align_sym_read(ty));
                atom.kind
                    .predicate()?
                    .evaluate(self, &value.z3_term, alignment.as_ref())
            }
            Property::Atom(atom) if atom.kind == PropertyKind::Unreachable => {
                Some(safety_tags::spec::Unreachable::condition(self))
            }
            Property::Atom(atom) if atom.kind == PropertyKind::Unwrap => {
                let value = self.contract_target_value(property)?;
                self.unwrap_condition(&value, property)
            }
            Property::Atom(atom) if atom.kind == PropertyKind::ValidNum => {
                let [PropertyArg::Predicates(predicates)] = atom.args.as_slice() else {
                    return None;
                };
                let terms = predicates
                    .iter()
                    .map(|p| self.eval_predicate_as_bool(p))
                    .collect::<Option<Vec<_>>>()?;
                safety_tags::spec::ValidNum::all(terms)
            }
            Property::Atom(atom) if atom.kind == PropertyKind::Size => {
                let [PropertyArg::Ty(ty), PropertyArg::Expr(expr)] = atom.args.as_slice() else {
                    return None;
                };
                let actual = self.contract_type_size(*ty)?;
                let expected = self.eval_contract_expr_simple(expr)?;
                Some(Size::bytes(self, &actual, &expected))
            }
            Property::Atom(_) => self.index_contract_condition(property, None),
            Property::And(and) => {
                let terms = and
                    .conjuncts
                    .iter()
                    .map(|p| self.contract_formula(p))
                    .collect::<Option<Vec<_>>>()?;
                Some(Bool::and(&terms))
            }
            Property::Or(or) => {
                let terms = or
                    .disjuncts
                    .iter()
                    .map(|p| self.contract_formula(p))
                    .collect::<Option<Vec<_>>>()?;
                Some(Bool::or(&terms))
            }
        }
    }

    /// Assert a postcondition of a call. Unlike an entry fact, which sets up
    /// the state, a postcondition only adds to what the caller knows, so an
    /// `Init` fact never marks memory as less initialized.
    pub(crate) fn assert_postcondition_fact(&mut self, property: &Property<'tcx>) {
        match property {
            Property::Atom(atom) if atom.kind == PropertyKind::Init => {
                self.assert_init_postcondition(property);
                for sub in crate::contract::compound::subsumption_closure(atom) {
                    self.assert_postcondition_fact(&Property::Atom(sub));
                }
            }
            Property::And(and) => {
                for conj in &and.conjuncts {
                    self.assert_postcondition_fact(conj);
                }
            }
            Property::Or(or)
                if or.disjuncts.first().and_then(Property::kind)
                    == Some(PropertyKind::ValidNum) =>
            {
                if let Some(formula) = self.contract_formula(property) {
                    self.push_path_constraint(formula);
                }
            }
            _ => self.assert_contract_fact(property),
        }
    }

    /// The VM tracks initialization per allocation, so an `Init` postcondition
    /// can only mark a whole allocation initialized. A pointer into an
    /// allocation that is not yet initialized, such as a slice of the
    /// initialized part of a buffer, adds nothing.
    fn assert_init_postcondition(&mut self, property: &Property<'tcx>) {
        let Some((value, ty, count)) = self.init_postcondition_range(property) else {
            return;
        };
        let Some(id) = value.provenance_alloc_id() else {
            return;
        };
        if self.content(id).facts.init {
            return;
        }
        let bytes = Int::mul(&[&count, &self.size_sym_read(ty)]);
        let whole = Bool::and(&[
            &value.z3_term.eq(self.allocation_base(id)),
            &bytes.ge(self.allocation_size(id)),
        ]);
        if self.path_implies(&whole) {
            self.content_mut(id).facts.init = true;
        }
    }

    fn init_postcondition_range(
        &self,
        property: &Property<'tcx>,
    ) -> Option<(VmValue<'tcx>, Ty<'tcx>, Int)> {
        let ty = property.try_type_arg_at(1)?;
        if crate::def_ids::strips_to_maybe_uninit(ty) {
            return None;
        }
        let value = self.contract_target_value(property)?;
        let count = if let Some(arg) = property.args().get(2) {
            self.resolve_contract_count(arg)?
        } else {
            self.int(1)
        };
        let count = self.contract_elem_count(&value, ty, &count)?;
        Some((value, ty, count))
    }

    /// Materialize an assumed typed prefix on its backing buffer. Validate
    /// the range against the reference's length and the backing allocation.
    pub(crate) fn assume_loop_initialized_prefix(&mut self, property: &Property<'tcx>) -> bool {
        let Some((value, ty, count)) = self.init_postcondition_range(property) else {
            return false;
        };
        let Some(prov) = value.provenance.as_ref() else {
            return false;
        };
        let Some(length) = self.len_from_value(&value) else {
            return false;
        };
        let (root, offset) = self.storage_location(prov.alloc_id, &prov.offset);
        if offset.as_u64() != Some(0) {
            return false;
        }
        let bytes = formula::byte_len(self, &count, &self.size_sym_read(ty));
        if !self.path_implies(
            &(Init::prefix_len(self, &length, &count) & bytes.le(self.allocation_size(root))),
        ) {
            return false;
        }
        let content = self.content_mut(root);
        // All loop Init clauses for this buffer use the same element type.
        // Keep an existing longer prefix when several clauses apply.
        if let Some((elem, old)) = &content.copied_prefix
            && *elem == ty
        {
            let count = count.ge(old).ite(&count, old);
            content.copied_prefix = Some((ty, count));
        } else {
            content.copied_prefix = Some((ty, count));
        }
        true
    }

    /// Form a loop proof obligation from the prefix established by replay.
    pub(crate) fn loop_init_predicate(&self, property: &Property<'tcx>) -> Option<Bool> {
        let (value, ty, count) = self.init_postcondition_range(property)?;
        let prov = value.provenance.as_ref()?;
        let (root, offset) = self.storage_location(prov.alloc_id, &prov.offset);
        if offset.as_u64() != Some(0) {
            return None;
        }
        let len = self.len_from_value(&value)?;
        let prefix = self
            .content(root)
            .copied_prefix
            .as_ref()
            .filter(|(elem, _)| *elem == ty)
            .map(|(_, prefix)| prefix);
        Some(Init::established(self, &len, &count, prefix))
    }

    fn collect_alias_hazard_allocs(&self, property: &Property<'tcx>, out: &mut FxHashSet<AllocId>) {
        match property {
            Property::Atom(atom) => {
                if atom.kind != PropertyKind::Alias {
                    return;
                }
                let Some(ContractExpr::Place(cp)) = atom.args.first().and_then(PropertyArg::expr)
                else {
                    return;
                };
                if let Some(alloc_id) = self.place_root_alloc(cp) {
                    out.insert(alloc_id);
                }
            }
            Property::And(and) => {
                for conj in &and.conjuncts {
                    self.collect_alias_hazard_allocs(conj, out);
                }
            }
            Property::Or(or) => {
                for disj in &or.disjuncts {
                    self.collect_alias_hazard_allocs(disj, out);
                }
            }
        }
    }

    fn place_root_alloc(&self, cp: &ContractPlace) -> Option<AllocId> {
        let local = cp.base.to_local();
        let mut field_path: Vec<usize> = Vec::new();
        for proj in &cp.projections {
            match proj {
                ContractProjection::Field { index } => field_path.push(*index),
                _ => return None,
            }
        }
        let val = if field_path.is_empty() {
            self.local_value(local).cloned()
        } else {
            self.field_value(local, &field_path).cloned()
        };
        val.and_then(|v| v.provenance_alloc_id())
            .map(|id| self.root_alloc(id))
    }

    /// Apply a single atom's direct effect (its `match kind` arm), without
    /// recursing into its subsumption consequences.
    fn assert_atom_direct(&mut self, property: &Property<'tcx>) {
        let Property::Atom(atom) = property else {
            return;
        };
        let kind = atom.kind;
        if let Some(predicate) = kind.predicate() {
            self.assert_address_predicate(property, predicate);
            return;
        }
        match kind {
            PropertyKind::SliceOffset => {
                let offset = slice_offset_locals(property)
                    .and_then(|(dest, base, index)| {
                        self.local_value(index)
                            .cloned()
                            .map(|value| (dest, base, index, value))
                    })
                    .or_else(|| {
                        slice_offset_literal(property).and_then(|(dest, base, index)| {
                            let index = u64::try_from(index).ok()?;
                            Some((
                                dest,
                                base,
                                dest,
                                VmValue::new(self.int(index), self.tcx.types.usize),
                            ))
                        })
                    });
                if let Some((dest, base_local, index_local, index)) = offset
                    && let Some(base) = self.local_value(base_local).cloned()
                {
                    let previous = self.local_value(dest).cloned();
                    if self.apply_slice_offset(dest, &base, &index, index_local) {
                        if let (Some(previous), Some(expected)) = (previous, self.local_value(dest))
                        {
                            self.push_path_constraint(previous.z3_term.eq(&expected.z3_term));
                        }
                        let indexed_in_bounds = self.has_matching_index_access_fact(&base, &index)
                            || self
                                .len_from_value(&base)
                                .is_some_and(|len| self.path_implies(&index.z3_term.lt(&len)));
                        if indexed_in_bounds {
                            self.record_bounded_result_span(dest);
                        }
                    } else {
                        self.record_unsupported("SliceOffset index");
                    }
                }
            }
            PropertyKind::Init => {
                if let Some(val) = self.contract_target_value(property) {
                    self.set_init_for_value(property, val);
                }
            }
            PropertyKind::Owning => {
                if property.for_each().is_none()
                    && let Some(val) = self.contract_target_value(property)
                {
                    self.set_owning_for_value(val);
                }
                self.record_for_each_owning(property);
            }
            PropertyKind::Alive => {
                if let Some(id) = self.contract_alloc_id_field_aware(property) {
                    // The region is bound at parse time (`bind_alive_regions`):
                    // struct invariants against the struct, function `requires`
                    // against the function.
                    if let Some(PropertyArg::Region(region)) = property.args().get(1) {
                        self.alloc_mut(id).liveness = Some(*region);
                    }
                }
            }
            PropertyKind::InBound => {
                self.record_index_access_fact(property);
                if property.for_each().is_none()
                    && let Some(val) = self.contract_target_value(property)
                {
                    if let (Some(alloc_id), Some(ty)) =
                        (val.provenance_alloc_id(), property.try_type_arg_at(1))
                        && let Some(span) = self.bounded_span(&val, ty)
                    {
                        self.alloc_mut(alloc_id).record_bound(span);
                    }
                    self.set_in_bounds_for_value(property, val);
                }
                if let Some(fe_base) = property.for_each() {
                    self.assert_in_bound_for_each(property, fe_base);
                } else {
                    self.assert_in_bound_single(property);
                }
                // A typed pointer bound also guarantees the allocation backs
                // the requested elements — materialize that size so a
                // downstream `ptr.add(n)`/`ptr.sub(n)` can discharge `InBound`
                // against the recorded byte range rather than the coarse
                // `in_bounds` flag (which only covers `count == 1`).
                if property.try_type_arg_at(1).is_some() && property.for_each().is_none() {
                    self.assert_allocated_fact(property);
                }
            }
            PropertyKind::IndexInBound
            | PropertyKind::IndicesDisjoint
            | PropertyKind::IndicesInBound
            | PropertyKind::NonOverlapPrefix => {
                if let Some(condition) = self.index_contract_condition(property, None) {
                    self.push_path_constraint(condition);
                }
            }
            PropertyKind::NonOverlap => {
                if property.args().len() == 1 {
                    self.assert_non_overlap_indices(property);
                } else if let Some(fact) = self.non_overlapping_pointer_ranges(property) {
                    self.path_state.constraints.disjoint_ranges.push(fact);
                }
            }
            PropertyKind::Allocated => {
                if property.for_each().is_none() {
                    self.assert_allocated_fact(property);
                }
                self.record_for_each_allocated(property);
            }
            PropertyKind::Typed => {
                if let Some(val) = self.contract_target_value(property)
                    && let Some(expected_ty) = property
                        .try_type_arg_at(1)
                        .or_else(|| mir_utils::pointee_ty(val.ty))
                {
                    if let Some(alloc_id) = val.provenance_alloc_id() {
                        if property.for_each().is_none()
                            && property.args().len() <= 2
                            && let Some(prov) = &val.provenance
                        {
                            self.content_mut(alloc_id)
                                .typed_facts
                                .insert((prov.offset.clone(), expected_ty));
                        }
                        if property.for_each().is_some() {
                            self.content_mut(alloc_id).element_facts.target_ty = Some(expected_ty);
                        }
                        if property.for_each().is_none()
                            && self.alloc(alloc_id).element_ty.as_ty().is_none()
                        {
                            self.alloc_mut(alloc_id).element_ty = ElementTy::Typed(expected_ty);
                        }
                    }
                }
            }
            PropertyKind::SubsliceTransmute => {
                // Anchor the license on the slice's data allocation: the
                // transmute re-interprets *that* allocation's bytes into the
                // destination element type, so `check_subslice_transmute` finds the
                // license through the receiver slice's provenance.
                let src = property.try_type_arg_at(0);
                let dst = property.try_type_arg_at(1);
                if let (Some(src), Some(dst)) = (src, dst) {
                    // `SubsliceTransmute([T], [U])` licenses re-interpretation into
                    // the *element* type `U` (the `[U]` slice wrapper unwraps).
                    let dst_elem = match dst.kind_ref() {
                        rustc_middle::ty::TyKind::Slice(e) => *e,
                        _ => dst,
                    };
                    // Find the entry parameter whose pointee slice is `src`
                    // (e.g. `slice: &[T]` for `SubsliceTransmute([T], [U])`) and
                    // mark its data allocation.
                    let arg_count = self.frame_body().arg_count;
                    for local_idx in 1..=arg_count {
                        let local = Local::from_usize(local_idx);
                        if let Some(val) = self.local_value(local).cloned() {
                            let is_match = match val.ty.kind_ref() {
                                rustc_middle::ty::TyKind::Ref(_, inner, _) => *inner == src,
                                _ => false,
                            };
                            if is_match && let Some(prov) = &val.provenance {
                                self.content_mut(prov.alloc_id).facts.subslice_transmute_to =
                                    Some(dst_elem);
                            }
                        }
                    }
                }
            }
            PropertyKind::ValidCString => {
                if let Some(input) = property.cstr_input(|arg| self.resolve_contract_count(arg)) {
                    self.assert_valid_cstr_fact(property, input);
                }
            }
            PropertyKind::ValidString => {
                let range = match ValidString::input(property.args(), |arg| {
                    self.resolve_contract_count(arg)
                }) {
                    Some(Utf8Input::Bytes(len)) => {
                        self.contract_target_value(property).and_then(|value| {
                            let prov = value.provenance?;
                            Some((prov.alloc_id, prov.offset, len))
                        })
                    }
                    Some(Utf8Input::Iterator) => self
                        .contract_target_local(property)
                        .and_then(|local| self.local_value(local))
                        .and_then(|value| self.iter_byte_range(value))
                        .and_then(|(id, start, len, order)| {
                            (order == ByteOrder::Forward).then_some((id, start, len))
                        }),
                    None => None,
                };
                if let Some((id, start, len)) = range {
                    self.content_mut(id).facts.utf8_trusted.push((start, len));
                }
            }
            PropertyKind::Size | PropertyKind::Unwrap | PropertyKind::Unreachable => {
                if let Some(condition) = self.contract_formula(property) {
                    self.push_path_constraint(condition);
                }
            }
            PropertyKind::ValidNum => {
                if let Some(PropertyArg::Predicates(predicates)) = property.args().first() {
                    for pred in predicates {
                        if let Some(condition) = self.eval_predicate_as_bool(pred) {
                            self.push_path_constraint(condition);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    pub(crate) fn record_bounded_result_span(&mut self, destination: Local) {
        if let Some(result) = self.local_value(destination)
            && let Some(alloc_id) = result.provenance_alloc_id()
            && let Some(pointee) = mir_utils::pointee_ty(result.ty)
            && let Some(span) = self.bounded_span(result, pointee)
        {
            self.alloc_mut(alloc_id).record_bound(span);
        }
    }

    /// Get the local referenced by a contract property's target.
    fn contract_target_local(&self, property: &Property<'tcx>) -> Option<Local> {
        let cp = property.target_place()?;
        Some(cp.base.to_local())
    }

    fn assert_valid_cstr_fact(&mut self, property: &Property<'tcx>, input: CStrInput<Int>) {
        if matches!(input, CStrInput::Payload(_)) {
            if let Some(value) = self.contract_target_value(property)
                && let Some(prov) = value.provenance
            {
                let id = self
                    .container_data_alloc(prov.alloc_id, value.ty)
                    .unwrap_or(prov.alloc_id);
                self.content_mut(id)
                    .facts
                    .cstr_trusted
                    .push((prov.offset, input));
            }
            return;
        }
        let id = self.contract_alloc_id_field_aware(property).or_else(|| {
            let local = self.contract_target_local(property)?;
            self.local_value(local)?.provenance_alloc_id()
        });
        let Some(id) = id else { return };
        self.alloc_mut(id).dead = false;
        let region = self.contract_target_local(property).and_then(|local| {
            let ty = if local.as_usize() > 0 && local.as_usize() <= self.frame_body().arg_count {
                fn_arg_ty(
                    self.tcx,
                    self.path_state.current_frame.current_def_id,
                    local.as_usize() - 1,
                )
            } else {
                self.local_value(local).map(|value| value.ty)
            }?;
            match ty.kind_ref() {
                rustc_middle::ty::TyKind::Ref(region, ..) => Some(*region),
                _ => None,
            }
        });
        if let Some(region) = region
            && !matches!(region.kind(), rustc_middle::ty::RegionKind::ReErased)
        {
            self.alloc_mut(id).liveness = Some(region);
        }
        self.content_mut(id).facts.init = true;
        let start = self
            .contract_target_value(property)
            .and_then(|v| v.provenance)
            .map_or_else(|| self.int(0), |p| p.offset);
        let len = input.length();
        let one = self.int(1);
        let end = &start + len.unwrap_or(&one);
        self.push_path_constraint(self.alloc(id).size.ge(&end));
        if let Some(n) = len {
            self.push_path_constraint(n.ge(&one));
            self.byte_write(id, &(&end - &one), &self.int(0));
        }
        self.content_mut(id).facts.cstr_trusted.push((start, input));
    }

    /// Materialize a fresh external allocation for an `Allocated` contract
    /// fact, returning a value carrying the allocation's provenance.
    /// Mark the target pointer's existing allocation as live (and record its
    /// element type for downstream `Typed` checks).  Returns `true` when the
    /// pointer already carried an allocation, so a fresh external allocation
    /// should *not* be materialized (which would loosen bound checks).
    fn mark_alloc_live_keep(&mut self, val: &VmValue<'tcx>, elem_ty: Ty<'tcx>) -> bool {
        let Some(alloc_id) = val.provenance_alloc_id() else {
            return false;
        };
        self.alloc_mut(alloc_id).dead = false;
        if self.alloc(alloc_id).is_raw_storage() {
            self.alloc_mut(alloc_id).liveness = Some(self.tcx.lifetimes.re_static);
        }
        if self.alloc(alloc_id).element_ty.as_ty().is_none() {
            self.alloc_mut(alloc_id).element_ty = ElementTy::Typed(elem_ty);
        }
        true
    }

    fn materialize_external_alloc(
        &mut self,
        elem_ty: Ty<'tcx>,
        count_term: Option<Int>,
        val_ty: Ty<'tcx>,
        huge: bool,
    ) -> VmValue<'tcx> {
        let elem_sz_raw = self.size_of_ty(elem_ty);
        let heap_align = self.align_sym(elem_ty);
        let heap_align_n = Self::non_trivial_align(heap_align.clone());
        let (heap_id, heap_base) = if huge || elem_sz_raw == 0 {
            // Legacy placeholder for struct fields and generic elements.
            // assert_allocated_fact records the contract's finite byte range;
            // the placeholder itself supplies no coverage evidence.
            let max_size = self.int(i64::MAX as u64);
            self.allocate_with_kind(
                max_size,
                heap_align.clone(),
                Some(elem_ty),
                AllocKind::External { len: None },
            )
        } else {
            let elem_sz = self.int(elem_sz_raw);
            let count = count_term.unwrap_or_else(|| self.int(1));
            let total = formula::byte_len(self, &count, &elem_sz);
            self.allocate_with_kind(
                total,
                heap_align,
                Some(elem_ty),
                AllocKind::External { len: None },
            )
        };
        self.content_mut(heap_id).facts.init = true;
        VmValue {
            z3_term: heap_base,
            ty: val_ty,
            provenance: Some(Provenance {
                alloc_id: heap_id,
                offset: self.int(0),
                offset_kind: None,
            }),
            facts: ValueFacts {
                non_null: true,
                read_only: false,
                interior_mutability_scopes: Vec::new(),
                dangling: false,
                received: false,
                init: true,
                in_bounds: true,
                index_bounds: None,
                align_n: heap_align_n,
                into_raw_id: None,
            },
            source: ValueSource::None,
        }
    }

    /// Assert an `Allocated(p, T, n)` contract fact by materializing a fresh
    /// external allocation for the pointer-typed target.
    ///
    /// - For a whole pointer parameter (`src`), the allocation is sized
    ///   `n * sizeof(T)` so downstream pointer arithmetic stays in bounds.
    /// - For a plain pointer *field* (e.g. `RawVecInner::ptr`), the allocation
    ///   is written back to the field via `set_contract_target_value` and
    ///   retains an unknown extent with a separately recorded covered range.
    /// - For `Downcast` targets, record the range on the existing payload.
    fn assert_allocated_fact(&mut self, property: &Property<'tcx>) {
        if self
            .contract_target_value(property)
            .and_then(|value| value.provenance_alloc_id())
            .is_some_and(|id| self.allocation_is_dead(id))
        {
            return;
        }
        self.materialize_allocated_fact(property);
        let Some(value) = self.contract_target_value(property) else {
            return;
        };
        let (Some(alloc_id), Some(elem_ty)) =
            (value.provenance_alloc_id(), property.try_type_arg_at(1))
        else {
            return;
        };
        let count = match property.args().get(2) {
            Some(arg) => match self.resolve_contract_count(arg) {
                Some(count) => count,
                None => return,
            },
            None => self.int(1),
        };
        // One `[E]` object covers as many elements as its length.
        let Some(count) = self.contract_elem_count(&value, elem_ty, &count) else {
            return;
        };
        // An `[E]` object at the start of an external allocation of unknown
        // length gives the allocation its length and element type, as a slice
        // reference parameter has, so that accesses are bounded per element.
        if let TyKind::Slice(elem) = elem_ty.kind_ref()
            && value
                .provenance
                .as_ref()
                .is_some_and(|prov| prov.offset.simplify().as_u64() == Some(0))
            && matches!(self.alloc(alloc_id).kind, AllocKind::External { len: None })
        {
            self.alloc_mut(alloc_id).set_slice_len(count.clone());
            if self
                .alloc(alloc_id)
                .element_ty
                .as_ty()
                .is_none_or(|ty| ty == elem_ty)
            {
                self.alloc_mut(alloc_id).element_ty = ElementTy::Typed(*elem);
            }
        }
        // Preserve only the range supplied by the contract. It does not
        // establish the size of the entire allocation.
        let stride = self.size_sym(elem_ty);
        let bytes = formula::byte_len(self, &count, &stride);
        // The range lies in one allocation, which is at most `isize::MAX` bytes.
        self.push_path_constraint(bytes.le(&self.isize_max()));
        let range = AllocBoundFact::Bytes {
            address: value.z3_term,
            size: bytes,
        };
        self.alloc_mut(alloc_id).record_bound(range);
    }

    fn materialize_allocated_fact(&mut self, property: &Property<'tcx>) {
        let elem_ty = property.try_type_arg_at(1);
        let count_term = property
            .args()
            .get(2)
            .and_then(|a| self.resolve_contract_count(a));
        let Some(elem_ty) = elem_ty else { return };

        let has_nonfield = property
            .target_place()
            .map(|cp| {
                cp.projections
                    .iter()
                    .any(|p| !matches!(p, crate::contract::ContractProjection::Field { .. }))
            })
            .unwrap_or(false);

        if has_nonfield {
            // The range belongs to the projected value. Replacing its container
            // would erase the identity of the existing link (or invent a link).
            return;
        } else {
            let Some((local, field_path)) = self.contract_field_path(property) else {
                return;
            };
            if field_path.is_empty() {
                let Some(val) = self.local_value(local).cloned() else {
                    return;
                };
                if self.mark_alloc_live_keep(&val, elem_ty) {
                    return;
                }
                let mut v = self.materialize_external_alloc(elem_ty, count_term, val.ty, false);
                v.source = val.source;
                self.set_local(local, v);
            } else {
                // A raw-pointer field to a simple element type carries the allocation directly.
                let is_direct_simple_ptr = self
                    .field_value(local, &field_path)
                    .map(|val| {
                        matches!(val.ty.kind(), rustc_middle::ty::TyKind::RawPtr(..))
                            && (elem_ty.is_primitive()
                                || matches!(elem_ty.kind(), rustc_middle::ty::TyKind::Param(_)))
                    })
                    .unwrap_or(false);
                let Some(val) = self.field_value(local, &field_path).cloned() else {
                    return;
                };
                if val.provenance_alloc_id().is_some_and(|id| {
                    self.alloc(id).slice_len().is_some()
                        && self.alloc(id).element_ty.as_ty() == Some(elem_ty)
                }) {
                    return;
                }
                if let Some(alloc_id) = val.provenance_alloc_id() {
                    self.alloc_mut(alloc_id).dead = false;
                    if self.alloc(alloc_id).size.as_u64().is_some() {
                        return;
                    }
                }
                // A direct simple pointer field carries the allocation itself; a
                // wrapped field / pointer-to-ADT materializes the *field* target
                // (unbounded via `huge`) so a downstream `Allocated` sees the
                // freshly-sized allocation.
                let mut v = self.materialize_external_alloc(
                    elem_ty,
                    count_term,
                    val.ty,
                    is_direct_simple_ptr,
                );
                // The size materialization must not clobber a *stronger*
                // alignment fact already on the field (e.g. `Align(ptr, usize)`
                // set `align_n = 8`, but `Allocated(ptr, u8, n)` re-materializes
                // with `u8`'s align of 1 → `align_n = None`).
                if v.facts.align_n.is_none() {
                    v.facts.align_n = val.facts.align_n.clone();
                }
                v.source = val.source;
                self.set_field_value(local, field_path, v);
            }
        }
    }

    /// Resolve a contract place to the slot holding its value. An enum
    /// payload has a separate slot from its container and its discriminant.
    fn contract_field_path(&self, property: &Property<'tcx>) -> Option<(Local, Vec<usize>)> {
        let cp = property.target_place()?;
        let local = cp.base.to_local();
        let mut path = Vec::new();
        for proj in &cp.projections {
            match proj {
                ContractProjection::Field { index } => path.push(*index),
                ContractProjection::Downcast { field_index, .. } => path.push(*field_index),
                ContractProjection::Deref => return None,
                ContractProjection::ForEach => break,
            }
        }
        Some((local, path))
    }

    /// Get the VmValue for a contract property's target, following field
    /// projections so that `Align(self.heap, T)` resolves to the `heap` field
    /// value rather than the whole `self` reference.
    fn contract_target_value(&self, property: &Property<'tcx>) -> Option<VmValue<'tcx>> {
        let place = property.target_place()?;
        self.bound_contract_place_value(place)
    }

    /// The number of elements in `count` objects of type `ty` at `value`. One
    /// `[E]` object has as many `E` elements as its length, as the checker's
    /// `access_bytes` counts it. `None` when that length is unknown.
    fn contract_elem_count(&self, value: &VmValue<'tcx>, ty: Ty<'tcx>, count: &Int) -> Option<Int> {
        if !matches!(ty.kind(), TyKind::Slice(_) | TyKind::Str) {
            return Some(count.clone());
        }
        let len = self.len_from_value(value)?;
        Some(if count.simplify().as_u64() == Some(1) {
            len
        } else {
            Int::mul(&[count, &len])
        })
    }

    /// Whether an `Allocated` range extends beyond an `Init` prefix for the same pointer.
    fn has_partial_init_bound(
        &self,
        id: AllocId,
        value: &VmValue<'tcx>,
        elem: Ty<'tcx>,
        count: &Int,
    ) -> bool {
        // Without the length of a slice, the initialized part is unknown.
        let Some(count) = self.contract_elem_count(value, elem, count) else {
            return true;
        };
        let address = &value.z3_term;
        let init_bytes = formula::byte_len(self, &count, &self.size_sym_read(elem));
        self.alloc(id).bounds.iter().any(|bound| match bound {
            AllocBoundFact::Bytes {
                address: base,
                size,
            } => base == address && !self.path_implies(&size.eq(&init_bytes)),
            _ => false,
        })
    }

    /// Write a contract target value back to its (possibly field) location.
    fn set_contract_target_value(&mut self, property: &Property<'tcx>, val: VmValue<'tcx>) {
        if let Some((local, path)) = self.contract_field_path(property) {
            if path.is_empty() {
                self.set_local(local, val);
            } else {
                self.set_field_value(local, path, val);
            }
        }
    }

    /// Resolve the alloc_id for a contract property target, following
    /// field projections to locate the actual field value's provenance.
    fn contract_alloc_id_field_aware(&self, property: &Property<'tcx>) -> Option<AllocId> {
        let cp = match property.args().first()?.expr()? {
            ContractExpr::Place(cp) => cp,
            _ => return None,
        };
        cp.plain_field_path()?;
        self.bound_contract_place_value(cp)?.provenance_alloc_id()
    }

    /// Resolve a contract count argument to a Z3 term by looking up
    /// the corresponding function parameter in the VM state.
    fn resolve_contract_count(&self, arg: &PropertyArg<'tcx>) -> Option<Int> {
        match arg {
            PropertyArg::Expr(expr) | PropertyArg::ForEach(expr) => {
                self.eval_contract_expr_simple(expr)
            }
            _ => None,
        }
    }

    /// Evaluate a numeric predicate to a Z3 Bool for path-condition assertion.
    pub(crate) fn eval_predicate_as_bool(
        &self,
        pred: &crate::contract::NumericPredicate<'tcx>,
    ) -> Option<Bool> {
        let lhs = self.eval_contract_expr_simple(&pred.lhs)?;
        let rhs = self.eval_contract_expr_simple(&pred.rhs)?;
        Some(crate::solver::numeric::compare(pred.op, &lhs, &rhs))
    }

    fn assert_address_predicate(&mut self, property: &Property<'tcx>, predicate: AddressPredicate) {
        if property.for_each().is_some() && predicate == AddressPredicate::ALIGNED {
            self.record_for_each_align(property);
            return;
        }
        let Some(mut val) = self.contract_target_value(property) else {
            return;
        };
        match predicate {
            AddressPredicate::NON_ZERO => {
                val.facts.non_null = true;
                self.set_contract_target_value(property, val);
            }
            AddressPredicate::ALIGNED => self.set_align_for_value(property, val),
            _ if property.for_each().is_none() => {
                let alignment = property.try_type_arg_at(1).map(|ty| self.align_sym(ty));
                if let Some(condition) = predicate.evaluate(self, &val.z3_term, alignment.as_ref())
                {
                    self.push_path_constraint(condition);
                }
            }
            _ => {}
        }
    }

    fn set_in_bounds_for_value(&mut self, property: &Property<'tcx>, mut val: VmValue<'tcx>) {
        val.facts.in_bounds = true;
        self.set_contract_target_value(property, val);
    }

    /// `InBound(slice, indices)` over an array of indices (`[I; N]`): record
    /// for each element what [`Self::assert_in_bound_single`] and
    /// [`Self::assert_range_in_bound`] record for one index.
    fn assert_in_bound_for_each(&mut self, property: &Property<'tcx>, fe_base: &PlaceBase) {
        if matches!(fe_base, PlaceBase::Return) {
            return;
        }
        let fe_local = fe_base.to_local();
        let ty = self.frame_body().local_decls[fe_local].ty;
        let array_ty = match ty.kind_ref() {
            TyKind::Ref(_, referent, _) => *referent,
            _ => ty,
        };
        let TyKind::Array(elem_ty, len) = array_ty.kind_ref() else {
            return;
        };
        let count = mir_utils::eval_array_len(self.tcx, len).and_then(|n| usize::try_from(n).ok());
        if count.is_none()
            && let Some(bound) = property.index_array_bound()
            && let Some(condition) = self.index_contract_condition(&bound, None)
        {
            self.path_state
                .constraints
                .symbolic_index_bounds
                .push(condition);
            return;
        }
        if !matches!(ty.kind(), TyKind::Array(..)) {
            return;
        }
        let elem_ty = *elem_ty;
        // Use the materialized prefix when the symbolic array has no snapshot.
        let n = count.unwrap_or(ARRAY_LENGTH_LIMIT);
        let slice_local = match property.args().first().and_then(PropertyArg::expr) {
            Some(ContractExpr::IndexAccess { slice, .. }) => match slice.as_ref() {
                ContractExpr::Place(cp) if !matches!(cp.base, PlaceBase::Return) => {
                    Some(cp.base.to_local())
                }
                _ => None,
            },
            Some(ContractExpr::Place(cp)) if !matches!(cp.base, PlaceBase::Return) => {
                Some(cp.base.to_local())
            }
            _ => None,
        };
        let Some(slice) = slice_local
            .and_then(|local| self.local_value(local))
            .cloned()
        else {
            return;
        };
        let Some(slice_len) = self.len_from_value(&slice) else {
            return;
        };
        for i in 0..n {
            let path = [i];
            let Some(element) = self.field_value(fe_local, &path).map(|v| v.z3_term.clone()) else {
                continue;
            };
            let Some(start) = self.slice_index_start_at(elem_ty, &element, fe_local, &path) else {
                continue;
            };
            if elem_ty.is_usize() {
                self.push_path_constraint(InBound::index(self, &start, &slice_len));
                continue;
            }
            let Some(range_len) =
                self.slice_index_output_len_at(&slice, elem_ty, &element, fe_local, &path)
            else {
                continue;
            };
            let end = Int::add(&[&start, &range_len]);
            self.push_path_constraint(InBound::range(self, &start, &end, &slice_len));
        }
    }

    /// Keep range facts about the current field values, including their variant guards.
    fn non_overlapping_pointer_ranges(&self, property: &Property<'tcx>) -> Option<Bool> {
        let [
            PropertyArg::Expr(ContractExpr::Place(first)),
            PropertyArg::Expr(ContractExpr::Place(second)),
            ..,
        ] = property.args()
        else {
            return None;
        };
        let guards = [first, second]
            .into_iter()
            .flat_map(|place| self.contract_variant_conditions(&[], place))
            .collect::<Option<Vec<_>>>()?;
        let first = self.callsite_contract_place_value(&[], first)?;
        let second = self.callsite_contract_place_value(&[], second)?;
        let disjoint = self
            .pointer_ranges_overlap(property, None, &first, &second)?
            .not();
        Some(Bool::and(&guards).implies(&disjoint))
    }

    /// `NonOverlap(indices)` over an array of indices: no two of them overlap.
    fn assert_non_overlap_indices(&mut self, property: &Property<'tcx>) {
        let [PropertyArg::Expr(ContractExpr::Place(place))] = property.args() else {
            return;
        };
        if matches!(place.base, PlaceBase::Return) || !place.projections.is_empty() {
            return;
        }
        let local = place.base.to_local();
        let Some(overlaps) = self.index_pair_overlaps(local) else {
            // A symbolic index array can establish the same fact over its input snapshot.
            if let TyKind::Array(element, len) = self.frame_body().local_decls[local].ty.kind_ref()
                && (element.is_usize() || matches!(element.kind(), TyKind::Param(_)))
                && mir_utils::eval_array_len(self.tcx, len).is_none()
                && let Some(disjoint) = property.index_array_non_overlap()
                && let Some(condition) = self.index_contract_condition(&disjoint, None)
            {
                self.path_state
                    .constraints
                    .symbolic_disjoint_indices
                    .push(condition);
            }
            return;
        };
        self.path_state
            .constraints
            .disjoint_ranges
            .extend(overlaps.iter().map(Bool::not));
    }

    /// Record the numeric `index < len` bound for a single-index
    /// `InBound(slice, index)`, so a derived index (e.g. `index - 1` guarded by
    /// `index >= 1`) can be discharged by SMT rather than only via the coarse
    /// `in_bounds` flag. A range index records that it lies in the slice.
    fn assert_in_bound_single(&mut self, property: &Property<'tcx>) {
        let Some(ContractExpr::IndexAccess { slice, index }) =
            property.args().first().and_then(PropertyArg::expr)
        else {
            return;
        };
        let ContractExpr::Place(index_place) = index.as_ref() else {
            return;
        };
        let index_local = index_place.base.to_local();
        if !matches!(
            self.frame_body().local_decls[index_local].ty.kind(),
            rustc_middle::ty::TyKind::Uint(rustc_middle::ty::UintTy::Usize)
        ) {
            self.assert_range_in_bound(slice, index_local);
            return;
        }
        let slice_local = match slice.as_ref() {
            ContractExpr::Place(cp) if !matches!(cp.base, PlaceBase::Return) => {
                Some(cp.base.to_local())
            }
            _ => None,
        };
        let Some(slice_local) = slice_local else {
            return;
        };
        let Some(len) = self
            .local_value(slice_local)
            .and_then(|val| self.len_from_value(val))
        else {
            return;
        };
        let Some(index_term) = self.eval_contract_expr_simple(index) else {
            return;
        };
        self.push_path_constraint(InBound::index(self, &index_term, &len));
    }

    /// Record that a range index lies in its slice: its length is not
    /// negative and it ends at or before the slice's length. This is what the
    /// checker requires of `InBound(slice, range)`.
    fn assert_range_in_bound(&mut self, slice: &ContractExpr<'tcx>, index_local: Local) {
        let ContractExpr::Place(place) = slice else {
            return;
        };
        if matches!(place.base, PlaceBase::Return) || !place.projections.is_empty() {
            return;
        }
        let (Some(slice), Some(index)) = (
            self.local_value(place.base.to_local()).cloned(),
            self.local_value(index_local).cloned(),
        ) else {
            return;
        };
        let (Some(len), Some(start), Some(range_len)) = (
            self.len_from_value(&slice),
            self.slice_index_start(&index, index_local),
            self.slice_index_output_len(&slice, &index, index_local),
        ) else {
            return;
        };
        let end = Int::add(&[&start, &range_len]);
        self.push_path_constraint(InBound::range(self, &start, &end, &len));
    }

    fn record_index_access_fact(&mut self, property: &Property<'tcx>) {
        let Some((slice_local, index_local)) = index_access_locals(property) else {
            return;
        };
        let Some(slice) = self.local_value(slice_local) else {
            return;
        };
        let Some(slice_len) = self.len_from_value(slice) else {
            return;
        };
        let slice_addr = slice.z3_term.clone();
        let Some(mut index) = self.local_value(index_local).cloned() else {
            return;
        };
        index
            .facts
            .index_bounds
            .get_or_insert_with(|| Box::new(Vec::new()))
            .push(IndexBoundFact {
                slice_addr,
                slice_len,
                index_term: index.z3_term.clone(),
            });
        self.set_local(index_local, index);
    }

    /// Instantiate source invariants with the arguments of the actual ADT.
    pub(super) fn declared_invariants(&self, ty: Ty<'tcx>) -> Vec<Property<'tcx>> {
        instantiated_invariants(self.tcx, self.current_def_id(), ty)
    }

    /// When a `&T`/`&mut T` reference is created (e.g. via `&*NonNull<T>`), assume
    /// `T`'s `#[rapx::invariant]`s on the new reference local, rebinding the
    /// invariant's `self` place to that reference. This is what lets a struct's
    /// invariants flow through pointer dereferences into the caller's state.
    pub(crate) fn assert_pointee_struct_invariants(
        &mut self,
        dest_ty: Ty<'tcx>,
        dest_local: Local,
    ) {
        let pointee = match dest_ty.kind_ref() {
            rustc_middle::ty::TyKind::Ref(_, inner, _) => *inner,
            _ => return,
        };
        let mut invariants = self.declared_invariants(pointee);
        // Borrowing a value establishes no relationship between its current fields.
        invariants.retain(|invariant| !invariant.contains_kind(PropertyKind::NonOverlap));
        self.assert_invariants_on_local(dest_local, invariants);
    }

    /// Assert a pointee ADT's `#[rapx::invariant]` struct invariants directly
    /// against its materialized per-allocation field values.  This is the
    /// pointer-field analogue of [`Self::assert_pointee_struct_invariants`]:
    /// that helper covers `&T` references,
    /// while this one covers `NonNull<T>` / `Box<T>` pointer *fields* whose
    /// pointee is decomposed by `init_ptr_field` (e.g. `NodeRef.node:
    /// NonNull<LeafNode>` must satisfy `LeafNode`'s `len <= CAPACITY`).
    pub(crate) fn assert_alloc_pointee_invariants(
        &mut self,
        alloc_id: AllocId,
        pointee_ty: Ty<'tcx>,
    ) {
        let invariants = self.declared_invariants(pointee_ty);
        for inv in &invariants {
            let Property::Atom(atom) = inv else {
                continue;
            };
            if atom.kind != PropertyKind::ValidNum {
                continue;
            }
            let Some(PropertyArg::Predicates(preds)) = atom.args.first() else {
                continue;
            };
            for pred in preds {
                if let Some(cond) = self.eval_pointee_predicate_as_bool(alloc_id, pointee_ty, pred)
                {
                    self.push_path_constraint(cond);
                }
            }
        }
    }

    /// Evaluate a `ValidNum` predicate against a pointee allocation (not a MIR
    /// local): field places resolve through `MemoryContent::values` keyed by the
    /// pointee type.
    fn eval_pointee_predicate_as_bool(
        &self,
        alloc_id: AllocId,
        view_ty: Ty<'tcx>,
        pred: &crate::contract::NumericPredicate<'tcx>,
    ) -> Option<Bool> {
        let lhs = self.eval_pointee_expr(alloc_id, view_ty, &pred.lhs)?;
        let rhs = self.eval_pointee_expr(alloc_id, view_ty, &pred.rhs)?;
        Some(crate::solver::numeric::compare(pred.op, &lhs, &rhs))
    }

    /// Evaluate a numeric `ContractExpr` against a pointee allocation.
    fn eval_pointee_expr(
        &self,
        alloc_id: AllocId,
        view_ty: Ty<'tcx>,
        expr: &ContractExpr<'tcx>,
    ) -> Option<Int> {
        match expr {
            ContractExpr::Const(v) => Some(self.int(*v as u64)),
            ContractExpr::SizeOf(ty) => Some(self.contract_size_of(*ty)),
            ContractExpr::AlignOf(ty) => Some(self.align_sym_read(*ty)),
            ContractExpr::Place(cp) => {
                let path = cp.plain_field_path()?;
                self.path_state.mem_units[alloc_id.0]
                    .content
                    .values
                    .get(&(view_ty, path))
                    .map(|v| v.z3_term.clone())
            }
            ContractExpr::Binary { op, lhs, rhs } => {
                let l = self.eval_pointee_expr(alloc_id, view_ty, lhs)?;
                let r = self.eval_pointee_expr(alloc_id, view_ty, rhs)?;
                self.contract_binary_term(*op, &l, &r)
            }
            ContractExpr::Len(inner, _) => {
                let val = self.eval_pointee_expr_value(alloc_id, view_ty, inner)?;
                self.len_from_value(&val)
            }
            _ => None,
        }
    }

    /// Resolve a `Place` (or `Len` inner) against a pointee allocation, returning
    /// the materialized `VmValue` so slice-length fallbacks can read provenance.
    fn eval_pointee_expr_value(
        &self,
        alloc_id: AllocId,
        view_ty: Ty<'tcx>,
        expr: &ContractExpr<'tcx>,
    ) -> Option<VmValue<'tcx>> {
        let ContractExpr::Place(cp) = expr else {
            return None;
        };
        let path = cp.plain_field_path()?;
        self.path_state.mem_units[alloc_id.0]
            .content
            .values
            .get(&(view_ty, path))
            .cloned()
    }

    /// Set align invariant on the target value.
    fn set_align_for_value(&mut self, property: &Property<'tcx>, mut val: VmValue<'tcx>) {
        if let Some(PropertyArg::Ty(ty)) = property.args().get(1) {
            let align = self.align_sym(*ty);
            let align_u64 = align.simplify().as_u64();
            if align_u64 != Some(1) {
                val.facts.align_n = Some(align.clone());
                // For a *concrete* alignment, also record `term % align == 0` as a
                // path condition.  `align_n` is a value invariant that pointer
                // arithmetic (`ptr.add(n)`) drops, but the alignment fact itself
                // persists: a downstream `Align(p, T)` on `p = ptr.add(n)` can then
                // combine `term % align == 0` with the `n % align == 0` mask fact to
                // prove `p % align == 0`.  (A symbolic `align_T` is skipped — the
                // non-linear `% align_T` is not decidable, so `align_n` alone is
                // used for that case.)
                if align_u64.is_some()
                    && let Some(condition) =
                        AddressPredicate::ALIGNED.evaluate(self, &val.z3_term, Some(&align))
                {
                    self.push_path_constraint(condition);
                }
            }
        }
        self.set_contract_target_value(property, val);
    }

    /// Set init invariant on the target value and its allocation.
    fn set_init_for_value(&mut self, property: &Property<'tcx>, val: VmValue<'tcx>) {
        // `Init(p, MaybeUninit<T>, n)` reduces to `Typed(p, MaybeUninit<T>)`: the
        // content carries no validity invariant, so there is nothing to mark
        // initialized — the `Init ⇒ Typed` subsumption records the element type.
        let is_maybe_uninit = property
            .try_type_arg_at(1)
            .map(crate::def_ids::strips_to_maybe_uninit)
            .unwrap_or(false);
        if is_maybe_uninit {
            return;
        }
        let field = self.contract_field_path(property);
        let prefix = property.try_type_arg_at(1).zip(
            property
                .args()
                .get(2)
                .and_then(|arg| self.resolve_contract_count(arg)),
        );
        if let Some(prov) = &val.provenance {
            let partial = prefix.as_ref().is_some_and(|(elem, count)| {
                self.has_partial_init_bound(prov.alloc_id, &val, *elem, count)
            });
            self.content_mut(prov.alloc_id).facts.init = !partial;
            // Retain the declared prefix for bytewise copies of buffers whose
            // capacity can exceed their initialized length (for example Vec).
            if prov.offset.simplify().as_u64() == Some(0)
                && let Some((elem, count)) = prefix.clone()
            {
                self.content_mut(prov.alloc_id).copied_prefix = Some((elem, count));
            }
        }
        if let Some((local, path)) = field {
            let existing = if path.is_empty() {
                self.local_value(local).cloned()
            } else {
                self.field_value(local, &path).cloned()
            };
            if let Some(mut existing) = existing {
                if prefix.as_ref().is_some_and(|(elem, count)| {
                    existing
                        .provenance_alloc_id()
                        .is_some_and(|id| self.has_partial_init_bound(id, &existing, *elem, count))
                }) {
                    existing.facts.init = true;
                } else {
                    self.mark_initialized(&mut existing);
                }
                if path.is_empty() {
                    self.set_local(local, existing);
                } else {
                    self.set_field_value(local, path, existing);
                }
            }
        }
    }

    /// Set owning invariant on the target value.
    fn set_owning_for_value(&mut self, val: VmValue<'tcx>) {
        if let Some(prov) = &val.provenance {
            self.alloc_mut(prov.alloc_id).owning = Some(val.z3_term.clone());
            let partial = self
                .content(prov.alloc_id)
                .copied_prefix
                .as_ref()
                .is_some_and(|(elem, count)| {
                    self.has_partial_init_bound(prov.alloc_id, &val, *elem, count)
                });
            if !partial {
                self.content_mut(prov.alloc_id).facts.init = true;
            }
        }
    }

    fn for_each_target_alloc(&self, property: &Property<'tcx>) -> Option<AllocId> {
        property.for_each()?;
        self.contract_target_value(property)?.provenance_alloc_id()
    }

    /// Record the alignment guaranteed for every pointer element in the contents.
    fn record_for_each_align(&mut self, property: &Property<'tcx>) {
        let Some(ty) = property.try_type_arg_at(1) else {
            return;
        };
        let Some(alloc_id) = self.for_each_target_alloc(property) else {
            return;
        };
        self.content_mut(alloc_id).element_facts.aligned_ty = Some(ty);
    }

    /// Record the allocation capacity guaranteed for every pointer element.
    fn record_for_each_allocated(&mut self, property: &Property<'tcx>) {
        let Some(ty) = property.try_type_arg_at(1) else {
            return;
        };
        let count = property
            .args()
            .get(2)
            .and_then(|a| self.resolve_contract_count(a))
            .unwrap_or_else(|| self.int(1));
        let Some(alloc_id) = self.for_each_target_alloc(property) else {
            return;
        };
        self.content_mut(alloc_id).element_facts.allocated = Some((ty, count));
    }

    /// Record trusted ownership for every pointer element in the contents.
    fn record_for_each_owning(&mut self, property: &Property<'tcx>) {
        let Some(alloc_id) = self.for_each_target_alloc(property) else {
            return;
        };
        self.content_mut(alloc_id).element_facts.own_pointees = true;
    }
    /// Read the actual strong counter in an `RcInner` or `ArcInner` allocation.
    /// An unmaterialized header is unknown; counting visible owners is not a
    /// substitute because other owners may exist outside this path.
    fn strong_ref_count_field(
        &self,
        pointer: &VmValue<'tcx>,
        owner_ty: Ty<'tcx>,
    ) -> Option<(AllocId, Ty<'tcx>, Vec<usize>, Int)> {
        let TyKind::Adt(owner, args) = owner_ty.peel_refs().kind() else {
            return None;
        };
        let is_rc = type_ids::is_std_rc(owner.did());
        if !is_rc && !type_ids::is_std_arc(owner.did()) {
            return None;
        }
        let ptr_field = owner.non_enum_variant().fields.iter().next()?;
        let ptr_ty = mir_utils::field_ty(self.tcx, ptr_field, args);
        let inner_ty = self.transparent_struct_ptr_pointee(ptr_ty)?;
        let inner_adt = inner_ty.ty_adt_def()?;
        let strong_field = inner_adt
            .non_enum_variant()
            .fields
            .iter()
            .position(|field| field.name.as_str() == "strong")?;
        let count_path = if is_rc {
            vec![strong_field, 0, 0]
        } else {
            vec![strong_field]
        };
        let alloc_id = self.root_alloc(pointer.provenance_alloc_id()?);
        if self.alloc(alloc_id).dead {
            return None;
        }
        let pointee_ty = mir_utils::pointee_ty(pointer.ty)?;
        let generic_pointee = matches!(pointee_ty.kind(), TyKind::Param(_))
            || matches!(pointee_ty.kind(), TyKind::Adt(_, args)
                if args.types().any(|ty| matches!(ty.kind(), TyKind::Param(_))));
        let mut counts =
            self.content(alloc_id)
                .values
                .iter()
                .filter_map(|((view_ty, path), value)| {
                    let TyKind::Adt(view_adt, view_args) = view_ty.kind() else {
                        return None;
                    };
                    let matching_pointee = if generic_pointee {
                        view_args
                            .first()
                            .and_then(|arg| arg.as_type())
                            .is_some_and(|ty| !matches!(ty.kind(), TyKind::Param(_)))
                    } else {
                        view_ty == &pointee_ty
                            || view_args.first().and_then(|arg| arg.as_type()) == Some(pointee_ty)
                    };
                    (path == &count_path && view_adt.did() == inner_adt.did() && matching_pointee)
                        .then_some((*view_ty, path.clone(), value.z3_term.clone()))
                });
        let count = counts.next()?;
        counts
            .next()
            .is_none()
            .then_some((alloc_id, count.0, count.1, count.2))
    }

    /// Resolve a named or numbered field path against a materialized header view.
    pub(super) fn named_field_path(
        &self,
        mut ty: Ty<'tcx>,
        fields: &[impl AsRef<str>],
    ) -> Option<Vec<usize>> {
        let mut path = Vec::with_capacity(fields.len());
        for field in fields {
            let field = field.as_ref();
            let TyKind::Adt(adt, args) = ty.kind() else {
                return None;
            };
            if adt.is_enum() {
                return None;
            }
            let index = field.parse::<usize>().ok().or_else(|| {
                adt.non_enum_variant()
                    .fields
                    .iter()
                    .position(|candidate| candidate.name.as_str() == field)
            })?;
            let field_def = adt.non_enum_variant().fields.iter().nth(index)?;
            path.push(index);
            ty = mir_utils::field_ty(self.tcx, field_def, args);
        }
        Some(path)
    }

    /// Locate the header type reached through an owner's raw pointer field.
    fn owner_header_ty(&self, mut ty: Ty<'tcx>) -> Option<Ty<'tcx>> {
        for index in self.container_ptr_field(ty)? {
            let TyKind::Adt(adt, args) = ty.kind() else {
                return None;
            };
            let field = adt.non_enum_variant().fields.iter().nth(index)?;
            ty = mir_utils::field_ty(self.tcx, field, args);
        }
        self.transparent_struct_ptr_pointee(ty)
            .or_else(|| mir_utils::pointee_ty(ty))
    }

    /// Read the explicit count field from the pointer's backing allocation.
    pub(crate) fn strong_ref_count_at(
        &self,
        pointer: &VmValue<'tcx>,
        owner_ty: Ty<'tcx>,
        fields: &[String],
    ) -> Option<Int> {
        if let Some(owner) = owner_ty.peel_refs().ty_adt_def()
            && (type_ids::is_std_rc(owner.did()) || type_ids::is_std_arc(owner.did()))
        {
            let (_, view_ty, path, count) = self.strong_ref_count_field(pointer, owner_ty)?;
            return (self.named_field_path(view_ty, fields)? == path).then_some(count);
        }
        let alloc_id = self.root_alloc(pointer.provenance_alloc_id()?);
        if self.alloc(alloc_id).dead {
            return None;
        }
        let header_ty = self.owner_header_ty(owner_ty)?;
        let header = header_ty.ty_adt_def()?;
        let mut counts =
            self.content(alloc_id)
                .values
                .iter()
                .filter_map(|((view_ty, path), value)| {
                    let matching_header = view_ty
                        .ty_adt_def()
                        .is_some_and(|adt| adt.did() == header.did());
                    let matching_path =
                        self.named_field_path(*view_ty, fields).as_deref() == Some(path.as_slice());
                    (matching_header && matching_path).then_some(value.z3_term.clone())
                });
        let count = counts.next()?;
        counts.next().is_none().then_some(count)
    }

    /// Locate owner pointer fields inside a local or a struct field of that local.
    fn owner_ptr_paths(
        &self,
        ty: Ty<'tcx>,
        owner: DefId,
        prefix: Vec<usize>,
        depth: usize,
        out: &mut Vec<Vec<usize>>,
    ) {
        if ty.ty_adt_def().is_some_and(|adt| adt.did() == owner) {
            if let Some(mut path) = self.container_ptr_field(ty) {
                let mut full = prefix;
                full.append(&mut path);
                out.push(full);
            }
            return;
        }
        if depth >= 4 {
            return;
        }
        match ty.kind() {
            TyKind::Adt(adt, args) if !adt.is_enum() => {
                for (index, field) in adt.non_enum_variant().fields.iter().enumerate() {
                    let mut path = prefix.clone();
                    path.push(index);
                    self.owner_ptr_paths(
                        mir_utils::field_ty(self.tcx, field, args),
                        owner,
                        path,
                        depth + 1,
                        out,
                    );
                }
            }
            TyKind::Tuple(fields) => {
                for (index, field) in fields.iter().enumerate() {
                    let mut path = prefix.clone();
                    path.push(index);
                    self.owner_ptr_paths(field, owner, path, depth + 1, out);
                }
            }
            _ => {}
        }
    }

    /// Count materialized owner slots in the caller and its inlined frames.
    pub(crate) fn rc_owner_count(&self, pointer: &VmValue<'tcx>, owner: DefId) -> Option<Int> {
        let root = self.root_alloc(pointer.provenance_alloc_id()?);
        let mut slots = FxHashSet::default();
        let frames = std::iter::once(&self.path_state.current_frame).chain(
            self.path_state
                .caller_frames
                .iter()
                .map(|saved| &saved.frame),
        );
        for frame in frames {
            for (&local, &slot) in &frame.local_alloc {
                if self.alloc(slot).dead {
                    continue;
                }
                let ty = self.frame_local_ty(frame, local);
                let mut paths = Vec::new();
                self.owner_ptr_paths(ty, owner, Vec::new(), 0, &mut paths);
                for path in paths {
                    let Some(value) = self.load_value(slot, ty, &path) else {
                        continue;
                    };
                    if value
                        .provenance_alloc_id()
                        .is_some_and(|id| self.root_alloc(id) == root)
                    {
                        slots.insert((slot, path));
                    }
                }
            }
        }
        Some(self.int(slots.len() as u64))
    }

    /// Update the materialized header when a shared owner is dropped.
    pub(crate) fn decrement_strong_ref_count(
        &mut self,
        pointer: &VmValue<'tcx>,
        owner_ty: Ty<'tcx>,
    ) {
        let Some((alloc_id, view_ty, path, count)) = self.strong_ref_count_field(pointer, owner_ty)
        else {
            return;
        };
        let Some(mut value) = self.load_value(alloc_id, view_ty, &path).cloned() else {
            return;
        };
        value.z3_term = &count - self.int(1);
        self.store_value(alloc_id, view_ty, path, value);
    }

    /// Resolve a contract place already bound to this frame's locals.
    pub(crate) fn bound_contract_place_value(
        &self,
        place: &ContractPlace,
    ) -> Option<VmValue<'tcx>> {
        let local = place.base.to_local();
        if place.projections.is_empty() {
            return self.local_value(local).cloned();
        }
        let mut fields = Vec::new();
        for (position, projection) in place.projections.iter().enumerate() {
            match projection {
                ContractProjection::Deref => return None,
                ContractProjection::Field { index } => fields.push(*index),
                ContractProjection::Downcast {
                    variant_index,
                    field_index,
                    ..
                } => {
                    let container = if fields.is_empty() {
                        self.local_value(local)
                    } else {
                        self.field_value(local, &fields)
                    }?;
                    let target = self.variant_discriminant_term(
                        container.ty,
                        VariantIdx::from_usize(*variant_index),
                    )?;
                    if position + 1 != place.projections.len() {
                        if !self.path_implies(&container.discriminant()?.eq(&target)) {
                            return None;
                        }
                        fields.push(*field_index);
                        continue;
                    }
                    if container
                        .discriminant()
                        .is_some_and(|discr| discr.eq(&target).simplify().as_bool() == Some(false))
                    {
                        return None;
                    }
                    fields.push(*field_index);
                    return self
                        .field_value(local, &fields)
                        .cloned()
                        .or_else(|| container.nonzero_payload(*variant_index, *field_index))
                        .or_else(|| {
                            (*field_index == 0)
                                .then(|| {
                                    self.transparent_enum_payload_value(container, *variant_index)
                                })
                                .flatten()
                        });
                }
                ContractProjection::ForEach => {
                    return if fields.is_empty() {
                        self.local_value(local).cloned()
                    } else {
                        self.field_value(local, &fields).cloned()
                    };
                }
            }
        }
        self.field_value(local, &fields).cloned()
    }

    fn eval_contract_fact_tree(&self, expr: &ContractExpr<'tcx>) -> Option<Int> {
        match expr {
            ContractExpr::Const(value) => Some(super::integer::u128_term(*value)),
            ContractExpr::Binary { op, lhs, rhs } => {
                let left = self.eval_contract_fact_tree(lhs)?;
                let right = self.eval_contract_fact_tree(rhs)?;
                self.contract_binary_term(*op, &left, &right)
            }
            ContractExpr::Unary { op, expr } => {
                let value = self.eval_contract_fact_tree(expr)?;
                Some(self.contract_unary_term(*op, &value))
            }
            _ => self.eval_contract_expr_simple_leaf(expr),
        }
    }

    pub(crate) fn eval_contract_expr_simple(&self, expr: &ContractExpr<'tcx>) -> Option<Int> {
        self.eval_contract_fact_tree(expr)
    }

    fn eval_contract_expr_simple_leaf(&self, expr: &ContractExpr<'tcx>) -> Option<Int> {
        match expr {
            ContractExpr::StrongRefCount { ptr, field_path } => {
                let ContractExpr::Place(place) = ptr.as_ref() else {
                    return None;
                };
                let owner_ty = self.frame_body().local_decls[place.base.to_local()].ty;
                let pointer = self.bound_contract_place_value(place)?;
                self.strong_ref_count_at(&pointer, owner_ty, field_path)
            }
            ContractExpr::RcOwnerCount { ptr, owner } => {
                let ContractExpr::Place(place) = ptr.as_ref() else {
                    return None;
                };
                let pointer = self.bound_contract_place_value(place)?;
                self.rc_owner_count(&pointer, *owner)
            }
            ContractExpr::SizeOf(ty) => Some(self.contract_size_of(*ty)),
            ContractExpr::Place(cp) => {
                if let Some(value) = self.bound_contract_place_value(cp) {
                    return Some(value.z3_term);
                }
                let path = cp.plain_field_path()?;
                if path.is_empty() {
                    return None;
                }
                let local = cp.base.to_local();
                let base_val = self.local_value(local)?;
                let alloc_id = base_val.provenance_alloc_id()?;
                let view_ty = mir_utils::pointee_ty(base_val.ty).unwrap_or(base_val.ty);
                self.content(alloc_id)
                    .values
                    .get(&(view_ty, path))
                    .map(|value| value.z3_term.clone())
            }
            ContractExpr::Len(inner, method) => {
                let val = self.eval_contract_expr_simple_value(inner)?;
                let local = match &**inner {
                    ContractExpr::Place(cp) if cp.projections.is_empty() => {
                        Some(cp.base.to_local())
                    }
                    _ => None,
                };
                if let Some(method) = method {
                    if let Some(result) =
                        self.eval_contract_method(*method, val.clone(), local, Vec::new())
                    {
                        return Some(result);
                    }
                }
                if let Some(term) = local.and_then(|local| {
                    if method.is_none() {
                        self.std_iter_remaining(local)
                    } else {
                        self.std_slice_iter_len(local)
                    }
                }) {
                    return Some(term);
                }
                if self.is_local_adt_receiver(&val) {
                    return None;
                }
                self.len_from_value(&val)
            }
            ContractExpr::MethodCall {
                receiver,
                method,
                args,
            } => {
                let value = self.eval_contract_expr_simple_value(receiver)?;
                let local = match receiver.as_ref() {
                    ContractExpr::Place(cp) => Some(cp.base.to_local()),
                    _ => None,
                };
                let args = args
                    .iter()
                    .map(|arg| self.eval_contract_fact_tree(arg))
                    .collect::<Option<Vec<_>>>()?;
                self.eval_contract_method(*method, value, local, args)
            }
            ContractExpr::ConstParam { index, .. } => {
                self.symbolic_const_generic(*index).map(|(term, _)| term)
            }
            _ => None,
        }
    }

    fn eval_contract_expr_simple_value(&self, expr: &ContractExpr<'tcx>) -> Option<VmValue<'tcx>> {
        match expr {
            ContractExpr::Place(cp) => match cp.base {
                PlaceBase::Local(_) => self.bound_contract_place_value(cp),
                _ => None,
            },
            _ => None,
        }
    }

    pub(crate) fn is_local_adt_receiver(&self, value: &VmValue<'tcx>) -> bool {
        let ty = mir_utils::pointee_ty(value.ty).unwrap_or(value.ty);
        matches!(ty.kind(), TyKind::Adt(adt, _) if adt.did().as_local().is_some())
    }

    /// A binary contract operator. Assumed facts and checked obligations both
    /// use it, so the same expression gives the same term on both sides.
    pub(crate) fn contract_binary_term(&self, op: BinOp, left: &Int, right: &Int) -> Option<Int> {
        match op {
            BinOp::Div | BinOp::Rem => {
                if !self.path_implies(&right.eq(&self.int(0)).not()) {
                    return None;
                }
                let quotient = left.div(right);
                if matches!(op, BinOp::Div) {
                    return Some(quotient);
                }
                Some(Int::sub(&[left, &Int::mul(&[&quotient, right])]))
            }
            _ => crate::solver::numeric::arithmetic(op, left, right),
        }
    }

    pub(crate) fn contract_unary_term(&self, op: UnaryOp, value: &Int) -> Int {
        match op {
            UnaryOp::Not => value.eq(&self.int(0)).ite(&self.int(1), &self.int(0)),
            UnaryOp::Neg => Int::sub(&[&self.int(0), value]),
        }
    }

    /// Assert declared and JSON invariants of a valid input or modeled result.
    pub(crate) fn assert_value_invariants(&mut self, destination: Local) {
        if self.path_state.inline.inline_truncated {
            return;
        }
        let Some(result) = self.local_value(destination) else {
            return;
        };
        let ty = result.ty;
        let mut invariants = self.declared_invariants(ty);
        invariants.extend(get_type_invariants_from_json(
            self.tcx,
            ty,
            PlaceBase::Local(destination.as_usize()),
        ));
        self.assert_invariants_on_local(destination, invariants);
        self.assert_nested_bounded_init_invariants_for_value(destination, ty);
        self.assert_initialized_pointee_invariants(destination);
    }

    /// Establish the invariants of owned fields in a by-value input parameter.
    pub(crate) fn assert_nested_input_invariants(&mut self, local: Local, ty: Ty<'tcx>) {
        self.assert_owned_field_invariants(local, ty, &mut Vec::new());
    }

    fn assert_owned_field_invariants(
        &mut self,
        local: Local,
        ty: Ty<'tcx>,
        fields: &mut Vec<usize>,
    ) {
        let TyKind::Adt(adt, args) = ty.kind() else {
            return;
        };
        if fields.len() >= MAX_FIELD_DEPTH
            || !adt.is_struct()
            || lang_api::is_maybe_dangling_wrapper(self.tcx, adt.did())
        {
            return;
        }
        for (index, field) in adt.non_enum_variant().fields.iter().enumerate() {
            let field_ty = mir_utils::field_ty(self.tcx, field, args);
            if !matches!(field_ty.kind(), TyKind::Adt(inner, _) if inner.is_struct()) {
                continue;
            }
            fields.push(index);
            let invariants = get_type_invariants_from_json(
                self.tcx,
                field_ty,
                PlaceBase::Local(local.as_usize()),
            );
            if invariants.is_empty() {
                self.assert_owned_field_invariants(local, field_ty, fields);
            } else {
                self.assert_invariants_on_local_at(local, fields, invariants);
            }
            fields.pop();
        }
    }

    /// Return unconditional invariants that relate an allocation to its initialized prefix.
    pub(crate) fn bounded_init_invariants(&self, ty: Ty<'tcx>) -> Vec<Property<'tcx>> {
        let invariants = self.declared_invariants(ty);
        let has_pair = invariants
            .iter()
            .filter(|property| {
                property.kind() == Some(PropertyKind::Init) && property.args().len() >= 3
            })
            .filter_map(Property::target_place)
            .any(|place| {
                invariants.iter().any(|property| {
                    property.kind() == Some(PropertyKind::Allocated)
                        && property.args().len() >= 3
                        && property.target_place() == Some(place)
                })
            });
        if !has_pair {
            return Vec::new();
        }
        invariants.into_iter().filter(|property| {
            matches!(property, Property::Atom(atom) if atom.kind != PropertyKind::Alias)
        }).collect()
    }

    /// Whether this struct or one of its fields declares an initialized prefix.
    pub(crate) fn contains_bounded_init_invariants(&self, ty: Ty<'tcx>, depth: usize) -> bool {
        if depth >= MAX_FIELD_DEPTH {
            return false;
        }
        if !self.bounded_init_invariants(ty).is_empty() {
            return true;
        }
        let TyKind::Adt(adt, args) = ty.kind() else {
            return false;
        };
        adt.is_struct()
            && adt.non_enum_variant().fields.iter().any(|field| {
                self.contains_bounded_init_invariants(
                    mir_utils::field_ty(self.tcx, field, args),
                    depth + 1,
                )
            })
    }

    pub(crate) fn assert_nested_bounded_init_invariants_for_value(
        &mut self,
        local: Local,
        ty: Ty<'tcx>,
    ) {
        self.assert_nested_bounded_init_invariants(local, ty, &mut Vec::new());
    }

    /// The type of `local`, with the lifetimes of the signature if it is a
    /// parameter. MIR erases them.
    fn signature_ty(&self, local: Local) -> Ty<'tcx> {
        let index = local.as_usize();
        (1..=self.frame_body().arg_count)
            .contains(&index)
            .then(|| fn_arg_ty(self.tcx, self.current_def_id(), index - 1))
            .flatten()
            .unwrap_or(self.frame_body().local_decls[local].ty)
    }

    /// Establish allocation ranges before applying initialization guarantees.
    pub(crate) fn assert_invariants_on_local(
        &mut self,
        destination: Local,
        invariants: Vec<Property<'tcx>>,
    ) {
        self.assert_invariants_on_local_at(destination, &[], invariants);
    }

    fn assert_invariants_on_local_at(
        &mut self,
        destination: Local,
        fields: &[usize],
        mut invariants: Vec<Property<'tcx>>,
    ) {
        invariants.sort_by_key(|invariant| invariant.kind() == Some(PropertyKind::Init));
        let ty = self.signature_ty(destination);
        let struct_args =
            mir_utils::projected_field_ty(self.tcx, ty, fields).and_then(|ty| {
                match ty.peel_refs().kind_ref() {
                    TyKind::Adt(_, args) => Some(*args),
                    _ => None,
                }
            });
        for mut invariant in invariants {
            if let Some(args) = struct_args {
                instantiate_alive_regions(&mut invariant, args);
            }
            rebind_property_place_at(&mut invariant, destination, fields);
            self.assert_contract_fact(&invariant);
        }
    }

    fn assert_nested_bounded_init_invariants(
        &mut self,
        local: Local,
        ty: Ty<'tcx>,
        fields: &mut Vec<usize>,
    ) {
        if fields.len() >= MAX_FIELD_DEPTH {
            return;
        }
        let TyKind::Adt(adt, args) = ty.kind() else {
            return;
        };
        if !adt.is_struct() {
            return;
        }
        for (index, field) in adt.non_enum_variant().fields.iter().enumerate() {
            let field_ty = mir_utils::field_ty(self.tcx, field, args);
            fields.push(index);
            let invariants = self.bounded_init_invariants(field_ty);
            if !invariants.is_empty() {
                self.assert_invariants_on_local_at(local, fields, invariants);
            }
            self.assert_nested_bounded_init_invariants(local, field_ty, fields);
            fields.pop();
        }
    }

    /// Assert the unconditional `ensures` of `callee` after a call (see
    /// [`Self::assert_call_fact`]). A conditional clause needs its premise
    /// checked first, which verify does while it replays the path (see
    /// `verify/conditional_ensures.rs`).
    pub(crate) fn assert_call_postconditions(
        &mut self,
        callee: DefId,
        generic_args: Option<GenericArgsRef<'tcx>>,
        args: &[CallArgBinding],
        destination: Local,
    ) {
        let ensures = get_call_ensures(self.tcx, callee)
            .into_iter()
            .filter(|clause| !clause.has_entry_premise())
            .flat_map(|clause| clause.properties);
        for property in ensures {
            if !self.assert_call_fact(property, generic_args, args, destination) {
                self.record_unsupported(&format!(
                    "postcondition argument binding for {}",
                    self.tcx.def_path_str(callee)
                ));
            }
        }
    }

    /// Assert a property that a callee promises, after the call, in the caller
    /// state. `generic_args` are the generic arguments of the call, when they
    /// are known; they instantiate the contract types, such as `Self::Output`.
    /// Returns false, and adds nothing, if the property cannot be bound to the
    /// call's arguments and destination.
    pub(crate) fn assert_call_fact(
        &mut self,
        mut property: Property<'tcx>,
        generic_args: Option<GenericArgsRef<'tcx>>,
        args: &[CallArgBinding],
        destination: Local,
    ) -> bool {
        if let Some(generic_args) = generic_args {
            instantiate_call_property(self.tcx, self.current_def_id(), generic_args, &mut property);
        }
        if !bind_call_property(&mut property, args, destination) {
            return false;
        }
        property.set_contract_kind(ContractKind::Precond);
        self.assert_postcondition_fact(&property);
        true
    }
}
