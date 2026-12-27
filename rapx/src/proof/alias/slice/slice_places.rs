//! Flow-sensitive origins of slice pointers and of the slots that hold them.

use std::collections::{HashMap, HashSet};

use rustc_abi::{FieldIdx, VariantIdx};
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    AggregateKind, BinOp, Body, BorrowKind, CastKind, Local, Operand, Place, PlaceRef,
    ProjectionElem, RawPtrKind, Rvalue, TerminatorKind,
};
use rustc_middle::ty::{Mutability, Ty, TyCtxt, TyKind, adjustment::PointerCoercion};

use crate::analysis::dataflow::alias_tree::AliasTree;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::def_ids::{other_api, type_ids};
use crate::util::mir_utils::{self, LocalBindings, operand_mir_place};

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) enum Origin {
    #[default]
    Other,
    View,
    SliceStart,
    MaybeView,
    MaybeSliceStart,
}

impl Origin {
    fn uncertain(self) -> Self {
        match self {
            Self::View => Self::MaybeView,
            Self::SliceStart => Self::MaybeSliceStart,
            other => other,
        }
    }

    pub(super) fn is_view(self) -> bool {
        matches!(self, Self::View | Self::MaybeView)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Projection {
    Field(FieldIdx),
    Variant(VariantIdx),
    Element(u64),
    SymbolicElement(Local),
    AnyElement,
}

impl Projection {
    fn may_overlap(self, other: Self) -> bool {
        self == other
            || matches!(
                (self, other),
                (
                    Self::SymbolicElement(_) | Self::AnyElement,
                    Self::Element(_) | Self::SymbolicElement(_) | Self::AnyElement
                ) | (
                    Self::Element(_),
                    Self::SymbolicElement(_) | Self::AnyElement
                )
            )
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Storage {
    Local(Local),
    /// Allocation at this occurrence of a constructor on the path.
    Heap(usize),
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct Slot {
    storage: Storage,
    fields: Vec<Projection>,
}

impl Slot {
    fn local(local: Local) -> Self {
        Self {
            storage: Storage::Local(local),
            fields: Vec::new(),
        }
    }

    fn within(&self, prefix: &Self) -> bool {
        self.storage == prefix.storage && self.fields.starts_with(&prefix.fields)
    }

    fn may_be_within(&self, prefix: &Self) -> bool {
        self.fields.len() >= prefix.fields.len() && self.may_overlap(prefix)
    }

    fn may_overlap(&self, other: &Self) -> bool {
        self.storage == other.storage
            && self
                .fields
                .iter()
                .zip(&other.fields)
                .all(|(&left, &right)| left.may_overlap(right))
    }

    fn has_unknown_index(&self) -> bool {
        self.fields.contains(&Projection::AnyElement)
    }
}

#[derive(Clone)]
enum Value {
    Pointer(Origin),
    Borrow {
        target: Slot,
        uncertain: bool,
    },
    /// Pointer-bearing fields of an imprecisely resolved value.
    MaybeBorrowed {
        targets: Vec<Slot>,
        contains_view: bool,
        contains_slice_start: bool,
    },
}

enum Resolved {
    Slot(Slot),
    Pointee(Origin),
    UnknownProjection(Slot),
    UnknownDeref(Slot),
}

type Address = ((Local, Vec<usize>), i128);

pub(super) struct SlicePlaces<'a> {
    tree: &'a AliasTree,
    bindings: &'a LocalBindings,
    slice_start: Option<&'a Address>,
    values: HashMap<Slot, Value>,
    exposed: HashSet<Slot>,
}

impl<'a> SlicePlaces<'a> {
    pub(super) fn new(
        tree: &'a AliasTree,
        bindings: &'a LocalBindings,
        slice_start: Option<&'a Address>,
    ) -> Self {
        Self {
            tree,
            bindings,
            slice_start,
            values: HashMap::new(),
            exposed: HashSet::new(),
        }
    }

    pub(super) fn has_slice_start(&self, place: PlaceRef<'_>) -> bool {
        self.slice_start.is_some_and(|address| {
            Some(address) == self.tree.resolve_pointer_address(place).as_ref()
        })
    }

    fn resolve(&self, place: PlaceRef<'_>) -> Resolved {
        let mut slot = Slot::local(place.local);
        for projection in place.projection {
            match *projection {
                ProjectionElem::Deref => match self.values.get(&slot) {
                    Some(Value::Borrow {
                        target,
                        uncertain: false,
                    }) if !self.is_exposed(&slot) => {
                        slot = target.clone();
                    }
                    Some(Value::Pointer(origin)) => return Resolved::Pointee(*origin),
                    _ => return Resolved::UnknownDeref(slot),
                },
                ProjectionElem::Field(field, _) => slot.fields.push(Projection::Field(field)),
                ProjectionElem::Downcast(_, variant) => {
                    slot.fields.push(Projection::Variant(variant))
                }
                ProjectionElem::ConstantIndex {
                    offset,
                    from_end: false,
                    ..
                } => {
                    slot.fields.push(Projection::Element(offset));
                }
                ProjectionElem::Index(index) => {
                    let element = self
                        .tree
                        .local_constant(index)
                        .and_then(|n| u64::try_from(n).ok())
                        .map(Projection::Element)
                        .unwrap_or_else(|| {
                            if self.bindings.is_stable(index, &[]) {
                                Projection::SymbolicElement(self.tree.index_root(index))
                            } else {
                                Projection::AnyElement
                            }
                        });
                    slot.fields.push(element);
                }
                _ => return Resolved::UnknownProjection(slot),
            }
        }
        Resolved::Slot(slot)
    }

    fn is_exposed(&self, slot: &Slot) -> bool {
        self.exposed.iter().any(|item| slot.may_overlap(item))
    }

    pub(super) fn pointer_origin(&self, place: PlaceRef<'_>) -> Origin {
        match self.resolve(place) {
            Resolved::Slot(slot) => match self.values.get(&slot) {
                Some(Value::Pointer(origin)) => *origin,
                _ => self.possible_slot_origin(&slot),
            },
            Resolved::UnknownProjection(slot) | Resolved::UnknownDeref(slot) => {
                self.possible_slot_origin(&slot)
            }
            Resolved::Pointee(_) => Origin::Other,
        }
    }

    pub(super) fn access_origin(&self, place: PlaceRef<'_>) -> Origin {
        match self.resolve(place) {
            Resolved::Pointee(origin) => origin,
            Resolved::UnknownDeref(slot) => self.slot_view_use(&slot).uncertain(),
            _ => Origin::Other,
        }
    }

    /// Taking an address only reads through earlier dereferences that load another pointer.
    pub(super) fn address_use(&self, place: PlaceRef<'_>) -> Origin {
        let mut possible = Origin::Other;
        for (prefix, projection) in place.iter_projections() {
            if matches!(projection, ProjectionElem::Deref) {
                match self.access_origin(prefix) {
                    Origin::View => return Origin::View,
                    Origin::MaybeView => possible = Origin::MaybeView,
                    _ => {}
                }
            }
        }
        possible
    }

    pub(super) fn view_use(&self, place: PlaceRef<'_>) -> Origin {
        match self.resolve(place) {
            Resolved::Slot(slot) => self.slot_view_use(&slot),
            Resolved::Pointee(origin) => origin,
            Resolved::UnknownProjection(slot) | Resolved::UnknownDeref(slot) => {
                self.slot_view_use(&slot).uncertain()
            }
        }
    }

    fn possible_slot_origin(&self, slot: &Slot) -> Origin {
        let view = self.slot_view_use(slot).uncertain();
        if view.is_view() {
            return view;
        }
        if self.values.iter().any(|(field, value)| match value {
            Value::Pointer(Origin::SliceStart | Origin::MaybeSliceStart) => {
                field.may_be_within(slot)
            }
            Value::MaybeBorrowed {
                contains_slice_start: true,
                ..
            } => field.may_be_within(slot) || slot.may_be_within(field),
            _ => false,
        }) {
            return Origin::MaybeSliceStart;
        }
        Origin::Other
    }

    fn slot_view_use(&self, slot: &Slot) -> Origin {
        let mut possible = false;
        let mut visited = HashSet::new();
        let mut pending = vec![(slot, false)];
        while let Some((slot, uncertain)) = pending.pop() {
            if !visited.insert((slot, uncertain)) {
                continue;
            }
            for (field, value) in &self.values {
                if let Value::MaybeBorrowed {
                    targets,
                    contains_view,
                    ..
                } = value
                    && (slot.may_be_within(field) || field.may_be_within(slot))
                {
                    possible |= *contains_view;
                    pending.extend(targets.iter().map(|target| (target, true)));
                    continue;
                }
                if !field.may_be_within(slot) {
                    continue;
                }
                let uncertain = uncertain
                    || !field.within(slot)
                    || slot.has_unknown_index()
                    || self.is_exposed(field);
                match value {
                    Value::Pointer(Origin::View) if !uncertain => return Origin::View,
                    Value::Pointer(origin) => possible |= origin.is_view(),
                    Value::Borrow {
                        target,
                        uncertain: changed,
                    } => {
                        pending.push((target, uncertain || *changed || self.is_exposed(target)));
                    }
                    Value::MaybeBorrowed { .. } => {}
                }
            }
        }
        if possible {
            Origin::MaybeView
        } else {
            Origin::Other
        }
    }

    fn weaken(value: &mut Value) {
        match value {
            Value::Pointer(origin) => *origin = origin.uncertain(),
            Value::Borrow { uncertain, .. } => *uncertain = true,
            Value::MaybeBorrowed { .. } => {}
        }
    }

    fn overwrite(&mut self, target: &Slot) {
        self.values.retain(|field, value| {
            if field.within(target) && !target.has_unknown_index() {
                return false;
            }
            if field.may_overlap(target) {
                Self::weaken(value);
            }
            true
        });
    }

    fn store(&mut self, slot: Slot, mut value: Value) {
        if slot.has_unknown_index() {
            value = match value {
                Value::Pointer(origin) => Value::Pointer(origin.uncertain()),
                Value::Borrow { target, .. } => Value::MaybeBorrowed {
                    targets: vec![target],
                    contains_view: false,
                    contains_slice_start: false,
                },
                value @ Value::MaybeBorrowed { .. } => value,
            };
            // Different writes through unknown indices may target different elements.
            if let Some(previous) = self.values.get(&slot)
                && matches!(
                    value,
                    Value::Pointer(Origin::Other | Origin::MaybeSliceStart)
                )
                && matches!(previous, Value::Pointer(Origin::View | Origin::MaybeView))
            {
                return;
            }
        } else if self.is_exposed(&slot) {
            Self::weaken(&mut value);
        }
        self.values.insert(slot, value);
    }

    /// A write with an imprecise destination may replace some, but not all, of the old contents.
    fn store_possible<'v>(&mut self, slot: Slot, values: impl Iterator<Item = &'v Value>) {
        let mut targets = HashSet::new();
        let mut contains_view = false;
        let mut contains_slice_start = false;
        let mut merge = |value: &Value| match value {
            Value::Pointer(origin) => {
                contains_view |= origin.is_view();
                contains_slice_start |=
                    matches!(origin, Origin::SliceStart | Origin::MaybeSliceStart);
            }
            Value::Borrow { target, .. } => {
                targets.insert(target.clone());
            }
            Value::MaybeBorrowed {
                targets: existing,
                contains_view: view,
                contains_slice_start: start,
            } => {
                targets.extend(existing.iter().cloned());
                contains_view |= *view;
                contains_slice_start |= *start;
            }
        };
        if let Some(old) = self.values.get(&slot) {
            merge(old);
        }
        values.for_each(merge);
        for (field, value) in &mut self.values {
            if field.may_overlap(&slot) {
                Self::weaken(value);
            }
        }
        if contains_view || contains_slice_start || !targets.is_empty() {
            self.store(
                slot,
                Value::MaybeBorrowed {
                    targets: targets.into_iter().collect(),
                    contains_view,
                    contains_slice_start,
                },
            );
        }
    }

    fn expose(&mut self, slot: Slot) {
        for (field, value) in &mut self.values {
            if field.may_overlap(&slot) {
                Self::weaken(value);
            }
        }
        self.exposed.insert(slot);
    }

    pub(super) fn clear_local(&mut self, local: Local) {
        self.values
            .retain(|slot, _| slot.storage != Storage::Local(local));
        self.exposed
            .retain(|slot| slot.storage != Storage::Local(local));
    }

    fn borrowed_slots(&self, slot: &Slot) -> impl Iterator<Item = &Slot> {
        self.values
            .iter()
            .flat_map(move |(field, value)| match value {
                Value::Borrow { target, .. } if field.may_be_within(slot) => {
                    std::slice::from_ref(target)
                }
                Value::MaybeBorrowed { targets, .. }
                    if slot.may_be_within(field) || field.may_be_within(slot) =>
                {
                    targets
                }
                _ => &[],
            })
    }

    fn possible_targets(&self, place: PlaceRef<'_>) -> Vec<Slot> {
        match self.resolve(place) {
            Resolved::Slot(slot)
            | Resolved::UnknownProjection(slot)
            | Resolved::UnknownDeref(slot) => self.borrowed_slots(&slot).cloned().collect(),
            Resolved::Pointee(_) => Vec::new(),
        }
    }

    fn possible_borrow(&self, slot: &Slot) -> Option<Value> {
        let targets: Vec<_> = self.borrowed_slots(slot).cloned().collect();
        let contains_view = self.slot_view_use(slot).is_view();
        let contains_slice_start = self.possible_slot_origin(slot) == Origin::MaybeSliceStart;
        (!targets.is_empty() || contains_view || contains_slice_start).then_some(
            Value::MaybeBorrowed {
                targets,
                contains_view,
                contains_slice_start,
            },
        )
    }

    pub(super) fn apply_call<'tcx>(
        &mut self,
        tcx: TyCtxt<'tcx>,
        caller: DefId,
        body: &Body<'tcx>,
        terminator: &TerminatorKind<'tcx>,
        origin: Origin,
        position: usize,
    ) {
        let TerminatorKind::Call {
            func,
            args,
            destination,
            ..
        } = terminator
        else {
            return;
        };
        if mir_utils::dep_callee_def_id(func)
            .is_some_and(|callee| other_api::is_box_new(tcx, callee))
            && let Some(argument) = args.first()
            && let Resolved::Slot(owner) = self.resolve(destination.as_ref())
        {
            let target = Slot {
                storage: Storage::Heap(position),
                fields: Vec::new(),
            };
            let mut values = Vec::new();
            self.operand_values(
                &argument.node,
                argument.node.ty(body, tcx),
                tcx,
                target.clone(),
                &mut values,
            );
            self.overwrite(&owner);
            self.store(
                owner,
                Value::Borrow {
                    target,
                    uncertain: false,
                },
            );
            for (slot, value) in values {
                self.store(slot, value);
            }
            return;
        }
        let carries_view_arg = args.iter().any(|arg| {
            operand_mir_place(&arg.node)
                .is_some_and(|place| self.view_use(place.as_ref()).is_view())
        });
        if carries_view_arg {
            // The callee may move the view into a caller-owned slot through a writable argument.
            let slots: HashSet<_> = args
                .iter()
                .filter_map(|arg| {
                    let ty = arg.node.ty(body, tcx);
                    let (TyKind::Ref(_, inner, Mutability::Mut) | TyKind::RawPtr(inner, _)) =
                        ty.kind_ref()
                    else {
                        return None;
                    };
                    let place = operand_mir_place(&arg.node)?;
                    carries_view(tcx, *inner).then_some(place.as_ref())
                })
                .flat_map(|place| self.possible_targets(place))
                .collect();
            if !slots.is_empty()
                && !crate::analysis::dataflow::mir_effects::call_uses_only_argument_storage(
                    tcx, caller, func, args, true,
                )
            {
                for slot in slots {
                    self.store_possible(slot, std::iter::once(&Value::Pointer(Origin::MaybeView)));
                }
            }
        }
        if let Resolved::Slot(slot) = self.resolve(destination.as_ref()) {
            let ty = destination.ty(body, tcx).ty;
            let value = if matches!(
                origin,
                Origin::View | Origin::SliceStart | Origin::MaybeSliceStart
            ) {
                Some(Value::Pointer(origin))
            } else if carries_view(tcx, ty) {
                // A returned reference may identify a writable slot even before the slot holds a view.
                let targets: HashSet<_> = args
                    .iter()
                    .filter_map(|arg| operand_mir_place(&arg.node))
                    .flat_map(|place| self.possible_targets(place.as_ref()))
                    .collect();
                if targets.is_empty() {
                    (carries_view_arg || origin == Origin::MaybeView)
                        .then(|| unknown_view_value(ty))
                } else {
                    Some(Value::MaybeBorrowed {
                        targets: targets.into_iter().collect(),
                        contains_view: carries_view_arg || origin == Origin::MaybeView,
                        contains_slice_start: false,
                    })
                }
            } else {
                None
            };
            self.overwrite(&slot);
            if let Some(value) = value {
                self.store(slot, value);
            }
        }
    }

    fn operand_values<'tcx>(
        &self,
        operand: &Operand<'tcx>,
        ty: Ty<'tcx>,
        tcx: TyCtxt<'tcx>,
        target: Slot,
        values: &mut Vec<(Slot, Value)>,
    ) {
        let Some(place) = operand_mir_place(operand) else {
            return;
        };
        match self.resolve(place.as_ref()) {
            Resolved::Slot(slot) => {
                let before = values.len();
                for (field, value) in &self.values {
                    if field.may_be_within(&slot)
                        && (field.within(&slot) || !self.values.contains_key(&slot))
                    {
                        let mut dest = target.clone();
                        dest.fields
                            .extend_from_slice(&field.fields[slot.fields.len()..]);
                        let value = if matches!(value, Value::Borrow { .. })
                            && (matches!(
                                value,
                                Value::Borrow {
                                    uncertain: true,
                                    ..
                                }
                            ) || self.is_exposed(field)
                                || !field.within(&slot)
                                || slot.has_unknown_index())
                        {
                            self.possible_borrow(field)
                                .unwrap_or(Value::Pointer(Origin::Other))
                        } else {
                            let mut value = value.clone();
                            if !field.within(&slot) || slot.has_unknown_index() {
                                Self::weaken(&mut value);
                            }
                            value
                        };
                        if let Some((_, old)) = values.iter_mut().find(|(slot, _)| *slot == dest) {
                            if !matches!(old, Value::Pointer(Origin::View | Origin::MaybeView)) {
                                *old = value;
                            }
                        } else {
                            values.push((dest, value));
                        }
                    }
                }
                if values.len() == before {
                    if self.has_slice_start(place.as_ref()) {
                        values.push((target, Value::Pointer(Origin::SliceStart)));
                    } else if carries_view(tcx, ty) {
                        let targets: Vec<_> = self.borrowed_slots(&slot).cloned().collect();
                        let contains_view = self.slot_view_use(&slot).is_view();
                        if !targets.is_empty() {
                            values.push((
                                target,
                                Value::MaybeBorrowed {
                                    targets,
                                    contains_view,
                                    contains_slice_start: false,
                                },
                            ));
                        } else if contains_view {
                            values.push((target, unknown_view_value(ty)));
                        }
                    }
                }
            }
            Resolved::UnknownProjection(slot) | Resolved::UnknownDeref(slot) => {
                if carries_view(tcx, ty)
                    && let Some(value) = self.possible_borrow(&slot)
                {
                    values.push((target, value));
                } else if self.possible_slot_origin(&slot) == Origin::MaybeSliceStart
                    && matches!(ty.kind(), TyKind::RawPtr(..))
                {
                    values.push((target, Value::Pointer(Origin::MaybeSliceStart)));
                }
            }
            Resolved::Pointee(_) => {}
        }
    }

    pub(super) fn assign<'tcx>(
        &mut self,
        tcx: TyCtxt<'tcx>,
        body: &Body<'tcx>,
        target: &Place<'tcx>,
        value: &Rvalue<'tcx>,
    ) {
        let (target, possible) = match self.resolve(target.as_ref()) {
            Resolved::Slot(slot) => (slot, None),
            Resolved::UnknownProjection(slot) => (slot.clone(), Some(vec![slot])),
            Resolved::UnknownDeref(slot) => {
                let targets: Vec<_> = self.borrowed_slots(&slot).cloned().collect();
                if targets.is_empty() {
                    return;
                }
                (slot, Some(targets))
            }
            Resolved::Pointee(_) => return,
        };
        let mut values = Vec::new();
        match value {
            Rvalue::Use(operand, ..)
            | Rvalue::Cast(
                CastKind::PtrToPtr | CastKind::PointerCoercion(PointerCoercion::Unsize, _),
                operand,
                _,
            ) => {
                self.operand_values(
                    operand,
                    operand.ty(body, tcx),
                    tcx,
                    target.clone(),
                    &mut values,
                );
            }
            Rvalue::Cast(CastKind::BoxDerefTransmute, operand, _) => {
                let is_box = |place: PlaceRef<'tcx>| matches!(place.ty(body, tcx).ty.kind(), TyKind::Adt(adt, _) if type_ids::is_std_box(adt.did()));
                if let Some(place) = operand_mir_place(operand) {
                    // MIR exposes the allocation pointer through an internal field of the Box.
                    let owner = place
                        .iter_projections()
                        .map(|(prefix, _)| prefix)
                        .chain(std::iter::once(place.as_ref()))
                        .filter(|&prefix| is_box(prefix))
                        .last();
                    if let Some(owner) = owner
                        && let Resolved::Slot(slot) = self.resolve(owner)
                    {
                        let value = match self.values.get(&slot) {
                            Some(value @ (Value::Borrow { .. } | Value::MaybeBorrowed { .. })) => {
                                Some(value.clone())
                            }
                            _ => self.possible_borrow(&slot),
                        };
                        values.extend(value.map(|value| (target.clone(), value)));
                    }
                }
            }
            Rvalue::Ref(_, _, referent) | Rvalue::RawPtr(_, referent) => {
                let source = match self.resolve(referent.as_ref()) {
                    Resolved::Slot(slot) => {
                        if matches!(
                            value,
                            Rvalue::Ref(_, BorrowKind::Mut { .. }, _)
                                | Rvalue::RawPtr(RawPtrKind::Mut | RawPtrKind::Const, _)
                        ) {
                            self.expose(slot.clone());
                        }
                        Some(Value::Borrow {
                            target: slot,
                            uncertain: false,
                        })
                    }
                    Resolved::Pointee(origin) if origin.is_view() => Some(Value::Pointer(origin)),
                    Resolved::UnknownProjection(slot) | Resolved::UnknownDeref(slot) => {
                        self.possible_borrow(&slot)
                    }
                    _ => None,
                };
                values.extend(source.map(|source| (target.clone(), source)));
            }
            Rvalue::BinaryOp(BinOp::Offset, args) => {
                if let Some(place) = operand_mir_place(&args.0) {
                    let origin = self.pointer_origin(place.as_ref());
                    if origin.is_view() {
                        values.push((target.clone(), Value::Pointer(origin)));
                    }
                }
            }
            Rvalue::Repeat(operand, length) => {
                let length = length.try_to_target_usize(tcx);
                if let Some(length) =
                    length.filter(|&n| n <= crate::limit::MAX_EXACT_RANGE_REPEAT as u64)
                {
                    for index in 0..length {
                        let mut dest = target.clone();
                        dest.fields.push(Projection::Element(index));
                        self.operand_values(operand, operand.ty(body, tcx), tcx, dest, &mut values);
                    }
                } else {
                    let mut dest = target.clone();
                    dest.fields.push(Projection::AnyElement);
                    self.operand_values(operand, operand.ty(body, tcx), tcx, dest, &mut values);
                }
            }
            Rvalue::Aggregate(kind, operands) => {
                for (field, operand) in operands.iter_enumerated() {
                    let mut dest = target.clone();
                    match **kind {
                        AggregateKind::Array(_) => dest
                            .fields
                            .push(Projection::Element(field.as_usize() as u64)),
                        AggregateKind::Tuple => dest.fields.push(Projection::Field(field)),
                        AggregateKind::Adt(id, variant, _, _, None)
                            if !tcx.adt_def(id).is_union() =>
                        {
                            if tcx.adt_def(id).is_enum() {
                                dest.fields.push(Projection::Variant(variant));
                            }
                            dest.fields.push(Projection::Field(field));
                        }
                        _ => continue,
                    }
                    self.operand_values(operand, operand.ty(body, tcx), tcx, dest, &mut values);
                }
            }
            _ => {}
        }
        if let Some(targets) = possible {
            for slot in targets {
                self.store_possible(slot, values.iter().map(|(_, value)| value));
            }
        } else {
            self.overwrite(&target);
            for (slot, value) in values {
                self.store(slot, value);
            }
        }
    }
}

fn unknown_view_value(ty: Ty<'_>) -> Value {
    if matches!(ty.kind(), TyKind::Ref(..) | TyKind::RawPtr(..)) {
        Value::Pointer(Origin::MaybeView)
    } else {
        Value::MaybeBorrowed {
            targets: Vec::new(),
            contains_view: true,
            contains_slice_start: false,
        }
    }
}

fn carries_view<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    fn visit<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, seen: &mut HashSet<DefId>) -> bool {
        match ty.kind_ref() {
            TyKind::Ref(..) | TyKind::RawPtr(..) | TyKind::Param(_) => true,
            TyKind::Array(element, _) | TyKind::Slice(element) => visit(tcx, *element, seen),
            TyKind::Tuple(fields) => fields.iter().any(|ty| visit(tcx, ty, seen)),
            TyKind::Adt(adt, args) if type_ids::is_std_box(adt.did()) => {
                visit(tcx, args.type_at(0), seen)
            }
            TyKind::Adt(adt, args) => {
                if !seen.insert(adt.did()) {
                    // Nested instantiations of the same wrapper can still carry a reference.
                    return args.types().any(|ty| visit(tcx, ty, seen));
                }
                let carries = adt.all_fields().any(|field| {
                    visit(
                        tcx,
                        crate::util::mir_utils::field_ty(tcx, field, args),
                        seen,
                    )
                });
                seen.remove(&adt.did());
                carries
            }
            _ => false,
        }
    }

    visit(tcx, ty, &mut HashSet::new())
}
