//! Per-function alias *derivation* forest, used only for field-path resolution.
//!
//! Every pointer-bearing local is a node; an edge `parent ← child` records that
//! the child was derived from the parent (reborrow, raw-pointer cast, field
//! read), each edge carrying the field path (`self.node.ptr` → `[node, ptr]`).
//! [`AliasTree::resolve_local_to_root`] walks the forest to the root local,
//! concatenating field paths, which the escape/encapsulation analysis uses to
//! find *which* struct field a view came from.
//!
//! The view-vs-view (shared-XOR-mutable) aliasing check no longer lives here —
//! it is flow-sensitive and walks the VM's current locals + allocation `parent`
//! chain (`flow_xor_violation` in `vm/alias.rs`), so this static forest is not
//! consulted for live-value grouping.

use super::hazard as alias_hazard;
use crate::analysis::dataflow::pointer_flow::returned_raw_pointer_arg;
use crate::analysis::dataflow::pointer_offset::PointerOffsetDirection;
use crate::compat::MirTerminatorExt as _;
use crate::util::mir_utils;
use rustc_abi::{FieldIdx, VariantIdx};
use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{
        AggregateKind, BasicBlock, BinOp, Body, CastKind, Local, Operand, PlaceRef, ProjectionElem,
        Rvalue, StatementKind,
    },
    ty::{Ty, TyCtxt, TyKind},
};

/// A node identifier (index into [`AliasTree::nodes`]).
pub(crate) type TagId = usize;

#[derive(Clone, Copy, Debug)]
struct AliasBinding {
    tag: TagId,
    /// The pointer's source chain has no reassigned or address-taken bindings.
    stable: bool,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum AggregateProjection {
    Field(FieldIdx),
    Variant(VariantIdx),
    Element(u64),
}

#[derive(Clone, Copy, Debug)]
struct PointerAddress {
    tag: TagId,
    bytes: i128,
}

type AggregateFields = FxHashMap<Vec<AggregateProjection>, PointerAddress>;

#[derive(Default)]
struct BindingValues {
    uniform_copies: FxHashSet<Local>,
    constants: FxHashMap<Local, i128>,
    index_roots: FxHashMap<Local, Local>,
    unique_variants: FxHashMap<Local, FxHashSet<VariantIdx>>,
}

/// A single node in the alias forest.
#[derive(Clone, Debug)]
pub(crate) struct AliasNode {
    pub parent: Option<TagId>,
    /// Field projections (`ProjectionElem::Field` indices) from the parent's
    /// referent down to this pointer (e.g. `self.node.ptr` → `[node, ptr]`).
    /// Empty for whole-local pointers. Used by [`AliasTree::resolve_to_root`] to
    /// reconstruct the nested-field origin.
    pub fields: Vec<usize>,
    pub local: Local,
}

/// The per-function alias derivation forest.
#[derive(Clone, Debug)]
pub(crate) struct AliasTree {
    pub nodes: Vec<AliasNode>,
    /// The tag that `local` currently names (its most recent binding).
    tag_of_local: FxHashMap<Local, AliasBinding>,
    /// Raw-pointer tags by full field or element path in each aggregate.
    aggregate_fields: FxHashMap<Local, AggregateFields>,
    constants: FxHashMap<Local, i128>,
    index_roots: FxHashMap<Local, Local>,
    offset_pointers: FxHashMap<Local, PointerAddress>,
    unique_variants: FxHashMap<Local, FxHashSet<VariantIdx>>,
}

impl AliasTree {
    /// Build the derivation forest for `def_id` by scanning its MIR.
    ///
    /// Parameters and owned results are roots; every `target =
    /// <ref/cast/raw/copy> source` statement adds an edge from `source`'s tag to
    /// a new (or shared) tag for `target`. `StorageDead`/moves are *not* applied
    /// here — the forest is a static, block-order approximation used only for
    /// field-path resolution.
    pub(crate) fn build<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> Self {
        Self::build_with_return_depth(tcx, def_id, 5, None)
    }

    pub(crate) fn build_on_path(
        tcx: TyCtxt<'_>,
        def_id: DefId,
        path: &[BasicBlock],
        bindings: &mir_utils::LocalBindings,
    ) -> Self {
        Self::build_with_return_depth(tcx, def_id, 5, Some((path, bindings)))
    }

    fn build_with_return_depth<'tcx>(
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        depth: usize,
        path_bindings: Option<(&[BasicBlock], &mir_utils::LocalBindings)>,
    ) -> Self {
        let body = tcx.optimized_mir(def_id);
        let mut tree = AliasTree {
            nodes: Vec::new(),
            tag_of_local: FxHashMap::default(),
            aggregate_fields: FxHashMap::default(),
            constants: FxHashMap::default(),
            index_roots: FxHashMap::default(),
            offset_pointers: FxHashMap::default(),
            unique_variants: FxHashMap::default(),
        };
        let whole_body_bindings = (path_bindings.is_none()
            && body.local_decls.iter().any(|decl| decl.ty.is_raw_ptr()))
        .then(|| mir_utils::LocalBindings::collect(body));
        let path = path_bindings.map(|(path, _)| path);
        let bindings = path_bindings
            .map(|(_, bindings)| bindings)
            .or(whole_body_bindings.as_ref());
        let uniform_copies = bindings.map(|bindings| {
            let values = binding_values(tcx, body, bindings, path);
            tree.constants = values.constants;
            tree.index_roots = values.index_roots;
            tree.unique_variants = values.unique_variants;
            values.uniform_copies
        });
        let stable = |local: Local| {
            bindings.is_some_and(|bindings| bindings.is_stable(local, &[]))
                || uniform_copies
                    .as_ref()
                    .is_some_and(|copies| copies.contains(&local))
        };

        for local_index in 1..=body.arg_count {
            let local = Local::from_usize(local_index);
            let ty = body.local_decls[local].ty;
            if classify(ty).is_some() {
                tree.add(None, Vec::new(), local, stable(local));
            }
        }

        for index in path_blocks(body, path) {
            let block = &body.basic_blocks[index];
            for statement in &block.statements {
                let StatementKind::Assign(assign) = &statement.kind else {
                    continue;
                };
                let (target, rvalue) = assign.as_ref();
                if target.as_local().is_some()
                    && body.local_decls[target.local].ty.is_raw_ptr()
                    && stable(target.local)
                {
                    let address = match rvalue {
                        Rvalue::Use(operand, ..) | Rvalue::Cast(CastKind::PtrToPtr, operand, _) => {
                            operand
                                .place()
                                .and_then(|source| tree.pointer_address(source.as_ref()))
                        }
                        Rvalue::CopyForDeref(place) => tree.pointer_address(place.as_ref()),
                        Rvalue::BinaryOp(BinOp::Offset, operands) => tree.offset_address(
                            tcx,
                            def_id,
                            body,
                            &operands.0,
                            &operands.1,
                            (PointerOffsetDirection::Forward, false),
                        ),
                        _ => None,
                    };
                    if let Some(address) = address.filter(|address| address.bytes != 0) {
                        tree.offset_pointers.insert(target.local, address);
                    }
                }
                if let Some(bindings) = bindings
                    && target.as_local().is_some()
                    && is_aggregate(body.local_decls[target.local].ty)
                {
                    tree.record_aggregate(target.local, rvalue, bindings, body, tcx);
                }
                match rvalue {
                    // Copy/move of a *whole* pointer is the same tag, not a new
                    // node. A copy through a field projection (`_2 = (*self).next`)
                    // is a *derivation* (reads the raw field), so it falls through
                    // to the derivation arm below.
                    Rvalue::Use(Operand::Copy(place), ..)
                    | Rvalue::Use(Operand::Move(place), ..)
                    | Rvalue::CopyForDeref(place)
                        if field_projection(place).is_empty()
                            && tree.aggregate_field_tag(place.as_ref()).is_none() =>
                    {
                        if let Some(mut binding) = tree.tag_of_local.get(&place.local).copied() {
                            binding.stable &= target.as_local().is_some()
                                && !place.is_indirect()
                                && stable(target.local);
                            tree.tag_of_local.insert(target.local, binding);
                        }
                    }
                    // True derivation: reborrow (`&mut x`), raw-pointer creation
                    // (`addr_of!(x)`), cast (`&mut → *mut`, `*mut → *const`) and
                    // field read (`(*self).next`).
                    _ => {
                        if let Some(place) = mir_utils::rvalue_source_place(rvalue) {
                            let ty = body.local_decls[target.local].ty;
                            if ty.is_raw_ptr()
                                && target.as_local().is_some()
                                && matches!(
                                    rvalue,
                                    Rvalue::Use(..) | Rvalue::Cast(..) | Rvalue::CopyForDeref(..)
                                )
                                && let Some(parent) = tree.aggregate_field_tag(place.as_ref())
                                && stable(target.local)
                            {
                                tree.add(Some(parent), Vec::new(), target.local, true);
                            } else if let Some(binding) = tree.tag_of_local.get(&place.local)
                                && classify(ty).is_some()
                            {
                                let preserves_pointer = match rvalue {
                                    Rvalue::Cast(_, _, _) => place.as_local().is_some(),
                                    Rvalue::Ref(..) | Rvalue::RawPtr(..) => {
                                        matches!(&place.projection[..], [ProjectionElem::Deref])
                                    }
                                    _ => false,
                                };
                                tree.add(
                                    Some(binding.tag),
                                    field_projection(place),
                                    target.local,
                                    binding.stable
                                        && target.as_local().is_some()
                                        && preserves_pointer
                                        && stable(target.local),
                                );
                            }
                        }
                    }
                }
            }

            // An owned result is a fresh root. For pointer/reference results,
            // resolve the source argument from the callee MIR when available.
            if let rustc_middle::mir::TerminatorKind::Call {
                func,
                args,
                destination,
                ..
            } = &block.rapx_terminator().kind
            {
                let dest_local = destination.local;
                let dest_ty = body.local_decls[dest_local].ty;
                if destination.as_local().is_some()
                    && dest_ty.is_raw_ptr()
                    && stable(dest_local)
                    && let Some(callee) = mir_utils::dep_callee_def_id(func)
                    && let Some(source) = returned_raw_pointer_arg(tcx, callee)
                    && let Some(place) = args.get(source).and_then(|arg| arg.node.place())
                    && let Some(address) = tree.pointer_address(place.as_ref())
                {
                    tree.offset_pointers.insert(dest_local, address);
                    tree.add(Some(address.tag), Vec::new(), dest_local, true);
                    continue;
                }
                if dest_ty.is_raw_ptr()
                    && destination.as_local().is_some()
                    && stable(dest_local)
                    && let [base, count] = args.as_ref()
                    && let Some(callee) = mir_utils::dep_callee_def_id(func)
                    && let Some(operation) = raw_pointer_offset_method(tcx, callee)
                    && let Some(address) =
                        tree.offset_address(tcx, def_id, body, &base.node, &count.node, operation)
                {
                    tree.offset_pointers.insert(dest_local, address);
                }
                if let Some(bindings) = bindings
                    && depth > 0
                    && destination.as_local().is_some()
                    && is_aggregate(dest_ty)
                    && let Some(callee) = mir_utils::dep_callee_def_id(func)
                    && callee.is_local()
                    && tcx.is_mir_available(callee)
                {
                    tree.record_aggregate_return(
                        tcx,
                        callee,
                        depth - 1,
                        args,
                        dest_local,
                        bindings,
                    );
                }
                if let Some(is_owned) = classify(dest_ty) {
                    let destination_stable = destination.as_local().is_some() && stable(dest_local);
                    if is_owned {
                        tree.add(None, Vec::new(), dest_local, destination_stable);
                    } else if let Some(source_arg) = call_source_arg(tcx, func, args)
                        && let Some(place) = args[source_arg].node.place()
                        && let Some(binding) = tree.tag_of_local.get(&place.local)
                    {
                        tree.add(
                            Some(binding.tag),
                            field_projection(&place),
                            dest_local,
                            destination_stable
                                && binding.stable
                                && place.as_local().is_some()
                                && mir_utils::dep_callee_def_id(func)
                                    .and_then(|callee| returned_raw_pointer_arg(tcx, callee))
                                    == Some(source_arg),
                        );
                    }
                }
            }
        }

        tree
    }

    fn record_aggregate<'tcx>(
        &mut self,
        target: Local,
        rvalue: &Rvalue<'tcx>,
        bindings: &mir_utils::LocalBindings,
        body: &Body<'tcx>,
        tcx: TyCtxt<'tcx>,
    ) {
        use AggregateProjection::{Element, Field, Variant};

        let mut fields = AggregateFields::default();
        match rvalue {
            Rvalue::Aggregate(kind, operands) => {
                for (field, operand) in operands.iter_enumerated() {
                    if let Some(place) = mir_utils::operand_mir_place(operand) {
                        let prefix = match **kind {
                            AggregateKind::Tuple => vec![Field(field)],
                            AggregateKind::Array(_) => vec![Element(field.as_usize() as u64)],
                            AggregateKind::Adt(_, _, _, _, Some(_)) => continue,
                            AggregateKind::Adt(id, variant, ..) if tcx.adt_def(id).is_enum() => {
                                vec![Variant(variant), Field(field)]
                            }
                            AggregateKind::Adt(..) => vec![Field(field)],
                            _ => continue,
                        };
                        self.copy_aggregate_fields(
                            place.as_ref(),
                            place.ty(body, tcx).ty,
                            &prefix,
                            &mut fields,
                        );
                    }
                }
            }
            Rvalue::Use(operand, ..) => {
                if let Some(place) = mir_utils::operand_mir_place(operand) {
                    self.copy_aggregate_fields(
                        place.as_ref(),
                        place.ty(body, tcx).ty,
                        &[],
                        &mut fields,
                    );
                }
            }
            _ => return,
        }
        self.record_stable_fields(target, fields, bindings);
    }

    fn record_stable_fields(
        &mut self,
        target: Local,
        mut fields: AggregateFields,
        bindings: &mir_utils::LocalBindings,
    ) {
        fields.retain(|path, _| {
            let fields: Vec<_> = path
                .iter()
                .filter_map(|component| match component {
                    AggregateProjection::Field(field) => Some(*field),
                    _ => None,
                })
                .collect();
            bindings.is_stable(target, &fields)
                || matches!(path.first(), Some(AggregateProjection::Variant(variant))
                    if self.unique_variants.get(&target).is_some_and(|variants| variants.contains(variant)))
        });
        if !fields.is_empty() {
            self.aggregate_fields
                .entry(target)
                .or_default()
                .extend(fields);
        }
    }

    /// Translate a callee's returned fields back to the caller's argument tags.
    fn record_aggregate_return<'tcx>(
        &mut self,
        tcx: TyCtxt<'tcx>,
        callee: DefId,
        depth: usize,
        args: &[rustc_span::Spanned<Operand<'tcx>>],
        target: Local,
        bindings: &mir_utils::LocalBindings,
    ) {
        let callee_tree = Self::build_with_return_depth(tcx, callee, depth, None);
        let Some(fields) = callee_tree
            .aggregate_fields
            .get(&rustc_middle::mir::RETURN_PLACE)
        else {
            return;
        };
        let body = tcx.optimized_mir(callee);
        let returned = fields
            .iter()
            .filter_map(|(path, address)| {
                let (root, projection) = callee_tree.resolve_to_root(address.tag);
                let index = root.as_usize().checked_sub(1)?;
                if !projection.is_empty()
                    || index >= body.arg_count
                    || !body.local_decls[root].ty.is_raw_ptr()
                {
                    return None;
                }
                let place = mir_utils::operand_mir_place(&args.get(index)?.node)?;
                let input = self.pointer_address(place.as_ref())?;
                let bytes = input.bytes.checked_add(address.bytes)?;
                Some((
                    path.clone(),
                    PointerAddress {
                        tag: input.tag,
                        bytes,
                    },
                ))
            })
            .collect();
        self.record_stable_fields(target, returned, bindings);
    }

    fn copy_aggregate_fields(
        &self,
        source: PlaceRef<'_>,
        source_ty: Ty<'_>,
        prefix: &[AggregateProjection],
        target: &mut AggregateFields,
    ) {
        if source_ty.is_raw_ptr() {
            if let Some(address) = self.pointer_address(source) {
                target.insert(prefix.to_vec(), address);
            }
        } else if let Some(fields) = self.aggregate_fields.get(&source.local)
            && let Some(path) = self.aggregate_path(source)
        {
            for (source_path, tag) in fields {
                if let Some(tail) = source_path.strip_prefix(path.as_slice()) {
                    target.insert([prefix, tail].concat(), *tag);
                }
            }
        }
    }

    fn pointer_address(&self, place: PlaceRef<'_>) -> Option<PointerAddress> {
        if place.projection.is_empty() {
            if let Some(&address) = self.offset_pointers.get(&place.local) {
                return Some(address);
            }
            let binding = self.tag_of_local.get(&place.local)?;
            binding.stable.then_some(PointerAddress {
                tag: binding.tag,
                bytes: 0,
            })
        } else {
            let fields = self.aggregate_fields.get(&place.local)?;
            fields.get(&self.aggregate_path(place)?).copied()
        }
    }

    pub(super) fn index_root(&self, local: Local) -> Local {
        self.index_roots.get(&local).copied().unwrap_or(local)
    }

    pub(super) fn local_constant(&self, local: Local) -> Option<i128> {
        self.constants.get(&local).copied()
    }

    pub(crate) fn constant_value(&self, operand: &Operand<'_>) -> Option<i128> {
        if let Operand::Constant(constant) = operand {
            if !is_pointer_sized_integer(constant.const_.ty()) {
                return None;
            }
            let scalar = constant.const_.try_to_scalar_int()?;
            return Some(mir_utils::scalar_int_value(scalar, constant.const_.ty()));
        }
        self.local_constant(operand.place()?.as_local()?)
    }

    fn offset_address<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        caller: DefId,
        body: &Body<'tcx>,
        base: &Operand<'tcx>,
        count: &Operand<'tcx>,
        operation: (PointerOffsetDirection, bool),
    ) -> Option<PointerAddress> {
        let place = base.place()?;
        let address = self.pointer_address(place.as_ref())?;
        let (direction, byte_units) = operation;
        let size = if byte_units {
            1
        } else {
            let pointee = mir_utils::pointee_ty(place.ty(body, tcx).ty)?;
            i128::from(mir_utils::layout_of_ty(tcx, caller, pointee)?.size.bytes())
        };
        let count = self.constant_value(count)?;
        let count = match direction {
            PointerOffsetDirection::Forward => count,
            PointerOffsetDirection::Backward => count.checked_neg()?,
        };
        let bytes = address.bytes.checked_add(size.checked_mul(count)?)?;
        Some(PointerAddress {
            tag: address.tag,
            bytes,
        })
    }

    pub(crate) fn resolve_pointer_address(
        &self,
        place: PlaceRef<'_>,
    ) -> Option<((Local, Vec<usize>), i128)> {
        let pointer = self.pointer_address(place)?;
        Some((self.resolve_to_root(pointer.tag), pointer.bytes))
    }

    pub(crate) fn pointer_comes_from(&self, place: PlaceRef<'_>, source: Local) -> bool {
        let Some(source) = self.tag_of(source) else {
            return false;
        };
        let mut tag = self.pointer_address(place).map(|address| address.tag);
        while let Some(current) = tag {
            if current == source {
                return true;
            }
            tag = self.nodes[current].parent;
        }
        false
    }

    fn add(&mut self, parent: Option<TagId>, fields: Vec<usize>, local: Local, stable: bool) {
        let tag = self.nodes.len();
        self.nodes.push(AliasNode {
            parent,
            fields,
            local,
        });
        self.tag_of_local
            .insert(local, AliasBinding { tag, stable });
    }

    /// The tag bound to `local`, if any.
    pub(crate) fn tag_of(&self, local: Local) -> Option<TagId> {
        self.tag_of_local.get(&local).map(|binding| binding.tag)
    }

    fn aggregate_path(&self, place: PlaceRef<'_>) -> Option<Vec<AggregateProjection>> {
        use AggregateProjection::{Element, Field, Variant};

        place
            .projection
            .iter()
            .map(|projection| match *projection {
                ProjectionElem::Field(field, _) => Some(Field(field)),
                ProjectionElem::Downcast(_, variant) => Some(Variant(variant)),
                ProjectionElem::ConstantIndex {
                    offset,
                    from_end: false,
                    ..
                } => Some(Element(offset)),
                ProjectionElem::Index(local) => self
                    .constants
                    .get(&local)
                    .and_then(|&value| u64::try_from(value).ok())
                    .map(Element),
                _ => None,
            })
            .collect()
    }

    fn aggregate_field_tag(&self, place: PlaceRef<'_>) -> Option<TagId> {
        let fields = self.aggregate_fields.get(&place.local)?;
        let address = fields.get(&self.aggregate_path(place)?)?;
        (address.bytes == 0).then_some(address.tag)
    }

    pub(crate) fn resolve_aggregate_field(
        &self,
        place: PlaceRef<'_>,
    ) -> Option<(usize, Vec<usize>)> {
        let (root, fields) = self.resolve_to_root(self.aggregate_field_tag(place)?);
        Some((root.as_usize(), fields))
    }

    /// Walk `tag`'s parent edges to the root, concatenating the `fields` of each
    /// hop. Returns the root local and the full field path (`self.node.ptr` →
    /// `(self, [node, ptr])`).
    fn resolve_to_root(&self, tag: TagId) -> (Local, Vec<usize>) {
        let mut cur = tag;
        let mut fields: Vec<usize> = Vec::new();
        let mut guard = 0;
        loop {
            let node = &self.nodes[cur];
            let mut combined = node.fields.clone();
            combined.extend(fields.iter().copied());
            fields = combined;
            match node.parent {
                Some(parent) => cur = parent,
                None => return (node.local, fields),
            }
            guard += 1;
            if guard > self.nodes.len() {
                return (self.nodes[cur].local, fields);
            }
        }
    }

    /// Resolve a local to its root `(root_local, field_path)` via the tree. An
    /// unmapped local resolves to itself with an empty field path.
    pub(crate) fn resolve_local_to_root(&self, local: Local) -> (usize, Vec<usize>) {
        match self.tag_of(local) {
            Some(tag) => {
                let (root, fields) = self.resolve_to_root(tag);
                (root.as_usize(), fields)
            }
            None => (local.as_usize(), Vec::new()),
        }
    }
}

fn call_source_arg<'tcx>(
    tcx: TyCtxt<'tcx>,
    func: &Operand<'tcx>,
    args: &[rustc_span::Spanned<Operand<'tcx>>],
) -> Option<usize> {
    let callee = mir_utils::dep_callee_def_id(func)?;
    if let Some(source_arg) = alias_hazard::pointer_result_source_arg(tcx, callee) {
        return (source_arg < args.len()).then_some(source_arg);
    }
    let inputs = tcx.fn_sig(callee).skip_binder().inputs().skip_binder();
    let mut pointer_args = inputs
        .iter()
        .enumerate()
        .filter(|(index, ty)| *index < args.len() && classify(**ty).is_some());
    let (source_arg, _) = pointer_args.next()?;
    pointer_args.next().is_none().then_some(source_arg)
}

fn is_aggregate(ty: Ty<'_>) -> bool {
    match ty.kind() {
        TyKind::Tuple(fields) => !fields.is_empty(),
        TyKind::Array(..) => true,
        TyKind::Adt(adt, _) => !adt.is_union(),
        _ => false,
    }
}

/// Find locals with an invariant value even if MIR spells the same pointer copy
/// in several branches. Follow single-definition copies through MIR temporaries
/// before comparing the sources of the assignments.
fn binding_values<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    bindings: &mir_utils::LocalBindings,
    path: Option<&[BasicBlock]>,
) -> BindingValues {
    let mut copies = FxHashMap::<Local, Vec<Local>>::default();
    let mut indices = FxHashMap::default();
    let mut integer_copies = FxHashMap::default();
    let mut enum_assignments = FxHashMap::<Local, Vec<VariantIdx>>::default();
    for index in path_blocks(body, path) {
        let block = &body.basic_blocks[index];
        for statement in &block.statements {
            let StatementKind::Assign(assign) = &statement.kind else {
                continue;
            };
            let (target, value) = assign.as_ref();
            let Some(target) = target.as_local() else {
                continue;
            };
            if let Rvalue::Aggregate(kind, _) = value
                && let AggregateKind::Adt(id, variant, ..) = **kind
                && tcx.adt_def(id).is_enum()
            {
                enum_assignments.entry(target).or_default().push(variant);
            }
            let Rvalue::Use(operand, ..) = value else {
                continue;
            };
            let ty = body.local_decls[target].ty;
            if ty.is_raw_ptr()
                && let Some(source) = operand.place().and_then(|place| place.as_local())
            {
                copies.entry(target).or_default().push(source);
            } else if is_pointer_sized_integer(ty) && bindings.is_stable(target, &[]) {
                if let Operand::Constant(constant) = operand
                    && let Some(value) = constant.const_.try_to_scalar_int()
                {
                    indices.insert(target, mir_utils::scalar_int_value(value, ty));
                } else if let Some(source) = operand.place().and_then(|place| place.as_local()) {
                    integer_copies.insert(target, source);
                }
            }
        }
    }
    let mut index_roots = FxHashMap::default();
    for &target in integer_copies.keys() {
        let mut local = target;
        for _ in 0..=integer_copies.len() {
            if let Some(&value) = indices.get(&local) {
                indices.insert(target, value);
                break;
            }
            match integer_copies.get(&local).copied() {
                Some(next) if bindings.is_stable(next, &[]) => local = next,
                _ => {
                    index_roots.insert(target, local);
                    break;
                }
            }
        }
    }
    let copy_root = |mut local: Local| {
        for _ in 0..copies.len() {
            if bindings.is_stable(local, &[])
                && let Some([source]) = copies.get(&local).map(Vec::as_slice)
            {
                local = *source;
            } else {
                break;
            }
        }
        local
    };
    let uniform_copies = copies
        .iter()
        .filter_map(|(&target, sources)| {
            let [first, rest @ ..] = sources.as_slice() else {
                return None;
            };
            if rest.is_empty()
                || !bindings.has_only_whole_assignments(target, u8::try_from(sources.len()).ok()?)
            {
                return None;
            }
            let root = copy_root(*first);
            rest.iter()
                .all(|&source| copy_root(source) == root)
                .then_some(target)
        })
        .collect();
    // A downcast selects only assignments of its own variant. Keep a variant
    // only when all writes construct known variants and this one occurs once.
    let unique_variants = enum_assignments
        .into_iter()
        .filter_map(|(target, variants)| {
            if variants.len() < 2
                || !bindings.has_only_whole_assignments(target, u8::try_from(variants.len()).ok()?)
            {
                return None;
            }
            let mut unique = FxHashSet::default();
            let mut repeated = FxHashSet::default();
            for variant in variants {
                if !unique.insert(variant) {
                    repeated.insert(variant);
                }
            }
            unique.retain(|variant| !repeated.contains(variant));
            (!unique.is_empty()).then_some((target, unique))
        })
        .collect();
    BindingValues {
        uniform_copies,
        constants: indices,
        index_roots,
        unique_variants,
    }
}

fn path_blocks<'a>(
    body: &'a Body<'_>,
    path: Option<&'a [BasicBlock]>,
) -> impl Iterator<Item = BasicBlock> + 'a {
    path.into_iter()
        .flatten()
        .copied()
        .chain(body.basic_blocks.indices().filter(move |_| path.is_none()))
}

fn is_pointer_sized_integer(ty: Ty<'_>) -> bool {
    matches!(
        ty.kind(),
        TyKind::Int(rustc_middle::ty::IntTy::Isize) | TyKind::Uint(rustc_middle::ty::UintTy::Usize)
    )
}

/// Identify the in-bounds raw pointer operations and the units of the count.
fn raw_pointer_offset_method(
    tcx: TyCtxt<'_>,
    callee: DefId,
) -> Option<(PointerOffsetDirection, bool)> {
    use PointerOffsetDirection::{Backward, Forward};
    match crate::def_ids::other_api::raw_pointer_method_name(tcx, callee)?.as_str() {
        "add" | "offset" => Some((Forward, false)),
        "sub" => Some((Backward, false)),
        "byte_add" | "byte_offset" => Some((Forward, true)),
        "byte_sub" => Some((Backward, true)),
        _ => None,
    }
}

/// The `Field` projection indices of `place`, in order (`Deref`/index/etc. are
/// skipped), matching `PlaceKey::fields`.
fn field_projection(place: &rustc_middle::mir::Place<'_>) -> Vec<usize> {
    place
        .projection
        .iter()
        .filter_map(|p| match p {
            rustc_middle::mir::ProjectionElem::Field(idx, _) => Some(idx.as_usize()),
            _ => None,
        })
        .collect()
}

/// Whether `ty` is pointer-bearing (`Ref`/`RawPtr`/`Adt`), returning whether it
/// is an *owned* container (`Box`/`Vec`/… — a forest root) when it is.
fn classify(ty: Ty<'_>) -> Option<bool> {
    match ty.kind() {
        TyKind::Ref(_, _, _) | TyKind::RawPtr(_, _) => Some(false),
        TyKind::Adt(_, _) => Some(true),
        _ => None,
    }
}
