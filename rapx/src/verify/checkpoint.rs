//! Verification checkpoint types and their MIR collection.
//!
//! A [`Checkpoint`] is a point in a function body that must be verified: an
//! unsafe call, a MIR intrinsic, a raw-pointer dereference, or a `static mut` access.  The
//! `collect_*` functions scan MIR and attach safety requirements; the rest of
//! the verifier consumes the resulting records.

use crate::compat::MirTerminatorExt as _;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::def_ids::intrinsic_api;
use crate::util::{
    mir_scan::{get_fn_safety, place_has_raw_deref},
    mir_utils::pointee_ty,
    name::get_cleaned_def_path_name,
};

use rustc_hir::{Safety, def_id::DefId};
use rustc_middle::{
    mir::{
        BasicBlock, Body, CastKind, Local, NonDivergingIntrinsic, Operand, Place, ProjectionElem,
        Rvalue, StatementKind, TerminatorKind,
    },
    ty::{self, List, Ty, TyCtxt},
};
use std::collections::HashSet;

use crate::contract::{
    ContractExpr, ContractKind, ContractPlace, PlaceBase, Property, PropertyArg, PropertyKind,
};

/// MIR block containing a verification checkpoint.
///
/// # Agent Rules
/// Do not add new fields to this struct.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub struct CheckpointLocation {
    /// Function containing the operation.
    pub caller: DefId,
    /// Basic block containing the operation.
    pub block: BasicBlock,
}

/// Kind of an unsafe verification checkpoint inside a function body.
///
/// # Agent Rules
/// Do not add new variants to this enum.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum CheckpointKind {
    /// An unsafe call, including one lowered to a MIR intrinsic statement or
    /// to an unchecked binary operation.
    UnsafeCall,
    /// A raw pointer dereference.
    RawPtrDeref,
    /// A mutable static variable access.
    StaticMutAccess,
}

/// A point in a function's MIR whose safety requirements are checked.
///
/// Most checkpoints are unsafe function calls. Calls lowered to MIR intrinsics,
/// raw-pointer dereferences, and `static mut` accesses use the same representation
/// and follow the same path extraction and verification pipeline.
///
/// # Agent Rules
/// Do not add new fields to this struct.
#[derive(Clone, Debug)]
pub(crate) struct Checkpoint<'tcx> {
    // Function and operation data.
    pub(super) caller: DefId,
    pub(super) callee: Option<DefId>,
    pub(super) args: Vec<Operand<'tcx>>,
    /// Local produced by this operation, if any.
    pub(super) destination: Option<Local>,

    // Position in the caller's MIR.
    pub(super) block: BasicBlock,
    /// Position of this checkpoint within the MIR block.
    pub(super) stmt_index: usize,

    // Verification semantics.
    pub(super) kind: CheckpointKind,
    /// Requirements attached directly to this MIR operation.
    pub(super) requires: Vec<Property<'tcx>>,

    // Variant-specific metadata.
    /// For `RawPtrDeref` checkpoints: whether the deref produces a mutable
    /// reference (`&mut *ptr`) rather than a shared one (`&*ptr`).
    pub(super) is_mut_ref: bool,
}

impl<'tcx> Checkpoint<'tcx> {
    /// Bind the shared property checker without exposing verifier obligations.
    pub(super) fn query_context(
        &self,
        tcx: TyCtxt<'tcx>,
    ) -> crate::vm::query_context::QueryContext<'tcx> {
        crate::vm::query_context::QueryContext {
            caller: self.caller,
            callee: self.callee,
            args: self.args.clone(),
            destination: self.destination,
            block: self.block,
            stmt_index: self.stmt_index,
            is_mut_ref: self.is_mut_ref,
            operation_name: self.callee_name(tcx),
        }
    }

    /// Return the MIR location that identifies this checkpoint inside the verifier.
    pub fn location(&self) -> CheckpointLocation {
        CheckpointLocation {
            caller: self.caller,
            block: self.block,
        }
    }

    /// Return a human-readable label for diagnostics.
    pub fn callee_name(&self, tcx: TyCtxt<'tcx>) -> String {
        match self.callee {
            Some(def_id) => get_cleaned_def_path_name(tcx, def_id),
            None => match self.kind {
                CheckpointKind::RawPtrDeref => "raw-ptr-deref".to_string(),
                CheckpointKind::StaticMutAccess => "static-mut-access".to_string(),
                CheckpointKind::UnsafeCall => {
                    let body = tcx.optimized_mir(self.caller);
                    let path = match body.basic_blocks[self.block]
                        .statements
                        .get(self.stmt_index)
                        .map(|statement| &statement.kind)
                    {
                        Some(StatementKind::Intrinsic(intrinsic)) => {
                            Some(intrinsic_api::lowered_mir_path(intrinsic))
                        }
                        Some(StatementKind::Assign(assign)) => match &assign.1 {
                            Rvalue::BinaryOp(op, _) => intrinsic_api::unchecked_binop_path(*op),
                            _ => None,
                        },
                        _ => None,
                    };
                    path.unwrap_or("unknown-callee").to_string()
                }
            },
        }
    }
}

/// Collect unsafe calls in `def_id`'s optimized MIR as verification checkpoints.
///
/// This includes unsafe `Call` and `TailCall` terminators, calls to `assume`
/// or `copy_nonoverlapping` that rustc lowered to intrinsic statements, and
/// calls to `unchecked_add`, `unchecked_sub`, `unchecked_mul`, `unchecked_shl`
/// or `unchecked_shr` that rustc lowered to binary operations. A direct call
/// records its `DefId`; an unsafe function-pointer call has no known callee
/// and records `None`, and so does a lowered binary operation. Each checkpoint
/// retains the call arguments and MIR position for later contract lookup and
/// path analysis. Functions without MIR yield no checkpoints. Raw-pointer
/// dereferences and `static mut` accesses are collected separately.
///
/// # Agent Rules
/// Do not modify this function without human permission.
pub fn collect_unsafe_callsites<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> Vec<Checkpoint<'tcx>> {
    let mut checkpoints = Vec::new();
    if !tcx.is_mir_available(def_id) {
        return checkpoints;
    }

    let body = tcx.optimized_mir(def_id);
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        for (stmt_index, statement) in data.statements.iter().enumerate() {
            let (callee, args, destination) = match &statement.kind {
                StatementKind::Intrinsic(intrinsic) => {
                    let args = match &**intrinsic {
                        NonDivergingIntrinsic::CopyNonOverlapping(copy) => {
                            vec![copy.src.clone(), copy.dst.clone(), copy.count.clone()]
                        }
                        NonDivergingIntrinsic::Assume(condition) => vec![condition.clone()],
                    };
                    (
                        intrinsic_api::lowered_mir_def_id(tcx, intrinsic),
                        args,
                        None,
                    )
                }
                StatementKind::Assign(assign) => match &**assign {
                    (place, Rvalue::BinaryOp(op, operands))
                        if intrinsic_api::unchecked_binop_path(*op).is_some() =>
                    {
                        let (lhs, rhs) = &**operands;
                        (None, vec![lhs.clone(), rhs.clone()], Some(place.local))
                    }
                    _ => continue,
                },
                _ => continue,
            };
            checkpoints.push(Checkpoint {
                caller: def_id,
                callee,
                block: bb,
                args,
                kind: CheckpointKind::UnsafeCall,
                requires: Vec::new(),
                destination,
                is_mut_ref: false,
                stmt_index,
            });
        }

        let (func, args, destination) = match &data.rapx_terminator().kind {
            TerminatorKind::Call {
                func,
                args,
                destination,
                ..
            } => (func, args, Some(destination.local)),
            TerminatorKind::TailCall { func, args, .. } => (func, args, None),
            _ => continue,
        };

        let func_ty = match func {
            Operand::Constant(func_constant) => func_constant.const_.ty(),
            Operand::Copy(place) | Operand::Move(place) => place.ty(body, tcx).ty,
            Operand::RuntimeChecks(_) => continue,
        };
        let ty::FnDef(callee_def_id, _) = func_ty.kind_ref() else {
            if let ty::FnPtr(_, header) = func_ty.kind_ref()
                && header.safety() == Safety::Unsafe
            {
                checkpoints.push(Checkpoint {
                    caller: def_id,
                    callee: None,
                    block: bb,
                    args: args.iter().map(|arg| arg.node.clone()).collect(),
                    kind: CheckpointKind::UnsafeCall,
                    requires: Vec::new(),
                    destination,
                    is_mut_ref: false,
                    stmt_index: data.statements.len(),
                });
            }
            continue;
        };
        if get_fn_safety(tcx, *callee_def_id) != Safety::Unsafe {
            continue;
        }

        checkpoints.push(Checkpoint {
            caller: def_id,
            callee: Some(*callee_def_id),
            block: bb,
            args: args.iter().map(|arg| arg.node.clone()).collect(),
            kind: CheckpointKind::UnsafeCall,
            requires: Vec::new(),
            destination,
            is_mut_ref: false,
            stmt_index: data.statements.len(),
        });
    }

    checkpoints
}

/// Locals that hold the result of the compiler's safe `*box` deref lowering
/// (directly, or through copies and pointer casts). The compiler lowers `*box`
/// to a raw-pointer deref of a pointer produced by casting the box's inner
/// field to a raw pointer, and that deref is safe by the `Box` invariant, so it
/// is not a raw-pointer-deref checkpoint.
fn box_deref_transmute_locals(body: &Body<'_>) -> HashSet<Local> {
    let mut result = HashSet::new();
    let mut changed = true;
    while changed {
        changed = false;
        for bb in body.basic_blocks.iter() {
            for stmt in &bb.statements {
                let StatementKind::Assign(assign) = &stmt.kind else {
                    continue;
                };
                let (target, rhs) = &**assign;
                if !target.projection.is_empty() {
                    continue;
                }
                let from_box = if is_box_deref_cast(rhs) {
                    true
                } else if let Rvalue::Use(Operand::Copy(p) | Operand::Move(p), ..)
                | Rvalue::Cast(_, Operand::Copy(p) | Operand::Move(p), _) = rhs
                {
                    p.projection.is_empty() && result.contains(&p.local)
                } else {
                    false
                };
                if from_box && result.insert(target.local) {
                    changed = true;
                }
            }
        }
    }
    result
}

/// Whether `rvalue` is the compiler's lowering of the safe `*box` deref.
///
/// `BoxDerefTransmute` is the dedicated marker for this safe cast.
fn is_box_deref_cast(rvalue: &Rvalue<'_>) -> bool {
    matches!(rvalue, Rvalue::Cast(CastKind::BoxDerefTransmute, _, _))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RawPtrAccess {
    Write,
    Read,
    SharedRef,
    MutRef,
}

/// Collect raw pointer dereferences and their safety requirements.
pub fn collect_raw_ptr_deref_checkpoints<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
) -> Vec<Checkpoint<'tcx>> {
    let mut checkpoints = Vec::new();
    if !tcx.is_mir_available(def_id) {
        return checkpoints;
    }

    let body = tcx.optimized_mir(def_id);
    // The compiler lowers `*box` to a raw-pointer deref of the pointer produced
    // by casting the box's inner field to a raw pointer; that deref is safe by
    // the `Box` invariant, so it is not a raw-pointer-deref checkpoint.
    let box_derefs = box_deref_transmute_locals(body);
    // Filter out inlined library code, but keep macro expansions invoked from
    // this function's source file.
    let fn_span = tcx.def_span(def_id);
    let source_map = tcx.sess.source_map();
    let local_file = source_map.lookup_char_pos(fn_span.lo()).file;
    let in_fn_file = |span: rustc_span::Span| {
        let file = source_map.lookup_char_pos(span.source_callsite().lo()).file;
        std::sync::Arc::ptr_eq(&file, &local_file)
    };

    for (bb, data) in body.basic_blocks.iter_enumerated() {
        let mut push_deref = |place: &Place<'tcx>, stmt_index, access, destination| {
            // Skip safe `*box` derefs (see `box_deref_transmute_locals`).
            if !place_has_raw_deref(body, place) || box_derefs.contains(&place.local) {
                return;
            }
            let Some(ptr) = ptr_operand_for_deref_place(place) else {
                return;
            };
            let Some(pointee_ty) = pointee_ty(body.local_decls[place.local].ty) else {
                return;
            };
            checkpoints.push(Checkpoint {
                caller: def_id,
                callee: None,
                block: bb,
                args: vec![ptr],
                kind: CheckpointKind::RawPtrDeref,
                requires: raw_ptr_deref_requirements(pointee_ty, access),
                is_mut_ref: access == RawPtrAccess::MutRef,
                destination,
                stmt_index,
            });
        };

        for (stmt_index, stmt) in data.statements.iter().enumerate() {
            if !in_fn_file(stmt.source_info.span) {
                continue;
            }
            let StatementKind::Assign(assign) = &stmt.kind else {
                continue;
            };
            let (lhs, rhs) = &**assign;

            let is_write = place_has_raw_deref(body, lhs);
            if is_write {
                push_deref(lhs, stmt_index, RawPtrAccess::Write, None);
            }
            let destination = (!is_write).then_some(lhs.local);
            match rhs {
                Rvalue::Use(Operand::Copy(place) | Operand::Move(place), ..)
                | Rvalue::Discriminant(place) => {
                    push_deref(place, stmt_index, RawPtrAccess::Read, destination);
                }
                Rvalue::Ref(_, borrow_kind, place) => {
                    let access = if matches!(borrow_kind, rustc_middle::mir::BorrowKind::Mut { .. })
                    {
                        RawPtrAccess::MutRef
                    } else {
                        RawPtrAccess::SharedRef
                    };
                    push_deref(place, stmt_index, access, destination);
                }
                _ => {}
            }
        }

        let terminator = &data.rapx_terminator();
        if !in_fn_file(terminator.source_info.span) {
            continue;
        }
        let TerminatorKind::Drop { place, .. } = &terminator.kind else {
            continue;
        };
        push_deref(place, data.statements.len(), RawPtrAccess::Read, None);
    }

    checkpoints
}

fn raw_ptr_deref_requirements<'tcx>(
    pointee: Ty<'tcx>,
    access: RawPtrAccess,
) -> Vec<Property<'tcx>> {
    let target = PropertyArg::Expr(ContractExpr::Place(ContractPlace {
        base: PlaceBase::Arg(0),
        projections: vec![],
    }));
    let ty = PropertyArg::Ty(pointee);
    let count = PropertyArg::Expr(ContractExpr::Const(1));
    let range_args = || vec![target.clone(), ty.clone(), count.clone()];

    let is_ref = matches!(access, RawPtrAccess::SharedRef | RawPtrAccess::MutRef);
    let mut properties = Vec::new();
    if is_ref {
        properties.push(Property::new_atom(PropertyKind::Init, range_args()));
        properties.push(Property::new_atom(
            PropertyKind::NonNull,
            vec![target.clone()],
        ));
    }
    properties.extend([
        Property::new_atom(PropertyKind::Allocated, range_args()),
        Property::new_atom(PropertyKind::InBound, range_args()),
        Property::new_atom(PropertyKind::Align, vec![target.clone(), ty.clone()]),
    ]);
    if access == RawPtrAccess::Write {
        let mut write_access = Property::new_atom(PropertyKind::WriteAccess, vec![target.clone()]);
        write_access.set_contract_kind(ContractKind::Hazard);
        properties.push(write_access);
    }
    if is_ref {
        let mut alias = Property::new_atom(PropertyKind::Alias, vec![target.clone()]);
        alias.set_contract_kind(ContractKind::Hazard);
        properties.push(alias);
    }
    if access == RawPtrAccess::Read {
        properties.push(Property::new_atom(PropertyKind::Typed, vec![target, ty]));
    }
    properties
}

/// Extract the pointer operand from a dereference place.
fn ptr_operand_for_deref_place<'tcx>(place: &Place<'tcx>) -> Option<Operand<'tcx>> {
    let first_deref_idx = place
        .projection
        .iter()
        .position(|p| matches!(p.kind(), ProjectionElem::Deref));

    if let Some(idx) = first_deref_idx
        && idx > 0
    {
        return None;
    }

    Some(Operand::Copy(Place {
        local: place.local,
        projection: List::empty(),
    }))
}

/// Collect checkpoints for mutable static accesses in `def_id`.
///
/// Mutable statics appear as `Constant` operands whose `check_static_ptr` points
/// to a `static mut` item.  Both reads and writes are detected here; the
/// conservative `Init` property will be checked regardless of direction.
pub fn collect_static_mut_checkpoints<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
) -> Vec<Checkpoint<'tcx>> {
    let mut checkpoints = Vec::new();
    if !tcx.is_mir_available(def_id) {
        return checkpoints;
    }

    let body = tcx.optimized_mir(def_id);
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        for (stmt_index, stmt) in data.statements.iter().enumerate() {
            if let StatementKind::Assign(assign) = &stmt.kind {
                let (_lhs, rhs) = &**assign;
                if let Rvalue::Use(op @ Operand::Constant(c), ..) = rhs
                    && let Some(static_id) = c.check_static_ptr(tcx)
                    && matches!(tcx.static_mutability(static_id), Some(m) if m.is_mut())
                {
                    checkpoints.push(static_mut_checkpoint(
                        tcx,
                        def_id,
                        bb,
                        stmt_index,
                        op.clone(),
                        static_id,
                    ));
                }
            }
        }

        let terminator = &data.rapx_terminator();
        if let TerminatorKind::Call { args, .. } | TerminatorKind::TailCall { args, .. } =
            &terminator.kind
        {
            for arg in args {
                if let op @ Operand::Constant(c) = &arg.node
                    && let Some(static_id) = c.check_static_ptr(tcx)
                    && matches!(tcx.static_mutability(static_id), Some(m) if m.is_mut())
                {
                    checkpoints.push(static_mut_checkpoint(
                        tcx,
                        def_id,
                        bb,
                        data.statements.len(),
                        op.clone(),
                        static_id,
                    ));
                }
            }
        }
    }

    checkpoints
}

fn static_mut_checkpoint<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    block: BasicBlock,
    stmt_index: usize,
    operand: Operand<'tcx>,
    static_id: DefId,
) -> Checkpoint<'tcx> {
    let ty = PropertyArg::Ty(tcx.type_of(static_id).skip_binder());
    let target = PropertyArg::Expr(ContractExpr::Place(ContractPlace {
        base: PlaceBase::Arg(0),
        projections: vec![],
    }));
    let count = PropertyArg::Expr(ContractExpr::Const(1));
    Checkpoint {
        caller,
        callee: None,
        args: vec![operand],
        destination: None,
        block,
        stmt_index,
        kind: CheckpointKind::StaticMutAccess,
        requires: vec![
            Property::new_atom(
                PropertyKind::Allocated,
                vec![target.clone(), ty.clone(), count.clone()],
            ),
            Property::new_atom(
                PropertyKind::InBound,
                vec![target.clone(), ty.clone(), count.clone()],
            ),
            Property::new_atom(PropertyKind::Align, vec![target.clone(), ty.clone()]),
            Property::new_atom(PropertyKind::Init, vec![target, ty, count]),
        ],
        is_mut_ref: false,
    }
}
