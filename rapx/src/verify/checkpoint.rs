//! Convert Safety-Flow operations into verification checkpoints.
//!
//! Safety-Flow identifies unsafe calls, lowered intrinsics, raw pointer
//! dereferences and mutable static accesses. Verify attaches access requirements
//! here and resolves call contracts during target collection.

use crate::analysis::safety_flow::{
    FunctionSafetyFlow, RawPtrAccess, UnsafeCallSite, UnsafeOperation, collect_unsafe_calls,
    lowered_call_name,
};
use crate::util::{mir_utils::pointee_ty, name::get_cleaned_def_path_name};
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{BasicBlock, Local, Location, Operand, Place},
    ty::{Ty, TyCtxt},
};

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
                    let path = lowered_call_name(
                        body,
                        Location {
                            block: self.block,
                            statement_index: self.stmt_index,
                        },
                    );
                    path.unwrap_or("unknown-callee").to_string()
                }
            },
        }
    }
}

/// Convert Safety-Flow call sites into checkpoints for contract lookup.
///
/// # Agent Rules
/// Do not modify this function without human permission.
pub fn collect_unsafe_callsites<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> Vec<Checkpoint<'tcx>> {
    collect_unsafe_calls(tcx, def_id)
        .into_iter()
        .map(|site| call_checkpoint(def_id, site))
        .collect()
}

fn call_checkpoint<'tcx>(caller: DefId, site: UnsafeCallSite<'tcx>) -> Checkpoint<'tcx> {
    Checkpoint {
        caller,
        callee: site.callee,
        block: site.location.block,
        args: site.args,
        kind: CheckpointKind::UnsafeCall,
        requires: Vec::new(),
        destination: site.destination,
        is_mut_ref: false,
        stmt_index: site.location.statement_index,
    }
}

/// Separate the three checkpoint lists expected by the path verifier.
#[derive(Default)]
pub(super) struct Checkpoints<'tcx> {
    pub calls: Vec<Checkpoint<'tcx>>,
    pub derefs: Vec<Checkpoint<'tcx>>,
    pub statics: Vec<Checkpoint<'tcx>>,
}

impl<'tcx> Checkpoints<'tcx> {
    pub fn from_flow(tcx: TyCtxt<'tcx>, unit: &FunctionSafetyFlow<'tcx>) -> Self {
        let mut result = Self::default();
        let caller = unit.caller;
        let body = tcx.optimized_mir(caller);
        for op in &unit.operations {
            match op {
                UnsafeOperation::Call(site) => {
                    result.calls.push(call_checkpoint(caller, site.clone()))
                }
                UnsafeOperation::RawDeref(site) => {
                    let Some(ty) = pointee_ty(body.local_decls[site.pointer].ty) else {
                        continue;
                    };
                    result.derefs.push(Checkpoint {
                        caller,
                        callee: None,
                        block: site.location.block,
                        args: vec![Operand::Copy(Place::from(site.pointer))],
                        kind: CheckpointKind::RawPtrDeref,
                        requires: raw_ptr_deref_requirements(ty, site.access),
                        is_mut_ref: site.access == RawPtrAccess::MutRef,
                        destination: site.destination,
                        stmt_index: site.location.statement_index,
                    });
                }
                UnsafeOperation::StaticMut(site) => result.statics.push(static_mut_checkpoint(
                    tcx,
                    caller,
                    site.location.block,
                    site.location.statement_index,
                    site.operand.clone(),
                    site.static_id,
                )),
            }
        }
        result
    }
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
