//! MIR bindings for queries over a symbolic state, independent of analysis drivers.

use rustc_hir::def_id::DefId;
use rustc_middle::mir::{BasicBlock, Local, Operand};

/// Bind contract arguments and types to an operation in the caller's MIR.
/// This describes a query site, not execution completeness or path coverage.
pub(crate) struct QueryContext<'tcx> {
    pub caller: DefId,
    pub callee: Option<DefId>,
    pub args: Vec<Operand<'tcx>>,
    pub destination: Option<Local>,
    pub block: BasicBlock,
    pub stmt_index: usize,
    /// Whether a reference-producing operation creates a mutable reference.
    pub is_mut_ref: bool,
    /// Driver-supplied label used only in missing-contract diagnostics.
    pub operation_name: String,
}
