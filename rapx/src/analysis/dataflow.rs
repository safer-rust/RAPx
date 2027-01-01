//! Per-function dataflow analysis and shared MIR queries.

pub mod builder;
pub mod debug;
pub mod default;
pub mod graph;
pub mod query;

pub(crate) mod bindings;
pub(crate) mod call;
pub(crate) mod loop_access;
pub(crate) mod loop_sensitivity;
mod pointer;
pub(crate) mod slice_origins;
pub(crate) use call::{read as call_read, summary as call_summary, write as call_write};
pub(crate) use pointer::{
    copy as pointer_copy, effect as pointer_effect, flow as pointer_flow, offset as pointer_offset,
    view as pointer_view,
};

pub(crate) mod access;
pub(crate) mod alias_tree;
pub(crate) mod closure;
pub(crate) mod escape;
pub(crate) mod liveness;
pub(crate) mod mir_effects;
pub mod origin;
pub(crate) mod shared_owner;

pub use graph::{
    AggKind, DataflowEdge, DataflowGraph, DataflowNode, EdgeIdx, EdgeOp, GraphEdges, GraphNodes,
    NodeOp,
};
pub use query::{DFSStatus, Direction};

// Preserve the public `dataflow::types` path after moving its definitions here.
pub mod types {
    pub use super::{
        AggKind, DFSStatus, DataflowEdge, DataflowGraph, DataflowNode, Direction, EdgeIdx, EdgeOp,
        GraphEdges, GraphNodes, NodeOp,
    };
}

use std::{
    collections::{HashMap, HashSet},
    fmt,
};

use rustc_hir::def_id::DefId;
use rustc_index::IndexVec;
use rustc_middle::mir::Local;

use crate::{analysis::Analysis, util::source::get_fn_name_byid};

pub type Graph = DataflowGraph;
pub type GraphNode = DataflowNode;
pub type GraphEdge = DataflowEdge;

pub type Arg2Ret = IndexVec<Local, bool>;
pub type Arg2RetMap = HashMap<DefId, IndexVec<Local, bool>>;
pub type DataflowGraphMap = HashMap<DefId, DataflowGraph>;

pub struct Arg2RetMapWrapper(pub Arg2RetMap);

/// This trait provides features related to dataflow analysis.
pub trait DataflowAnalysis: Analysis {
    fn get_fn_dataflow(&self, def_id: DefId) -> Option<DataflowGraph>;
    fn get_all_dataflow(&self) -> DataflowGraphMap;
    /// Follow edges from the source to the destination.
    fn has_flow_to(&self, def_id: DefId, source: Local, destination: Local) -> bool {
        self.get_fn_dataflow(def_id)
            .is_some_and(|g| g.has_flow_to(source, destination))
    }
    /// Accept a directed path in either orientation.
    fn has_flow_between(&self, def_id: DefId, local1: Local, local2: Local) -> bool;
    /// Return related locals, including borrows and their referents.
    fn collect_related_locals(&self, def_id: DefId, local: Local) -> HashSet<Local> {
        self.collect_equivalent_locals(def_id, local)
    }
    /// Legacy name for the related-locals query.
    fn collect_equivalent_locals(&self, def_id: DefId, local: Local) -> HashSet<Local>;
    fn get_fn_arg2ret(&self, def_id: DefId) -> Arg2Ret;
    fn get_all_arg2ret(&self) -> Arg2RetMap;
}

impl fmt::Display for Arg2RetMapWrapper {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "=== Print dataflow analysis results ===")?;
        for (def_id, arg2ret) in &self.0 {
            let fn_name = get_fn_name_byid(def_id);
            writeln!(f, "Function: {:?}", fn_name)?;
            for (local, depends) in arg2ret.iter_enumerated() {
                if local.as_u32() > 0 && *depends {
                    writeln!(f, "  Argument {:?} ---> Return value _0", local)?;
                }
            }
        }
        Ok(())
    }
}
