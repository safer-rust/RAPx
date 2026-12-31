//! Graph storage and edge insertion. Every edge is indexed at both endpoints.

use rustc_hir::def_id::DefId;
use rustc_index::IndexVec;
use rustc_middle::mir::Local;
use rustc_span::{DUMMY_SP, Span};
use std::collections::HashSet;

// Keep existing imports of the MIR builders working.
pub use super::builder::{build_dataflow_graph, build_dataflow_graph_from_body};

pub type EdgeIdx = usize;
pub type GraphNodes = IndexVec<Local, DataflowNode>;
pub type GraphEdges = IndexVec<EdgeIdx, DataflowEdge>;

#[derive(Clone, Debug)]
pub enum NodeOp {
    Nop,
    Err,
    Const(String, String),
    Use,
    Repeat,
    Ref,
    ThreadLocalRef,
    AddressOf,
    Len,
    Cast,
    BinaryOp,
    CheckedBinaryOp,
    UnaryOp,
    Discriminant,
    Aggregate(AggKind),
    CopyForDeref,
    RawPtr,
    Call(DefId),
    CallOperand,
}

#[derive(Clone, Debug)]
pub enum EdgeOp {
    Nop,
    Move,
    Copy,
    Const,
    Immut,
    Mut,
    Deref,
    Field(usize),
    Downcast(String),
    Index,
    ConstIndex,
    SubSlice,
}

#[derive(Clone, Copy, Debug)]
pub enum AggKind {
    Array,
    Tuple,
    Adt(DefId),
    Closure(DefId),
    Coroutine(DefId),
    RawPtr,
}

#[derive(Clone, Debug)]
pub struct DataflowEdge {
    pub src: Local,
    pub dst: Local,
    pub op: EdgeOp,
    pub seq: usize,
    pub block: usize,
    pub stmt_index: usize,
}

#[derive(Clone, Debug)]
pub struct DataflowNode {
    /// A reference or raw pointer was formed from this local or a projection.
    pub(crate) address_taken: bool,
    pub ops: Vec<NodeOp>,
    pub span: Span,
    pub seq: usize,
    pub out_edges: Vec<EdgeIdx>,
    pub in_edges: Vec<EdgeIdx>,
}

impl DataflowNode {
    pub fn new() -> Self {
        Self {
            address_taken: false,
            ops: vec![NodeOp::Nop],
            span: DUMMY_SP,
            seq: 0,
            out_edges: vec![],
            in_edges: vec![],
        }
    }
}

impl Default for DataflowNode {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Clone)]
pub struct DataflowGraph {
    pub def_id: DefId,
    pub span: Span,
    pub argc: usize,
    pub nodes: GraphNodes,
    pub edges: GraphEdges,
    pub n_locals: usize,
    pub closures: HashSet<DefId>,
}

impl DataflowGraph {
    pub fn new(def_id: DefId, span: Span, argc: usize, n_locals: usize) -> Self {
        Self {
            def_id,
            span,
            argc,
            nodes: GraphNodes::from_elem_n(DataflowNode::new(), n_locals),
            edges: GraphEdges::new(),
            n_locals,
            closures: HashSet::new(),
        }
    }

    pub fn node(&self, local: Local) -> &DataflowNode {
        &self.nodes[local]
    }

    pub fn node_mut(&mut self, local: Local) -> &mut DataflowNode {
        &mut self.nodes[local]
    }

    pub fn edge(&self, idx: EdgeIdx) -> &DataflowEdge {
        &self.edges[idx]
    }

    pub fn is_marker(&self, idx: Local) -> bool {
        idx >= Local::from_usize(self.n_locals)
    }

    pub fn add_node_edge(
        &mut self,
        src: Local,
        dst: Local,
        op: EdgeOp,
        block: usize,
        stmt_index: usize,
    ) -> EdgeIdx {
        let seq = self.nodes[dst].seq;
        let edge_idx = self.edges.push(DataflowEdge {
            src,
            dst,
            op,
            seq,
            block,
            stmt_index,
        });
        self.nodes[dst].in_edges.push(edge_idx);
        self.nodes[src].out_edges.push(edge_idx);
        edge_idx
    }

    pub fn add_const_edge(
        &mut self,
        src_desc: String,
        src_ty: String,
        dst: Local,
        op: EdgeOp,
        block: usize,
        stmt_index: usize,
    ) -> EdgeIdx {
        let mut node = DataflowNode::new();
        node.ops[0] = NodeOp::Const(src_desc, src_ty);
        let src = self.nodes.push(node);
        self.add_node_edge(src, dst, op, block, stmt_index)
    }

    pub fn get_upside_idx(&self, node_idx: Local, order: usize) -> Option<Local> {
        self.nodes[node_idx]
            .in_edges
            .get(order)
            .map(|edge_idx| self.edges[*edge_idx].src)
    }

    pub fn get_downside_idx(&self, node_idx: Local, order: usize) -> Option<Local> {
        self.nodes[node_idx]
            .out_edges
            .get(order)
            .map(|edge_idx| self.edges[*edge_idx].dst)
    }
}
