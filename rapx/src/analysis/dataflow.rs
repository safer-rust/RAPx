pub(crate) mod access;
pub(crate) mod alias_tree;
pub(crate) mod call;
pub(crate) mod call_read;
pub(crate) mod call_summary;
pub(crate) mod call_write;
pub(crate) mod closure;
pub mod debug;
pub mod default;
pub(crate) mod escape;
pub mod graph;
pub(crate) mod liveness;
pub(crate) mod mir_effects;
pub mod origin;
pub(crate) mod pointer_copy;
pub(crate) mod pointer_effect;
pub(crate) mod pointer_flow;
pub(crate) mod pointer_offset;
pub(crate) mod shared_owner;

// Preserve the public `dataflow::types` path after moving its definitions here.
pub mod types {
    pub use super::{
        AggKind, DFSStatus, DataflowEdge, DataflowGraph, DataflowNode, Direction, EdgeIdx, EdgeOp,
        GraphEdges, GraphNodes, NodeOp,
    };
}

use std::{
    cell::Cell,
    collections::{HashMap, HashSet},
    fmt,
};

use rustc_hir::def_id::DefId;
use rustc_index::IndexVec;
use rustc_middle::mir::Local;
use rustc_span::{DUMMY_SP, Span};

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
    fn has_flow_between(&self, def_id: DefId, local1: Local, local2: Local) -> bool;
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
    pub ops: Vec<NodeOp>,
    pub span: Span,
    pub seq: usize,
    pub out_edges: Vec<EdgeIdx>,
    pub in_edges: Vec<EdgeIdx>,
}

impl DataflowNode {
    pub fn new() -> Self {
        Self {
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
        let seq = self.nodes[dst].seq;
        let mut const_node = DataflowNode::new();
        const_node.ops[0] = NodeOp::Const(src_desc, src_ty);
        let src = self.nodes.push(const_node);
        let edge_idx = self.edges.push(DataflowEdge {
            src,
            dst,
            op,
            seq,
            block,
            stmt_index,
        });
        self.nodes[dst].in_edges.push(edge_idx);
        edge_idx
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

    pub fn is_connected(&self, idx_1: Local, idx_2: Local) -> bool {
        let target = idx_2;
        let find = Cell::new(false);
        let mut node_operator = |_: &DataflowGraph, idx: Local| -> DFSStatus {
            find.set(idx == target);
            if find.get() {
                DFSStatus::Stop
            } else {
                DFSStatus::Continue
            }
        };
        let mut seen = HashSet::new();
        self.dfs(
            idx_1,
            Direction::Downside,
            &mut node_operator,
            &mut Self::always_true_edge_validator,
            false,
            &mut seen,
        );
        seen.clear();
        if !find.get() {
            self.dfs(
                idx_1,
                Direction::Upside,
                &mut node_operator,
                &mut Self::always_true_edge_validator,
                false,
                &mut seen,
            );
        }
        find.get()
    }

    pub fn param_return_deps(&self) -> IndexVec<Local, bool> {
        let ret_local = Local::from_usize(0);

        (0..self.argc + 1)
            .map(|i| {
                let arg_local = Local::from_usize(i);
                self.is_connected(arg_local, ret_local)
            })
            .collect()
    }

    pub fn dfs<F, G>(
        &self,
        now: Local,
        direction: Direction,
        node_operator: &mut F,
        edge_validator: &mut G,
        traverse_all: bool,
        seen: &mut HashSet<Local>,
    ) -> (DFSStatus, bool)
    where
        F: FnMut(&DataflowGraph, Local) -> DFSStatus,
        G: FnMut(&DataflowGraph, EdgeIdx) -> DFSStatus,
    {
        if seen.contains(&now) {
            return (DFSStatus::Stop, false);
        }
        seen.insert(now);
        macro_rules! traverse {
            ($edges: ident, $field: ident) => {
                for edge_idx in self.nodes[now].$edges.iter() {
                    let edge = &self.edges[*edge_idx];
                    if matches!(edge_validator(self, *edge_idx), DFSStatus::Continue) {
                        let (dfs_status, result) = self.dfs(
                            edge.$field,
                            direction,
                            node_operator,
                            edge_validator,
                            traverse_all,
                            seen,
                        );
                        if matches!(dfs_status, DFSStatus::Stop) && result && !traverse_all {
                            return (DFSStatus::Stop, true);
                        }
                    }
                }
            };
        }
        if matches!(node_operator(self, now), DFSStatus::Continue) {
            match direction {
                Direction::Upside => {
                    traverse!(in_edges, src);
                }
                Direction::Downside => {
                    traverse!(out_edges, dst);
                }
                Direction::Both => {
                    traverse!(in_edges, src);
                    traverse!(out_edges, dst);
                }
            };
            (DFSStatus::Continue, false)
        } else {
            (DFSStatus::Stop, true)
        }
    }

    pub fn find_first_node<P, E>(
        &self,
        start: Local,
        direction: Direction,
        node_predicate: &mut P,
        edge_validator: &mut E,
    ) -> Option<Local>
    where
        P: FnMut(&DataflowGraph, Local) -> bool,
        E: FnMut(&DataflowGraph, EdgeIdx) -> DFSStatus,
    {
        let mut result = None;
        let mut node_op = |graph: &DataflowGraph, idx: Local| -> DFSStatus {
            if node_predicate(graph, idx) {
                result = Some(idx);
                DFSStatus::Stop
            } else {
                DFSStatus::Continue
            }
        };
        let mut seen = HashSet::new();
        self.dfs(
            start,
            direction,
            &mut node_op,
            edge_validator,
            false,
            &mut seen,
        );
        result
    }

    pub fn find_all_nodes<P, E>(
        &self,
        start: Local,
        direction: Direction,
        node_predicate: &mut P,
        edge_validator: &mut E,
    ) -> Vec<Local>
    where
        P: FnMut(&DataflowGraph, Local) -> bool,
        E: FnMut(&DataflowGraph, EdgeIdx) -> DFSStatus,
    {
        let mut results = Vec::new();
        let mut node_op = |graph: &DataflowGraph, idx: Local| -> DFSStatus {
            if node_predicate(graph, idx) {
                results.push(idx);
            }
            DFSStatus::Continue
        };
        let mut seen = HashSet::new();
        self.dfs(
            start,
            direction,
            &mut node_op,
            edge_validator,
            true,
            &mut seen,
        );
        results
    }

    pub fn equivalent_edge_validator(graph: &DataflowGraph, idx: EdgeIdx) -> DFSStatus {
        match graph.edges[idx].op {
            EdgeOp::Copy | EdgeOp::Move | EdgeOp::Mut | EdgeOp::Immut | EdgeOp::Deref => {
                DFSStatus::Continue
            }
            EdgeOp::Nop
            | EdgeOp::Const
            | EdgeOp::Downcast(_)
            | EdgeOp::Field(_)
            | EdgeOp::Index
            | EdgeOp::ConstIndex
            | EdgeOp::SubSlice => DFSStatus::Stop,
        }
    }

    pub fn always_true_edge_validator(_: &DataflowGraph, _: EdgeIdx) -> DFSStatus {
        DFSStatus::Continue
    }

    pub fn collect_equivalent_locals(&self, local: Local, strict: bool) -> HashSet<Local> {
        let mut set = HashSet::new();
        let root = Cell::new(local);
        let reduce_func = if strict {
            DFSStatus::and
        } else {
            DFSStatus::or
        };
        let mut find_root_operator = |graph: &DataflowGraph, idx: Local| -> DFSStatus {
            let node = &graph.nodes[idx];
            node.ops
                .iter()
                .map(|op| match op {
                    NodeOp::Nop | NodeOp::Use | NodeOp::Ref => {
                        root.set(idx);
                        DFSStatus::Continue
                    }
                    NodeOp::Call(_) => {
                        root.set(idx);
                        DFSStatus::Stop
                    }
                    _ => DFSStatus::Stop,
                })
                .reduce(reduce_func)
                .unwrap()
        };
        let mut find_equivalent_operator = |graph: &DataflowGraph, idx: Local| -> DFSStatus {
            let node = &graph.nodes[idx];
            if set.contains(&idx) {
                return DFSStatus::Stop;
            }
            node.ops
                .iter()
                .map(|op| match op {
                    NodeOp::Nop | NodeOp::Use | NodeOp::Ref => {
                        set.insert(idx);
                        DFSStatus::Continue
                    }
                    NodeOp::Call(_) => {
                        if idx == root.get() {
                            set.insert(idx);
                            DFSStatus::Continue
                        } else {
                            DFSStatus::Stop
                        }
                    }
                    _ => DFSStatus::Stop,
                })
                .reduce(reduce_func)
                .unwrap()
        };
        let mut seen = HashSet::new();
        self.dfs(
            local,
            Direction::Upside,
            &mut find_root_operator,
            &mut Self::equivalent_edge_validator,
            true,
            &mut seen,
        );
        seen.clear();
        self.dfs(
            root.get(),
            Direction::Downside,
            &mut find_equivalent_operator,
            &mut Self::equivalent_edge_validator,
            true,
            &mut seen,
        );
        set
    }

    fn collect_by_direction(
        &self,
        local: Local,
        self_included: bool,
        direction: Direction,
    ) -> HashSet<Local> {
        let mut ret = HashSet::new();
        let mut node_operator = |_: &DataflowGraph, idx: Local| -> DFSStatus {
            ret.insert(idx);
            DFSStatus::Continue
        };
        let mut seen = HashSet::new();
        self.dfs(
            local,
            direction,
            &mut node_operator,
            &mut DataflowGraph::always_true_edge_validator,
            true,
            &mut seen,
        );
        if !self_included {
            ret.remove(&local);
        }
        ret
    }

    pub fn collect_ancestor_locals(&self, local: Local, self_included: bool) -> HashSet<Local> {
        self.collect_by_direction(local, self_included, Direction::Upside)
    }

    pub fn collect_descending_locals(&self, local: Local, self_included: bool) -> HashSet<Local> {
        self.collect_by_direction(local, self_included, Direction::Downside)
    }

    pub fn get_field_sequence(&self, local: Local) -> Option<(Local, Vec<usize>)> {
        let mut fields = vec![];
        let var = Cell::new(local);
        let mut node_operator = |graph: &DataflowGraph, idx: Local| -> DFSStatus {
            if graph.is_marker(idx) {
                DFSStatus::Continue
            } else {
                var.set(idx);
                DFSStatus::Stop
            }
        };
        let mut edge_validator = |graph: &DataflowGraph, idx: EdgeIdx| -> DFSStatus {
            if let EdgeOp::Field(field) = graph.edges[idx].op {
                fields.insert(0, field);
                DFSStatus::Continue
            } else {
                DFSStatus::Stop
            }
        };
        let mut seen = HashSet::new();
        self.dfs(
            local,
            Direction::Upside,
            &mut node_operator,
            &mut edge_validator,
            false,
            &mut seen,
        );
        if fields.is_empty() {
            None
        } else {
            Some((var.get(), fields))
        }
    }

    /// Follow Copy/Move edges upward to find the root real local behind any
    /// copy chains (no projections). Stops at 16 hops to bound cycles.
    pub fn trace_origin(&self, local: Local) -> Local {
        let mut current = local;
        let mut seen = HashSet::new();
        for _ in 0..16 {
            if !seen.insert(current) {
                break;
            }
            let next = self.nodes[current].in_edges.iter().find_map(|&ei| {
                let e = &self.edges[ei];
                if matches!(e.op, EdgeOp::Copy | EdgeOp::Move) && !self.is_marker(e.src) {
                    Some(e.src)
                } else {
                    None
                }
            });
            match next {
                Some(src) if src != current => current = src,
                _ => break,
            }
        }
        current
    }

    /// Return `true` when `local` originates from a tuple field destructuring
    /// (e.g. `(tuple.0, tuple.1)` after a call returning a tuple).
    /// Follows Copy/Move chains upward through marker nodes and checks for
    /// any `Field` edge along the projection chain.
    pub fn is_from_tuple_field(&self, local: Local) -> bool {
        let mut current = local;
        let mut seen = HashSet::new();
        for _ in 0..8 {
            if !seen.insert(current) {
                return false;
            }
            let mut next_local = None;
            for &ei in &self.nodes[current].in_edges {
                let e = &self.edges[ei];
                if !matches!(e.op, EdgeOp::Copy | EdgeOp::Move) {
                    continue;
                }
                if self.is_marker(e.src) {
                    if self.marker_chain_has_field(e.src) {
                        return true;
                    }
                    if let Some(real) = self.marker_to_real(e.src) {
                        next_local = Some(real);
                        break;
                    }
                } else {
                    next_local = Some(e.src);
                    break;
                }
            }
            match next_local {
                Some(src) if src != current => current = src,
                _ => return false,
            }
        }
        false
    }

    /// Walk up a projection-marker chain to find the underlying real local.
    fn marker_to_real(&self, marker: Local) -> Option<Local> {
        let mut current = marker;
        for _ in 0..8 {
            if !self.is_marker(current) {
                return Some(current);
            }
            current = self.nodes[current]
                .in_edges
                .first()
                .map(|&ei| self.edges[ei].src)?;
        }
        None
    }

    /// Check whether a projection-marker chain contains a `Field` edge.
    fn marker_chain_has_field(&self, marker: Local) -> bool {
        let mut current = marker;
        for _ in 0..8 {
            if !self.is_marker(current) {
                return false;
            }
            let ei = match self.nodes[current].in_edges.first() {
                Some(&ei) => ei,
                None => return false,
            };
            if matches!(self.edges[ei].op, EdgeOp::Field(_)) {
                return true;
            }
            current = self.edges[ei].src;
        }
        false
    }
}

#[derive(Clone, Copy)]
pub enum Direction {
    Upside,
    Downside,
    Both,
}

pub enum DFSStatus {
    Continue,
    Stop,
}

impl DFSStatus {
    pub fn and(s1: DFSStatus, s2: DFSStatus) -> DFSStatus {
        if matches!(s1, DFSStatus::Stop) || matches!(s2, DFSStatus::Stop) {
            DFSStatus::Stop
        } else {
            DFSStatus::Continue
        }
    }

    pub fn or(s1: DFSStatus, s2: DFSStatus) -> DFSStatus {
        if matches!(s1, DFSStatus::Continue) || matches!(s2, DFSStatus::Continue) {
            DFSStatus::Continue
        } else {
            DFSStatus::Stop
        }
    }
}
