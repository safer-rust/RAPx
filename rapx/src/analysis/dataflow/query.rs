//! Reachability and projection queries on a single MIR body.

use super::{
    Arg2Ret,
    graph::{DataflowGraph, DataflowNode, EdgeIdx, EdgeOp, NodeOp},
};
use rustc_middle::mir::Local;
use rustc_span::Span;
use std::{cell::Cell, collections::HashSet};

impl DataflowGraph {
    /// Whether `source` can reach `destination` by following outgoing edges.
    pub fn has_flow_to(&self, source: Local, destination: Local) -> bool {
        self.find_first_node(
            source,
            Direction::Downside,
            &mut |_, node| node == destination,
            &mut Self::always_true_edge_validator,
        )
        .is_some()
    }

    /// Check both orientations of a directed path without changing direction mid-path.
    pub fn is_connected(&self, a: Local, b: Local) -> bool {
        self.has_flow_to(a, b) || self.has_flow_to(b, a)
    }

    /// Entry zero denotes the return place itself. Arguments start at index one.
    pub fn param_return_deps(&self) -> Arg2Ret {
        let sources = self.collect_ancestor_locals(Local::from_usize(0), true);
        (0..=self.argc)
            .map(|i| sources.contains(&Local::from_usize(i)))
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

    /// Compatibility entry point for callers of the original query.
    pub fn collect_equivalent_locals(&self, local: Local, strict: bool) -> HashSet<Local> {
        self.collect_related_locals(local, strict)
    }

    /// Trace copies, moves, borrows and dereferences through eligible operations.
    /// The resulting locals can have different values and types.
    pub fn collect_related_locals(&self, local: Local, strict: bool) -> HashSet<Local> {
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
    pub fn query_node_by_span(&self, span: Span, strict: bool) -> Option<(Local, &DataflowNode)> {
        for (node_idx, node) in self.nodes.iter_enumerated() {
            if strict {
                if node.span == span {
                    return Some((node_idx, node));
                }
            } else {
                if !crate::util::span::relative_pos_range(node.span, span).eq(0..0)
                    && (node.span.lo() == span.lo() || node.span.hi() == span.hi())
                {
                    return Some((node_idx, node));
                }
            }
        }
        None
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
