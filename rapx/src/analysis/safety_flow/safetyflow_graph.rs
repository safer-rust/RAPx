use std::{
    collections::{HashMap, HashSet},
    fmt::Write,
};

use crate::{util::fn_info::*, util::source::get_adt_name};
use rustc_hir::{Safety, def_id::DefId};
use rustc_middle::ty::TyCtxt;

#[derive(Debug, Clone, Copy, Eq, PartialEq, Hash)]
pub enum SafetyFlowEdge {
    CallerToCallee,
    ConsToMethod,
    MutToCaller,
}

fn shape_for_fn_kind(kind: FnKind) -> &'static str {
    match kind {
        FnKind::Constructor => "septagon",
        FnKind::Method => "ellipse",
        _ => "box",
    }
}

/// Holds graph data for a single module before DOT generation.
pub struct SafetyFlowGraph {
    structs: HashMap<String, HashSet<FnInfo>>,
    edges: HashSet<(DefId, DefId, SafetyFlowEdge)>,
    nodes: HashMap<DefId, String>,
}

impl SafetyFlowGraph {
    pub fn new() -> Self {
        Self {
            structs: HashMap::new(),
            edges: HashSet::new(),
            nodes: HashMap::new(),
        }
    }

    pub fn add_node(&mut self, tcx: TyCtxt<'_>, node: FnInfo, custom_label: Option<String>) {
        let adt_name = get_adt_name(tcx, node.def_id);
        self.structs.entry(adt_name).or_default().insert(node);

        if !self.nodes.contains_key(&node.def_id) || custom_label.is_some() {
            let attr = if let Some(label) = custom_label {
                let shape = shape_for_fn_kind(node.fn_kind);
                format!(
                    "label=\"{}\", shape=\"{}\", style=\"filled\", fillcolor=\"#f0f0f0\", color=\"#555555\"",
                    label, shape
                )
            } else {
                Self::node_to_dot_attr(tcx, node)
            };

            self.nodes.insert(node.def_id, attr);
        }
    }

    pub fn add_edge(&mut self, from: DefId, to: DefId, edge_type: SafetyFlowEdge) {
        if from == to {
            return;
        }
        self.edges.insert((from, to, edge_type));
    }

    pub fn to_dot(&self, module_name: &str) -> String {
        let mut dot = String::new();
        let graph_id = module_name
            .replace("::", "_")
            .replace(|c: char| !c.is_alphanumeric(), "_");

        writeln!(dot, "digraph {} {{", graph_id).unwrap();
        writeln!(dot, "    compound=true;").unwrap();
        writeln!(dot, "    rankdir=LR;").unwrap();

        for (struct_name, nodes) in &self.structs {
            let cluster_id = format!(
                "cluster_{}",
                struct_name.replace(|c: char| !c.is_alphanumeric(), "_")
            );

            writeln!(dot, "    subgraph {} {{", cluster_id).unwrap();
            writeln!(dot, "        label=\"{}\";", struct_name).unwrap();
            writeln!(dot, "        style=dashed;").unwrap();
            writeln!(dot, "        color=gray;").unwrap();

            for node in nodes {
                let def_id = node.def_id;
                let node_id =
                    format!("n_{:?}", def_id).replace(|c: char| !c.is_alphanumeric(), "_");

                if let Some(attr) = self.nodes.get(&def_id) {
                    writeln!(dot, "        {} [{}];", node_id, attr).unwrap();
                }
            }
            writeln!(dot, "    }}").unwrap();
        }

        for (from, to, edge_type) in &self.edges {
            let from_id = format!("n_{:?}", from).replace(|c: char| !c.is_alphanumeric(), "_");
            let to_id = format!("n_{:?}", to).replace(|c: char| !c.is_alphanumeric(), "_");

            let attr = match edge_type {
                SafetyFlowEdge::CallerToCallee => "color=black, style=solid",
                SafetyFlowEdge::ConsToMethod => "color=black, style=dotted",
                SafetyFlowEdge::MutToCaller => "color=blue, style=dashed",
            };

            writeln!(dot, "    {} -> {} [{}];", from_id, to_id, attr).unwrap();
        }

        writeln!(dot, "}}").unwrap();
        dot
    }

    fn node_to_dot_attr(tcx: TyCtxt<'_>, node: FnInfo) -> String {
        let label = tcx.def_path_str(node.def_id);
        let shape = shape_for_fn_kind(node.fn_kind);
        match node.fn_safety {
            Safety::Safe => format!("label=\"{}\", color=black, shape=\"{}\"", label, shape),
            Safety::Unsafe => format!("label=\"{}\", shape=\"{}\", color=red", label, shape),
        }
    }
}

impl Default for SafetyFlowGraph {
    fn default() -> Self {
        Self::new()
    }
}
