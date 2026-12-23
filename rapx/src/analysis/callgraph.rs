pub mod default;
pub mod visitor;

use crate::Analysis;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;
use std::{collections::HashMap, fmt};

pub type FnCallMap = HashMap<DefId, Vec<DefId>>; // caller_id -> Vec<callee_id>

pub struct FnCallDisplay<'a, 'tcx> {
    pub fn_calls: &'a FnCallMap,
    pub tcx: TyCtxt<'tcx>,
}

impl<'a, 'tcx> fmt::Display for FnCallDisplay<'a, 'tcx> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "CallGraph:")?;
        for (caller, callees) in self.fn_calls {
            let caller_name = self.tcx.def_path_str(*caller);
            writeln!(f, "  {} calls:", caller_name)?;
            for callee in callees {
                let callee_name = self.tcx.def_path_str(*callee);
                writeln!(f, "    -> {}", callee_name)?;
            }
        }
        Ok(())
    }
}

/// This trait provides features related to call graph extraction and analysis.
pub trait CallGraphAnalysis: Analysis {
    /// Return the call graph.
    fn get_fn_calls(&self) -> FnCallMap;
}

/// Query just the static edges reachable from one function. The caller selects
/// the MIR flavor (runtime or CTFE) and which bodies are available for replay.
/// A cycle must traverse at least one edge. A cycle below the root is not enough.
pub(crate) fn has_static_cycle<'tcx>(
    root: DefId,
    mut body_of: impl FnMut(DefId) -> Option<&'tcx rustc_middle::mir::Body<'tcx>>,
) -> bool {
    use crate::compat::{FxHashSet, MirTerminatorExt as _};
    use rustc_middle::mir::TerminatorKind;

    let mut seen = FxHashSet::default();
    let mut work = vec![root];
    seen.insert(root);
    while let Some(id) = work.pop() {
        let Some(body) = body_of(id) else { continue };
        for block in body.basic_blocks.iter() {
            let TerminatorKind::Call { func, .. } = &block.rapx_terminator().kind else {
                continue;
            };
            let Some((callee, _)) = func.const_fn_def() else {
                continue;
            };
            if callee == root {
                return true;
            }
            if seen.insert(callee) {
                work.push(callee);
            }
        }
    }
    false
}
