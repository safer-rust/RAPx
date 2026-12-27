//! Call sites indexed in both directions. Distinct sites can repeat the same edge.
use rustc_hir::def_id::DefId;
use rustc_middle::{mir::Terminator, ty::TyCtxt};
use std::{
    collections::{HashMap, HashSet},
    fmt,
};

pub type CallMap<'tcx> = HashMap<DefId, Vec<(DefId, Option<&'tcx Terminator<'tcx>>)>>;

pub struct CallGraph<'tcx> {
    /// Compiler context used to display definition paths.
    pub tcx: TyCtxt<'tcx>,
    /// All visited bodies and targets, including isolated functions.
    functions: HashSet<DefId>,
    /// Callees and their call sites, indexed by caller.
    outgoing: CallMap<'tcx>,
    /// Callers and the same call sites, indexed by callee.
    incoming: CallMap<'tcx>,
    /// Sites without a statically identifiable target, indexed by caller.
    unresolved: HashMap<DefId, Vec<&'tcx Terminator<'tcx>>>,
}

impl<'tcx> CallGraph<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>) -> Self {
        Self {
            tcx,
            functions: HashSet::new(),
            outgoing: HashMap::new(),
            incoming: HashMap::new(),
            unresolved: HashMap::new(),
        }
    }

    pub fn register_fn(&mut self, def_id: DefId) -> bool {
        self.functions.insert(def_id)
    }

    pub fn add_function_call(
        &mut self,
        caller: DefId,
        callee: DefId,
        site: Option<&'tcx Terminator<'tcx>>,
    ) {
        self.register_fn(caller);
        self.register_fn(callee);
        self.outgoing
            .entry(caller)
            .or_default()
            .push((callee, site));
        self.incoming
            .entry(callee)
            .or_default()
            .push((caller, site));
    }

    pub(super) fn add_unresolved(&mut self, caller: DefId, site: &'tcx Terminator<'tcx>) {
        self.unresolved.entry(caller).or_default().push(site);
    }

    pub fn functions(&self) -> &HashSet<DefId> {
        &self.functions
    }

    pub fn calls(&self) -> &CallMap<'tcx> {
        &self.outgoing
    }

    pub fn callers(&self) -> &CallMap<'tcx> {
        &self.incoming
    }

    pub fn get_callers_map(&self) -> CallMap<'tcx> {
        self.incoming.clone()
    }

    pub fn unresolved_calls(&self, caller: DefId) -> &[&'tcx Terminator<'tcx>] {
        self.unresolved.get(&caller).map_or(&[], Vec::as_slice)
    }

    pub fn get_callees(&self, caller: DefId) -> Vec<DefId> {
        self.outgoing
            .get(&caller)
            .into_iter()
            .flatten()
            .map(|&(id, _)| id)
            .collect()
    }

    pub fn get_callers(&self, callee: DefId) -> Vec<DefId> {
        self.incoming
            .get(&callee)
            .into_iter()
            .flatten()
            .map(|&(id, _)| id)
            .collect()
    }
}

impl fmt::Display for CallGraph<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "CallGraph:")?;
        let mut callers: Vec<_> = self
            .functions
            .iter()
            .copied()
            .filter(|id| self.outgoing.contains_key(id) || self.unresolved.contains_key(id))
            .collect();
        callers.sort_by_cached_key(|&id| self.tcx.def_path_str(id));
        for caller in callers {
            writeln!(f, "  {} calls:", self.tcx.def_path_str(caller))?;
            for &(callee, _) in self.outgoing.get(&caller).into_iter().flatten() {
                writeln!(f, "    -> {}", self.tcx.def_path_str(callee))?;
            }
            for _ in self.unresolved_calls(caller) {
                writeln!(f, "    -> <unresolved>")?;
            }
        }
        Ok(())
    }
}
