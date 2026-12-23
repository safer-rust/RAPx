//! Bound source contracts for one compilation. Inherited requirements and
//! substitutions for individual proof attempts remain with the verifier.
use super::{
    annotation::get_call_requires_from_annotation,
    attr::CollectedProperties,
    ensures::{EnsuresClause, trait_obligations},
    loop_annotations::{self, CollectedLoops},
};
use crate::compat::FxHashMap;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;

pub(crate) struct ContractRegistry<'tcx> {
    tcx: TyCtxt<'tcx>,
    requires: FxHashMap<DefId, CollectedProperties<'tcx>>,
    traits: FxHashMap<DefId, Vec<(String, Vec<EnsuresClause<'tcx>>)>>,
    loops: FxHashMap<DefId, CollectedLoops<'tcx>>,
}

impl<'tcx> ContractRegistry<'tcx> {
    pub(crate) fn new(tcx: TyCtxt<'tcx>) -> Self {
        Self {
            tcx,
            requires: FxHashMap::default(),
            loops: FxHashMap::default(),
            traits: FxHashMap::default(),
        }
    }

    pub(crate) fn requires(&mut self, id: DefId) -> &CollectedProperties<'tcx> {
        self.requires.entry(id).or_insert_with(|| {
            let collected = get_call_requires_from_annotation(self.tcx, id);
            for diagnostic in &collected.diagnostics {
                rap_error!("{}", diagnostic.display(self.tcx));
            }
            collected
        })
    }

    /// All implementations share a declaration. Rebind its generics only
    /// when checking an individual method body.
    pub(crate) fn trait_obligations(&mut self, id: DefId) -> &[(String, Vec<EnsuresClause<'tcx>>)] {
        self.traits.entry(id).or_insert_with(|| {
            self.tcx
                .associated_items(id)
                .in_definition_order()
                .filter(|item| item.is_fn())
                .filter_map(|item| {
                    let clauses = trait_obligations(self.tcx, item.def_id);
                    (!clauses.is_empty()).then(|| (self.tcx.def_path_str(item.def_id), clauses))
                })
                .collect()
        })
    }

    pub(crate) fn loops(&mut self, id: DefId) -> &CollectedLoops<'tcx> {
        self.loops
            .entry(id)
            .or_insert_with(|| loop_annotations::collect(self.tcx, id))
    }

    pub(crate) fn cached_loops(&self, id: DefId) -> Option<&CollectedLoops<'tcx>> {
        self.loops.get(&id)
    }
}
