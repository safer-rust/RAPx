//! Cached symbolic states for sliced proof goals.

use rustc_hir::def_id::DefId;
use rustc_middle::{mir::Body, ty::TyCtxt};
use std::{
    cell::{Cell, RefCell},
    rc::Rc,
};
use z3::{Config, ast::Bool};

use crate::compat::FxHashMap;
use crate::contract::Property;
use crate::limit::{VM_CACHE_MAX_ENTRIES, VM_PREFIX_STRIDE, Z3_TIMEOUT_MS};
use crate::vm::{
    VmExecutor,
    constructor_policy::ConstructorMirMode,
    prefix_cache::{PrefixItemKey as GoalItemKey, PrefixStateCache, item_keys},
};

use super::{conditional_ensures, slicer::RelevantItem};

/// Sliced MIR items and the contract facts assumed before execution.
#[derive(Clone)]
pub(crate) struct ProofGoal<'tcx> {
    pub(crate) items: Vec<RelevantItem<'tcx>>,
    pub(crate) entry_facts: Vec<Property<'tcx>>,
}

/// Symbolic states shared by properties that retain the same MIR and entry facts.
pub(crate) struct VmCache<'z3, 'tcx> {
    context: &'z3 z3::Context,
    /// Shared prefixes with node IDs and VM states, keyed by parent node and next MIR chunk.
    prefixes: PrefixStateCache<'z3, 'tcx>,
    /// Complete proof goals and their final VM states and reachability results.
    states: FxHashMap<Vec<GoalItemKey<'tcx>>, CachedGoal<'z3, 'tcx>>,
    /// The same caches for replays that add conditional `ensures`. Their
    /// states can know more, so they are kept apart.
    conditional_prefixes: PrefixStateCache<'z3, 'tcx>,
    conditional_states: FxHashMap<Vec<GoalItemKey<'tcx>>, CachedGoal<'z3, 'tcx>>,
}

pub(crate) struct CachedGoal<'z3, 'tcx> {
    pub(crate) states: Rc<Vec<VmExecutor<'z3, 'tcx>>>,
    pub(crate) checks: Vec<PropertyCache<'z3>>,
}

/// Query results for one immutable VM state. Never share across execution steps.
#[derive(Default)]
pub(crate) struct PropertyCache<'z3> {
    pub(crate) reachability: Cell<Option<z3::SatResult>>,
    /// False includes an inconclusive proof; it never discharges a property.
    pub(crate) absent_variants: RefCell<FxHashMap<Bool<'z3>, bool>>,
}

impl<'z3, 'tcx> VmCache<'z3, 'tcx> {
    pub(crate) fn new(context: &'z3 z3::Context) -> Self {
        Self {
            context,
            prefixes: PrefixStateCache::new(),
            states: FxHashMap::default(),
            conditional_prefixes: PrefixStateCache::new(),
            conditional_states: FxHashMap::default(),
        }
    }

    pub(crate) fn states_for(
        &mut self,
        tcx: TyCtxt<'tcx>,
        caller_def_id: DefId,
        instance_body: Option<&'tcx Body<'tcx>>,
        goal: ProofGoal<'tcx>,
    ) -> &CachedGoal<'z3, 'tcx> {
        self.replay(tcx, caller_def_id, instance_body, goal, false)
    }

    /// Like [`Self::states_for`], but also add the conditional `ensures` of
    /// each call whose premise is proved before it.
    pub(crate) fn conditional_states_for(
        &mut self,
        tcx: TyCtxt<'tcx>,
        caller_def_id: DefId,
        instance_body: Option<&'tcx Body<'tcx>>,
        goal: ProofGoal<'tcx>,
    ) -> &CachedGoal<'z3, 'tcx> {
        self.replay(tcx, caller_def_id, instance_body, goal, true)
    }

    fn replay(
        &mut self,
        tcx: TyCtxt<'tcx>,
        caller_def_id: DefId,
        instance_body: Option<&'tcx Body<'tcx>>,
        goal: ProofGoal<'tcx>,
        conditional: bool,
    ) -> &CachedGoal<'z3, 'tcx> {
        let (prefixes, cached) = if conditional {
            (&mut self.conditional_prefixes, &mut self.conditional_states)
        } else {
            (&mut self.prefixes, &mut self.states)
        };
        // Keep entry facts in the cache key; the remaining keys correspond to MIR items.
        let mut key = vec![GoalItemKey::EntryFacts(goal.entry_facts.clone())];
        key.extend(item_keys(&goal.items));
        if cached.contains_key(&key) {
            return cached.get(&key).unwrap();
        }
        if cached.len() >= VM_CACHE_MAX_ENTRIES {
            cached.clear();
        }
        let strides = (VM_PREFIX_STRIDE..goal.items.len()).step_by(VM_PREFIX_STRIDE);
        let chunk_ends = if conditional {
            conditional_ensures::chunk_ends(tcx, &goal.items, strides)
        } else {
            strides.collect()
        };
        let context = self.context;
        let states = prefixes.states_for(
            key[0].clone(),
            &goal.items,
            &chunk_ends,
            || {
                let mut initial = VmExecutor::new(
                    context,
                    tcx,
                    caller_def_id,
                    instance_body,
                    ConstructorMirMode::Default,
                );
                initial.init_parameters();
                for property in &goal.entry_facts {
                    if initial.diagnostics().is_unsupported() {
                        break;
                    }
                    initial.assert_contract_fact(property);
                }
                vec![initial]
            },
            |states, items| {
                if states
                    .iter()
                    .any(|state| !state.diagnostics().is_unsupported())
                {
                    if conditional {
                        conditional_ensures::execute_items(tcx, states, items, false)
                    } else {
                        VmExecutor::execute_items(states, items, false)
                    }
                } else {
                    states
                }
            },
        );
        let checks = states.iter().map(|_| PropertyCache::default()).collect();
        cached.insert(key.clone(), CachedGoal { states, checks });
        cached.get(&key).unwrap()
    }
}

/// Create a fresh Z3 context with a fixed 10s solver timeout.
/// A new context is created per verification phase.
pub(crate) fn new_z3_context() -> z3::Context {
    let mut cfg = Config::new();
    cfg.set_timeout_msec(Z3_TIMEOUT_MS);
    z3::Context::new(&cfg)
}
