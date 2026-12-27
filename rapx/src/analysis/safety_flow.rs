//! Direct unsafe operations and the methods that can affect receiver state.
mod access;
mod calls;
mod display;
mod hir_visitor;

pub use access::{RawDeref, RawPtrAccess, StaticAccess};
pub(crate) use calls::lowered_call_name;
pub use calls::{UnsafeCallSite, collect_unsafe_calls};
pub use hir_visitor::hir_contains_unsafe;
pub(crate) use hir_visitor::unsafe_block_count;

use crate::compat::{FxHashMap, FxHashSet};
use crate::def_ids::lang_api::{self, LangItem};
use crate::util::{fn_info::*, source::get_module_name};
use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_middle::{
    mir::Location,
    ty::{Ty, TyCtxt, fast_reject::DeepRejectCtxt},
};
use std::{cell::OnceCell, collections::BTreeMap, rc::Rc};

pub fn is_unsafe_fn(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    tcx.fn_sig(def_id).skip_binder().safety().is_unsafe()
}

pub fn is_unsafe_trait(tcx: TyCtxt<'_>, trait_id: DefId) -> bool {
    tcx.trait_def(trait_id).safety.is_unsafe()
}

/// Whether this method belongs to an implementation of an unsafe trait.
pub fn implements_unsafe_trait(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    let Some(assoc_item) = tcx.opt_associated_item(def_id) else {
        return false;
    };
    let Some(impl_id) = assoc_item.impl_container(tcx) else {
        return false;
    };
    let Some(trait_ref) = tcx.impl_opt_trait_ref(impl_id) else {
        return false;
    };
    is_unsafe_trait(tcx, trait_ref.skip_binder().def_id)
}

/// An unsafe operation with the information needed to verify that occurrence.
#[derive(Debug)]
pub enum UnsafeOperation<'tcx> {
    Call(UnsafeCallSite<'tcx>),
    RawDeref(RawDeref),
    StaticMut(StaticAccess<'tcx>),
}

impl UnsafeOperation<'_> {
    pub fn location(&self) -> Location {
        match self {
            Self::Call(site) => site.location,
            Self::RawDeref(site) => site.location,
            Self::StaticMut(site) => site.location,
        }
    }
}

#[derive(Debug)]
pub struct FunctionSafetyFlow<'tcx> {
    pub caller: DefId,
    /// Sites in MIR order. A single statement can have several obligations.
    pub operations: Vec<UnsafeOperation<'tcx>>,
}

/// Receiver relationships across local inherent and trait implementations.
#[derive(Debug)]
pub struct StructSafetyFlow {
    pub def_id: DefId,
    /// Associated functions recognized as producing Self.
    pub constructors: Vec<DefId>,
    /// All receiver methods, including shared receivers and destructors.
    pub methods: FxHashSet<DefId>,
    /// Methods taking &mut self, excluding Drop::drop.
    pub mutators: Vec<DefId>,
    /// Fields declared pub, independent of the type's visibility.
    pub public_fields: Vec<DefId>,
    /// Field visibility and exhaustiveness allow a literal if the type is accessible.
    pub allows_literal: bool,
}

impl StructSafetyFlow {
    fn collect(tcx: TyCtxt<'_>, def_id: DefId, items: impl Iterator<Item = DefId>) -> Self {
        let adt = tcx.adt_def(def_id);
        let public_fields: Vec<_> = adt
            .all_fields()
            .filter(|field| tcx.visibility(field.did).is_public())
            .map(|field| field.did)
            .collect();
        let allows_literal = adt.is_struct()
            && !adt.is_variant_list_non_exhaustive()
            && !adt.non_enum_variant().is_field_list_non_exhaustive()
            && public_fields.len() == adt.non_enum_variant().fields.len();
        let mut constructors = Vec::new();
        let mut methods = FxHashSet::default();
        let mut mutators = Vec::new();
        for id in items {
            match get_type(tcx, id) {
                FnKind::Constructor => constructors.push(id),
                FnKind::Method => {
                    methods.insert(id);
                    if is_mut_self_method(tcx, id) && !is_drop_impl(tcx, id) {
                        mutators.push(id);
                    }
                }
                FnKind::Fn => {}
            }
        }
        constructors.sort_by_cached_key(|&id| tcx.def_path_str(id));
        mutators.sort_by_cached_key(|&id| tcx.def_path_str(id));
        Self {
            def_id,
            constructors,
            methods,
            mutators,
            public_fields,
            allows_literal,
        }
    }
}

pub(crate) fn is_drop_impl(tcx: TyCtxt<'_>, fn_did: DefId) -> bool {
    let Some(impl_id) = tcx.trait_impl_of_assoc(fn_did) else {
        return false;
    };
    let trait_did = tcx.impl_trait_id(impl_id);
    lang_api::matches(tcx, trait_did, LangItem::Drop)
}

/// Definition-level facts shared by all generic instances within one analysis.
pub struct SafetyFlowAnalysis<'tcx> {
    tcx: TyCtxt<'tcx>,
    functions: FxHashMap<DefId, Option<Rc<FunctionSafetyFlow<'tcx>>>>,
    impl_items: OnceCell<FxHashMap<DefId, Vec<(Ty<'tcx>, DefId)>>>,
    structures: FxHashMap<Ty<'tcx>, StructSafetyFlow>,
    /// Nonempty function flows selected by the crate-wide report.
    pub modules: BTreeMap<String, Vec<Rc<FunctionSafetyFlow<'tcx>>>>,
}

impl<'tcx> SafetyFlowAnalysis<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>) -> Self {
        Self {
            tcx,
            functions: Default::default(),
            impl_items: OnceCell::new(),
            structures: Default::default(),
            modules: Default::default(),
        }
    }

    /// Returns None for unsupported definitions or unavailable MIR.
    pub fn function(&mut self, id: DefId) -> Option<Rc<FunctionSafetyFlow<'tcx>>> {
        self.functions
            .entry(id)
            .or_insert_with(|| FunctionSafetyFlow::collect(self.tcx, id).map(Rc::new))
            .clone()
    }

    /// All local implementations of an ADT, across its generic instances.
    pub fn structure(&mut self, id: DefId) -> Option<&StructSafetyFlow> {
        let tcx = self.tcx;
        if !matches!(
            tcx.def_kind(id),
            DefKind::Struct | DefKind::Enum | DefKind::Union
        ) {
            return None;
        }
        self.structure_for(tcx.type_of(id).skip_binder())
    }

    /// Restrict relationships to impls whose Self type may match this ADT.
    /// Generic parameters on either side remain open. Trait bounds are not solved here.
    pub fn structure_for(&mut self, receiver: Ty<'tcx>) -> Option<&StructSafetyFlow> {
        let id = receiver.ty_adt_def()?.did();
        let tcx = self.tcx;
        let index = self.impl_items.get_or_init(|| {
            let mut index = FxHashMap::<_, Vec<_>>::default();
            for item in tcx.hir_crate_items(()).impl_items() {
                let item = item.owner_id.to_def_id();
                if tcx.def_kind(item) == DefKind::AssocFn
                    && let Some(ty) = impl_self_ty(tcx, item)
                    && let Some(owner) = ty.ty_adt_def()
                {
                    index.entry(owner.did()).or_default().push((ty, item));
                }
            }
            index
        });
        Some(self.structures.entry(receiver).or_insert_with(|| {
            let reject = DeepRejectCtxt::relate_infer_infer(tcx);
            let items = index
                .get(&id)
                .into_iter()
                .flatten()
                .filter_map(|&(ty, item)| reject.types_may_unify(receiver, ty).then_some(item));
            StructSafetyFlow::collect(tcx, id, items)
        }))
    }

    pub fn collect(tcx: TyCtxt<'tcx>) -> Self {
        let mut analysis = Self::new(tcx);
        for owner in tcx.hir_body_owners() {
            let id = owner.to_def_id();
            if !matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn)
                || tcx
                    .opt_item_name(id)
                    .is_some_and(|name| name.as_str() == "__raw_ptr_deref_dummy")
                || !hir_contains_unsafe(tcx, tcx.hir_body_owned_by(owner).id())
            {
                continue;
            }
            if let Some(unit) = analysis.function(id)
                && !unit.operations.is_empty()
            {
                if let Some(receiver) = impl_self_ty(tcx, id) {
                    analysis.structure_for(receiver);
                }
                analysis
                    .modules
                    .entry(get_module_name(tcx, id))
                    .or_default()
                    .push(unit);
            }
        }
        for units in analysis.modules.values_mut() {
            units.sort_by_cached_key(|unit| tcx.def_path_str(unit.caller));
        }
        analysis
    }
}

impl<'tcx> FunctionSafetyFlow<'tcx> {
    /// Group dereferences of a mutable static with its address in user-facing reports.
    pub(crate) fn reported_operations(&self) -> impl Iterator<Item = &UnsafeOperation<'tcx>> {
        let globals: FxHashSet<_> = self
            .operations
            .iter()
            .filter_map(|op| match op {
                UnsafeOperation::StaticMut(site) => site.local,
                _ => None,
            })
            .collect();

        self.operations.iter().filter(move |op| !matches!(op, UnsafeOperation::RawDeref(site) if globals.contains(&site.pointer)))
    }

    pub fn calls(&self) -> impl Iterator<Item = &UnsafeCallSite<'tcx>> {
        self.operations.iter().filter_map(|op| match op {
            UnsafeOperation::Call(site) => Some(site),
            _ => None,
        })
    }

    pub(crate) fn collect(tcx: TyCtxt<'tcx>, caller: DefId) -> Option<Self> {
        if !matches!(tcx.def_kind(caller), DefKind::Fn | DefKind::AssocFn)
            || !tcx.is_mir_available(caller)
        {
            return None;
        }
        let mut operations: Vec<_> = collect_unsafe_calls(tcx, caller)
            .into_iter()
            .map(UnsafeOperation::Call)
            .chain(
                access::static_accesses(tcx, caller)
                    .into_iter()
                    .map(UnsafeOperation::StaticMut),
            )
            .chain(
                access::raw_derefs(tcx, caller)
                    .into_iter()
                    .map(UnsafeOperation::RawDeref),
            )
            .collect();

        operations.sort_by_key(|op| {
            let loc = op.location();
            (loc.block, loc.statement_index)
        });
        Some(Self { caller, operations })
    }
}
