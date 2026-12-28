//! Shared crate and module path matching for target-based commands.

use clap::Args;
use rustc_hir::{
    def::DefKind,
    def_id::{CrateNum, DefId},
};
use rustc_middle::ty::TyCtxt;

/// Restrict command targets to a crate or module.
#[derive(Args, Clone, Debug, Default)]
pub struct TargetFilterArgs {
    /// Filter to a Rust crate or Cargo package name.
    #[arg(long = "crate")]
    pub crate_filter: Option<String>,
    /// Filter to a module path, with the same matching rules as `verify --module`.
    #[arg(long = "module")]
    pub module_filter: Option<String>,
}

impl TargetFilterArgs {
    pub(crate) fn as_filter(&self) -> TargetFilter<'_> {
        TargetFilter {
            crate_name: self.crate_filter.as_deref(),
            module_path: self.module_filter.as_deref(),
        }
    }
}

#[derive(Clone, Copy, Default)]
pub(crate) struct TargetFilter<'a> {
    pub crate_name: Option<&'a str>,
    pub module_path: Option<&'a str>,
}

impl TargetFilter<'_> {
    pub(crate) fn crate_matches(self, tcx: TyCtxt<'_>, krate: CrateNum) -> bool {
        self.crate_name
            .is_none_or(|name| crate_name_matches(tcx, krate, name))
    }

    pub(crate) fn matches(self, tcx: TyCtxt<'_>, def_id: DefId) -> bool {
        self.crate_matches(tcx, def_id.krate)
            && self
                .module_path
                .is_none_or(|path| module_path_matches(tcx, def_id, path))
    }
}

pub(crate) fn crate_name_matches(tcx: TyCtxt<'_>, krate: CrateNum, filter: &str) -> bool {
    tcx.crate_name(krate).as_str() == filter
        || std::env::var("CARGO_PKG_NAME").is_ok_and(|name| name == filter)
}

pub(crate) fn module_path_matches(tcx: TyCtxt<'_>, def_id: DefId, filter: &str) -> bool {
    let crate_prefix = format!("{}::", tcx.crate_name(def_id.krate).as_str());
    let matches = |path: &str| {
        path == filter
            || path.starts_with(&format!("{filter}::"))
            || filter
                .strip_prefix(&crate_prefix)
                .is_some_and(|inner| path == inner || path.starts_with(&format!("{inner}::")))
            || path
                .strip_prefix(&crate_prefix)
                .is_some_and(|inner| inner == filter || inner.starts_with(&format!("{filter}::")))
    };
    // A trait impl and its methods can print as `<Type as Trait>`, which does
    // not start with a module. Match the enclosing module or the trait instead.
    let impl_id = match tcx.def_kind(def_id) {
        DefKind::Impl { of_trait: true } => Some(def_id),
        _ => tcx.trait_impl_of_assoc(def_id),
    };
    matches(&tcx.def_path_str(def_id))
        || impl_id.is_some_and(|id| {
            [tcx.parent(id), tcx.impl_trait_id(id)]
                .iter()
                .any(|&owner| matches(&tcx.def_path_str(owner)))
        })
}
