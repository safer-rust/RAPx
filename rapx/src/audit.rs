//! Select audits over one inventory of local declarations.
mod collector;
pub mod safety_doc;
mod stats;

use crate::cli::AuditArgs;
use crate::util::dashboard::Dashboard;
use rustc_hir::def_id::LOCAL_CRATE;
use rustc_middle::ty::TyCtxt;

/// Category of an unsafe API item collected during audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum UnsafeApiKind {
    UnsafeFn,
    UnsafeMethod,
    UnsafeTraitFn,
    UnsafeTrait,
}

impl UnsafeApiKind {
    pub const ALL: [UnsafeApiKind; 4] = [
        UnsafeApiKind::UnsafeFn,
        UnsafeApiKind::UnsafeMethod,
        UnsafeApiKind::UnsafeTraitFn,
        UnsafeApiKind::UnsafeTrait,
    ];

    pub const fn index(self) -> usize {
        match self {
            UnsafeApiKind::UnsafeFn => 0,
            UnsafeApiKind::UnsafeMethod => 1,
            UnsafeApiKind::UnsafeTraitFn => 2,
            UnsafeApiKind::UnsafeTrait => 3,
        }
    }

    pub fn label(self) -> &'static str {
        match self {
            UnsafeApiKind::UnsafeFn => "unsafe fn",
            UnsafeApiKind::UnsafeMethod => "unsafe method",
            UnsafeApiKind::UnsafeTraitFn => "unsafe trait fn",
            UnsafeApiKind::UnsafeTrait => "unsafe trait",
        }
    }
}

/// Effective visibility of an API declaration.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum VisibilityKind {
    Public,
    Private,
}

impl VisibilityKind {
    pub fn label(self) -> &'static str {
        match self {
            VisibilityKind::Public => "pub",
            VisibilityKind::Private => "private",
        }
    }
}

pub(crate) fn run(tcx: TyCtxt<'_>, args: &AuditArgs) {
    let filter = args.filter.as_filter();
    if let Some(name) = filter.crate_name
        && !filter.crate_matches(tcx, LOCAL_CRATE)
    {
        rap_warn!("[rapx::audit] --crate \"{name}\" matched no targets");
        return;
    }
    let all = !args.api_stats && !args.safety_doc;
    let stats = all || args.api_stats;
    let docs = all || args.safety_doc;
    let name = tcx.crate_name(LOCAL_CRATE).to_string();
    let progress = Dashboard::start("audit", tcx);
    if let Some(progress) = &progress {
        progress.set_phase("Collecting API declarations");
    }
    let inventory = collector::collect(tcx, filter.module_path, stats);
    if let Some(module) = filter.module_path {
        if stats
            && inventory.declarations.is_empty()
            && inventory.bodies.is_empty()
            && inventory.unsafe_impls == 0
        {
            rap_warn!("[rapx::audit] --module \"{module}\" matched no targets");
        } else if !stats && inventory.declarations.is_empty() {
            rap_warn!("[rapx::audit] --module \"{module}\" matched no unsafe APIs in the crate");
        }
    }
    if stats {
        if let Some(progress) = &progress {
            progress.set_phase("Counting APIs and unsafe operations");
        }
        stats::report(tcx, &name, &inventory);
    }
    if docs {
        if let Some(progress) = &progress {
            progress.set_phase("Reviewing safety documentation");
        }
        safety_doc::report(tcx, &name, &inventory.declarations);
    }
}
