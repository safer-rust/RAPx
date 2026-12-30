//! Read-only traversals of a single pointer chain. The cursor advances once
//! per step until null. All updates use values from the start of the step.
mod evaluate;
mod step;

pub(crate) use evaluate::pointer_query;

use crate::compat::FxHashMap;
use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_middle::{mir::Local, ty::TyCtxt};
use std::sync::{Arc, Mutex};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct VisitedTraversal {
    pub field: usize,
    pub helper: Option<DefId>,
    pub on_null: bool,
    pub on_repeat: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum InputPlace {
    Arg(Local),
    ReceiverField(usize),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Term {
    Input(InputPlace),
    Null,
    State(Local),
    Field(usize),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Test {
    Bool(bool),
    Equal(Term, Term, bool),
}

impl Test {
    fn invert(self) -> Self {
        match self {
            Self::Bool(b) => Self::Bool(!b),
            Self::Equal(a, b, eq) => Self::Equal(a, b, !eq),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Action {
    Read(usize),
    Require(Test),
    Visit { on_repeat: bool },
}

pub(crate) struct Summary {
    pub helper: Option<DefId>,
    pub start: InputPlace,
    pub successor: usize,
    /// Auxiliary locals with their initial and next values.
    pub state: Vec<(Local, Term, Term)>,
    pub cursor: Local,
    pub actions: Vec<Action>,
    pub post: Test,
}

fn eligible(tcx: TyCtxt<'_>, id: DefId) -> bool {
    id.is_local()
        && matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn)
        && tcx.is_mir_available(id)
        && !tcx.fn_sig(id).skip_binder().safety().is_unsafe()
        && !crate::compat::get_all_attrs(tcx, id)
            .iter()
            .any(crate::contract::attr::has_requirement)
}

/// Cache only MIR structure for the duration of this verification run.
/// Each worker enters the same scope. VM values and solver results stay local.
#[derive(Default)]
pub(crate) struct Cache(Mutex<FxHashMap<DefId, Option<Arc<Summary>>>>);
scoped_tls_hkt::scoped_thread_local!(static CACHE: Cache);

impl Cache {
    pub(crate) fn enter<R>(&self, run: impl FnOnce() -> R) -> R {
        CACHE.set(self, run)
    }
}

pub(crate) fn summary(tcx: TyCtxt<'_>, id: DefId) -> Option<Arc<Summary>> {
    let extract = || {
        if !eligible(tcx, id) {
            return None;
        }
        step::extract(tcx, id, false).map(Arc::new)
    };
    if !CACHE.is_set() {
        return extract();
    }
    CACHE.with(|cache| {
        if let Some(hit) = cache.0.lock().unwrap().get(&id).cloned() {
            return hit;
        }
        // Never hold the lock across compiler queries or memoize a timeout.
        let result = extract();
        if !crate::limit::verify_budget_expired() {
            cache.0.lock().unwrap().insert(id, result.clone());
        }
        result
    })
}

/// Only the exact visited-set protocol licenses the induction rule.
pub(crate) fn infer_visited(tcx: TyCtxt<'_>, id: DefId) -> Option<VisitedTraversal> {
    let s = summary(tcx, id)?;
    let [Action::Visit { on_repeat }, Action::Read(field)] = s.actions[..] else {
        return None;
    };
    let Test::Bool(on_null) = s.post else {
        return None;
    };
    if !s.state.is_empty()
        || s.successor != field
        || s.start != InputPlace::Arg(Local::from_usize(1))
        || tcx.optimized_mir(id).arg_count != 1
    {
        return None;
    }
    Some(VisitedTraversal {
        field,
        helper: s.helper,
        on_null,
        on_repeat,
    })
}
