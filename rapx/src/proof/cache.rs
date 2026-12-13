//! Query caches scoped to one immutable symbolic state.

use crate::compat::FxHashMap;
use std::cell::{Cell, RefCell};
use z3::ast::Bool;

/// Query results for one immutable VM state. Never share across execution steps.
#[derive(Default)]
pub(crate) struct PropertyCache<'z3> {
    pub(crate) reachability: Cell<Option<z3::SatResult>>,
    /// False includes an inconclusive proof; it never discharges a property.
    pub(crate) absent_variants: RefCell<FxHashMap<Bool<'z3>, bool>>,
}
