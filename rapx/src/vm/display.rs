//! Debug and diagnostic display for the symbolic VM.

use std::fmt;

use super::{VmExecutor, state::ValueFacts};

impl fmt::Debug for VmExecutor<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VmExecutor")
            .field(
                "locals_count",
                &self.path_state.current_frame.local_alloc.len(),
            )
            .field("allocations_count", &self.path_state.mem_units.len())
            .field("assertions", &self.path_state.constraints.assertions.len())
            .finish()
    }
}

impl fmt::Display for ValueFacts<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut flags = Vec::new();
        if self.non_null {
            flags.push("non_null");
        }
        if self.init {
            flags.push("init");
        }
        if self.in_bounds {
            flags.push("in_bounds");
        }
        write!(f, "{}", flags.join("|"))
    }
}
