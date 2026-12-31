//! Shared property-proof infrastructure over the symbolic VM.
//!
//! A property result concerns one symbolic state. Analysis drivers remain
//! responsible for path coverage, obligations, and user-facing verdicts.

pub(crate) mod alias;
pub(crate) mod auto_trait;
pub(crate) mod cache;
pub(crate) mod checker;
mod houdini;
pub(crate) mod loops;
pub(crate) mod query;
pub(crate) mod recursive;
pub(crate) mod replay;
pub(crate) mod result;
pub(crate) mod segment;

pub(crate) fn execution_policy() -> crate::vm::session::ExecutionPolicy {
    crate::vm::session::ExecutionPolicy {
        recursive_summaries: Some(recursive::infer),
        ..Default::default()
    }
}
