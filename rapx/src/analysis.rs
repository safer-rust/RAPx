pub mod alias;
pub mod api_dependency;
pub mod callgraph;
pub mod dataflow;
pub mod heap_ownership;
pub mod path;
pub mod points_to;
pub(crate) mod recursive;
pub mod safety_flow;
pub mod scan;
pub mod value_kind;

/// Use the compiler's workers so MIR queries run with rustc's thread-local context.
pub(crate) fn map_targets<T, R>(
    jobs: usize,
    targets: impl IntoIterator<Item = T>,
    analyze: impl Fn(T) -> R
    + rustc_data_structures::sync::DynSend
    + rustc_data_structures::sync::DynSync,
) -> Vec<R>
where
    T: rustc_data_structures::sync::DynSend,
    R: rustc_data_structures::sync::DynSend,
{
    if jobs > 1 {
        rustc_data_structures::sync::par_map(targets, analyze)
    } else {
        targets.into_iter().map(analyze).collect()
    }
}

/// This is a general trait designed for all program analysis features.
pub trait Analysis {
    fn run(&mut self);
}
