//! Central home for every numeric limit / bound used across the analysis and
//! verification pipeline.
//!
//! Before this module, each limit lived as a module-local `const`/`static` next
//! to its consumer, so thresholds were duplicated (the `16`-block inline cap
//! appeared in both the path graph and the runtime inliner) and hard to audit.
//! Keeping them all here mirrors [`crate::def_ids::other_api`]: one flat, well-documented
//! location where a knob can be found and tuned without grepping the crate.
//!
//! Everything is `pub(crate)`; names that would otherwise collide across
//! modules (the two `VISIT_LIMIT`s, the two `MAX_DEPTH`s) are prefixed with
//! their owning analysis.

// ─────────────────────────────────────────────────────────────────────────────
// Path enumeration
// ─────────────────────────────────────────────────────────────────────────────

/// Maximum number of paths collected per search — both whole-CFG enumeration
/// and per-checkpoint prefix collection. Overridable via the `--path-limit`
/// CLI flag.
pub(crate) const PATH_LIMIT: usize = 256;

/// Maximum entry prefixes checked per candidate branch in deslopify.
pub(crate) const DESLOPIFY_BOGUS_PATH_LIMIT: usize = 32;

/// Time budget for enumerating paths in one deslopify function.
pub(crate) const DESLOPIFY_BOGUS_ENUMERATION_SECS: u64 = 2;

/// SMT timeout for one unreachable-edge query.
pub(crate) const DESLOPIFY_BOGUS_Z3_TIMEOUT_MS: u64 = 1_000;

/// Maximum cached VM prefixes while checking unreachable edges in one function.
pub(crate) const DESLOPIFY_BOGUS_PREFIX_CACHE_LIMIT: usize = 128;

/// Path cap for MIR call-write tracing, independent of verify's `--path-limit`.
pub(crate) const DATAFLOW_CALL_WRITE_PATH_LIMIT: usize = 256;

/// Bound exploration when only a subset of paths reaches coverage targets.
pub(crate) const COVERAGE_PATH_MULTIPLIER: usize = 128;

/// Maximum DFS depth for whole-CFG path enumeration.
pub(crate) const WHOLE_CFG_PATH_DEPTH_LIMIT: usize = 256;

/// Bounded cache size for SCC path enumeration.
pub(crate) const SCC_PATH_CACHE_LIMIT: usize = 2048;

/// Maximum DFS depth for intra-SCC path enumeration.
pub(crate) const SCC_MAX_DEPTH: usize = 128;

/// Maximum number of distinct paths collected per SCC.
pub(crate) const SCC_MAX_SEEN_PATHS: usize = 128;

/// Maximum path length within an SCC traversal.
pub(crate) const SCC_MAX_PATH_LEN: usize = 200;

// ─────────────────────────────────────────────────────────────────────────────
// Inlining
// ─────────────────────────────────────────────────────────────────────────────

/// A local callee is inlined into the path CFG only when its MIR is at most
/// this many basic blocks. This is a *transitive* shape bound: local inlining
/// recurses into the callee's own calls, so every inlined body multiplies the
/// path-graph size. Cross-crate callees are exempt — they are inlined a single
/// level and never recursed into, so their size is not bounded here.
pub(crate) const LOCAL_CALLEE_BLOCK_LIMIT: usize = 32;
pub(crate) const HINTED_CALLEE_BLOCK_LIMIT: usize = 128;

/// Maximum nested calls inspected for writes to caller arguments.
pub(crate) const CALL_WRITE_DEPTH: usize = 4;
/// Maximum aggregate depth inspected for pointer-free bit patterns.
pub(crate) const POINTER_FREE_DEPTH: usize = 8;
/// Reference indirections followed when reading constant bytes.
pub(crate) const CONST_BYTES_DEPTH: usize = 4;
/// Input elements seeded with symbolic bytes for string checks.
pub(crate) const SLICE_INPUT_PREFIX: usize = 16;
/// Maximum number of byte stores expanded for one element or array fill.
pub(crate) const MAX_BYTE_STORES: u64 = 256;
/// Maximum byte prefix tracked and checked for explicit initialization.
pub(crate) const MAX_INIT_BYTES: u64 = 4096;
/// Maximum invalidated intervals retained before falling back to whole storage.
pub(crate) const MAX_INIT_RANGES: usize = 64;
/// Maximum disjoint ranges enumerated for interior mutability in an array.
pub(crate) const MAX_INTERIOR_MUTABLE_RANGES: u64 = 64;
/// Maximum number of symbolic index slots materialized in a slice proof.
pub(crate) const MAX_EXPANDED_INDEX_PREFIX: u64 = 64;

/// Interprocedural pointer tracing budgets in calls.
pub(crate) const POINTER_SOURCE_DEPTH: usize = 5;
pub(crate) const REBORROW_SOURCE_DEPTH: usize = 4;
pub(crate) const AUTO_TRAIT_SOURCE_DEPTH: usize = 3;
/// Recursion budgets for syntactic Z3 term simplification.
pub(crate) const EXACT_QUOTIENT_DEPTH: usize = 32;
pub(crate) const NONNEGATIVE_TERM_DEPTH: usize = 5;
/// Per aggregate search, charge one unit per visited field and per index
/// copied into a result. Bounds wide trees even when target timeouts are off.
pub(crate) const MAX_AGGREGATE_FIELD_WORK: usize = 16_384;
/// Field nesting inspected for interior mutability.
pub(crate) const UNSAFE_CELL_DEPTH: usize = 4;
/// Block visits for exact contract evaluation and uninitialized witness search.
pub(crate) const CONTRACT_RETURN_VISITS: usize = 128;
pub(crate) const UNINIT_WITNESS_VISITS: usize = 512;

/// Recursion depth bound for runtime MIR inlining; this caps Rust stack nesting.
pub(crate) const MAX_INLINE_DEPTH: usize = 10;

/// Default per-path block visits for dynamic inlining. Known arrays may raise this budget.
pub(crate) const MAX_INLINE_BLOCK_VISITS: usize = 8;

/// Maximum MIR items replayed in one SafeDrop inlined callee.
pub(crate) const MAX_INLINE_MIR_ITEMS: usize = 512;

/// Timeout for one path feasibility query.
pub(crate) const PATH_FEASIBILITY_TIMEOUT_MS: u32 = 1_000;

/// Timeout for SafeDrop's inline call feasibility queries.
pub(crate) const SAFEDROP_INLINE_TIMEOUT_MS: u32 = 250;

/// Maximum number of trait impls or generic type combinations analyzed.
/// Overridable via the `--trait-impl-limit` CLI flag. A call whose trait has
/// more impls than this is truncated to the first `n` (an under-approximation).
pub(crate) const TRAIT_IMPL_LIMIT: usize = 1;

/// Largest concrete array length checked for one `usize` const generic.
/// Every length from zero through this value is checked before a bounded verdict.
/// The VM also materializes this many elements when the length stays symbolic.
pub(crate) const ARRAY_LENGTH_LIMIT: usize = 10;

// ─────────────────────────────────────────────────────────────────────────────
// Loop sensitivity / postfix repeat
// ─────────────────────────────────────────────────────────────────────────────

/// Caps how many times a loop body is unrolled during path enumeration;
/// loop-heavy functions (e.g. UTF-16 decoders) scale super-linearly with it.
/// Lower it to speed up verification at the cost of loop sensitivity (bugs that
/// only manifest after more iterations can be missed).
pub(crate) const MAX_AUTO_REPEAT: usize = 8;

/// Extra SCC repetitions for a single, non-branching loop in a perf query.
pub(crate) const PERF_SIMPLE_LOOP_REPEAT: usize = 32;

/// Cooperative enumeration timeout per perf candidate, in seconds.
pub(crate) const PERF_PATH_TIMEOUT_SECS: u64 = 2;

pub(crate) const MAX_EXACT_RANGE_REPEAT: usize = 32;

/// Fallback loop-carried distance used when a sink is loop-sensitive but the
/// local transfer graph is too imprecise to calculate a better distance.
///
/// Three backedges calibrates to `allow_repeat = 2`, which is the first depth
/// needed by the delayed pointer/state cases in `loop_repeat_threshold`.
pub(crate) const DEFAULT_LOOP_CARRIED_BACKEDGES: usize = 3;

/// Conservative first numeric witness when an index obligation is known to be
/// induction-sensitive but the current summary cannot yet recover a concrete
/// symbolic bound.
pub(crate) const DEFAULT_NUMERIC_WITNESS_ITERATION: usize = 4;

/// The first repeat depth that reliably exposes the existing delayed
/// loop-carried pointer/state fixtures.
pub(crate) const MIN_DATAFLOW_REPEAT: usize = 2;

// ─────────────────────────────────────────────────────────────────────────────
// Points-to / alias
// ─────────────────────────────────────────────────────────────────────────────

/// Hard cap on the number of values a single points-to path may materialize.
pub(crate) const MAX_VALUES_PER_PATH: usize = 1000;

/// Maximum nested field depth in points-to analysis and VM materialization.
pub(crate) const MAX_FIELD_DEPTH: usize = 5;

/// Recursion cap on nested dereferences while building a points-to graph.
pub(crate) const MAX_DEREF_DEPTH: usize = 3;

/// Visit cap for the alias-graph DFS/iteration in the default alias analysis.
pub(crate) const ALIAS_VISIT_LIMIT: usize = 80;

/// Alias fixed-point rounds and maximum field synchronization depth.
pub(crate) const MFP_FIXPOINT_ROUNDS: usize = 10;
pub(crate) const MFP_FIELD_SYNC_DEPTH: usize = 3;

// ─────────────────────────────────────────────────────────────────────────────
// API dependency
// ─────────────────────────────────────────────────────────────────────────────

/// Upper bound on type complexity accepted when resolving API-dependency
/// output types.
pub(crate) const MAX_TY_COMPLX: usize = 5;

/// Cap on the number of monomorphization steps retained per API-dependency
/// resolution.
pub(crate) const MAX_STEP_SET_SIZE: usize = 1000;

/// Recursion depth cap for the fuzzable-type predicate.
pub(crate) const FUZZABLE_MAX_DEPTH: usize = 64;

// ─────────────────────────────────────────────────────────────────────────────
// Symbolic VM cache
// ─────────────────────────────────────────────────────────────────────────────

/// Maximum number of complete proof goals retained by one VM cache.
pub(crate) const VM_CACHE_MAX_ENTRIES: usize = 512;

/// Number of proof items stored per shared prefix edge.
pub(crate) const VM_PREFIX_STRIDE: usize = 16;

// ─────────────────────────────────────────────────────────────────────────────
// SMT solver
// ─────────────────────────────────────────────────────────────────────────────

use std::{
    cell::Cell,
    time::{Duration, Instant},
};

thread_local! {
    // Verification runs on the compiler thread. Solver and inline helpers
    // reached during replay use the same deadline as the outer driver.
    static ACTIVE_VERIFY_BUDGET: Cell<Option<TargetTimeBudget>> = const { Cell::new(None) };
}

/// A single clock shared by all repeat rounds and exit checks for a target.
#[derive(Clone, Copy)]
pub(crate) struct TargetTimeBudget {
    started: Instant,
    seconds: u64,
}

impl TargetTimeBudget {
    pub(crate) fn new(seconds: u64) -> Self {
        Self::resume(seconds, Duration::ZERO)
    }

    /// Resume a shared budget without charging unrelated work between searches.
    pub(crate) fn resume(seconds: u64, elapsed: Duration) -> Self {
        Self {
            started: Instant::now() - elapsed,
            seconds,
        }
    }

    pub(crate) fn elapsed(self) -> Duration {
        self.started.elapsed()
    }

    pub(crate) fn expired(self) -> bool {
        self.seconds != 0 && self.elapsed().as_secs() >= self.seconds
    }

    pub(crate) fn run<T>(self, work: impl FnOnce() -> T) -> T {
        struct Restore(Option<TargetTimeBudget>);
        impl Drop for Restore {
            fn drop(&mut self) {
                ACTIVE_VERIFY_BUDGET.set(self.0);
            }
        }
        let _restore = Restore(ACTIVE_VERIFY_BUDGET.replace((self.seconds != 0).then_some(self)));
        work()
    }
}

pub(crate) fn verify_budget_expired() -> bool {
    ACTIVE_VERIFY_BUDGET
        .get()
        .is_some_and(TargetTimeBudget::expired)
}

/// Remaining solver time, capped by the ordinary per-query timeout.
/// Zero indicates an expired verification budget and must never be passed to Z3.
pub(crate) fn verify_smt_timeout_ms() -> Option<u32> {
    let budget = ACTIVE_VERIFY_BUDGET.get()?;
    let remaining = Duration::from_secs(budget.seconds).saturating_sub(budget.elapsed());
    Some(if remaining.is_zero() {
        0
    } else {
        remaining.as_millis().clamp(1, u128::from(Z3_TIMEOUT_MS)) as u32
    })
}

/// Time in milliseconds for an optional proof that machine arithmetic cannot wrap.
pub(crate) const Z3_RANGE_PROBE_TIMEOUT_MS: u32 = 25;

/// Z3 work units per arithmetic tactic, independent of wall-clock time.
pub(crate) const Z3_ARITH_RLIMIT: u32 = 150_000;
/// Work units per speculative bit-vector conversion query.
pub(crate) const Z3_CONVERSION_RLIMIT: u32 = 50_000;
/// Work units for proving a bound with a symbolic divisor.
pub(crate) const Z3_DIVISION_RLIMIT: u32 = 3_000_000;

/// Cooperative time budget for one verification target, in seconds.
pub(crate) const VERIFY_TARGET_TIMEOUT_SECS: u64 = 120;

/// Interval between progress messages during a verification phase.
pub(crate) const VERIFY_PROGRESS_INTERVAL_SECS: u64 = 5;

/// Timeout for a Z3 context, in milliseconds.
pub(crate) const Z3_TIMEOUT_MS: u64 = 10_000;
