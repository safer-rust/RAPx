//! Descending fixed point over a finite conjunction of candidate facts.

/// Each round checks the same hypotheses throughout. Rejecting a candidate
/// invalidates the round's evidence, since other proofs may have used it.
/// Callers may prefilter independent base cases before starting induction.
pub(super) fn infer<T, E>(
    mut facts: Vec<T>,
    expired: impl Fn() -> bool,
    mut check: impl FnMut(&[T]) -> Vec<E>,
    proved: impl Fn(&E) -> bool,
) -> Option<(Vec<T>, Vec<E>)> {
    while !facts.is_empty() && !expired() {
        let evidence = check(&facts);
        if expired() || evidence.len() != facts.len() {
            return None;
        }
        if evidence.iter().all(&proved) {
            return Some((facts, evidence));
        }
        facts = facts
            .into_iter()
            .zip(evidence)
            .filter_map(|(fact, check)| proved(&check).then_some(fact))
            .collect();
    }
    None
}
