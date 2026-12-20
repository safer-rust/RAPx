// ============================================================
// Property-oriented verify units.
//
// Each property block lists its SOUND cases first, then its UNSOUND
// cases. Sound cases accept SOUND or LIKELY SOUND; unsound cases assert
// that the named property is unproved — either *exclusively*
// (`unsound_tests!` / `unsound_hazard_tests!`, the failing property is
// the only one) or *weakly* (`unsound_weak_tests!`, the failing set may
// cascade and only the primary property is pinned).
// ============================================================

fn assert_result_counts(output: &str, expected: [usize; 3]) {
    let actual = [
        output.matches("result: SOUND").count() + output.matches("result: LIKELY SOUND").count(),
        output.matches("result: UNSOUND").count(),
        output.matches("result: UNKNOWN").count(),
    ];
    assert_eq!(actual, expected, "unexpected result counts\n{output}");
    assert_eq!(
        output.matches("[rapx::verify] function: ").count(),
        expected.iter().sum::<usize>(),
        "unexpected function count\n{output}"
    );
}
