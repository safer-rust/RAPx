// Each fixture runs once per configuration. Positive cases require SOUND
// unless they specify a limit. Negative cases pin the primary property and
// reject unrelated failures unless explicitly declared weak.

fn assert_result_counts(output: &str, expected: [usize; 3]) {
    let actual = [
        output.matches("result: SOUND").count(),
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

// Bind each verdict to its function so opposite regressions cannot cancel out.
fn assert_verdicts(output: &str, groups: &[(&str, &[&str])]) {
    let mut expected = std::collections::BTreeSet::new();
    for &(verdict, functions) in groups {
        for &function in functions {
            assert!(expected.insert(function), "duplicate expectation for {function}");
            assert_function_result(output, function, verdict);
        }
    }
    assert_eq!(output.matches("[rapx::verify] function: ").count(), expected.len(), "{output}");
}
