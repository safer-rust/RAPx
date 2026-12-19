#[test]
fn perf_bounds_len() {
    let output = run_with_args("perf/bounds_len", &["perf"]);
    assert_not_contain(&output, "RAPx|ERROR|");
    // Finite loop exploration is not a proof for arbitrary iterations.
    assert_not_contain(&output, "Proved redundant bounds check");
}

#[test]
fn perf_encoding_check() {
    let output = run_with_args("perf/encoding_check", &["perf"]);
    assert_not_contain(&output, "RAPx|ERROR|");
    assert_contain(&output, "Potential optimizations detected");
    assert_contain(&output, "Encoding Checking (proved): 1");
}

#[test]
fn perf_hash_key_cloning() {
    let output = run_with_args("perf/hash_key_cloning", &["perf"]);
    assert_not_contain(&output, "RAPx|ERROR|");
    assert_contain(&output, "Potential optimizations detected");
    assert_contain(&output, "Cloning (content/borrow proved): 1");
}

#[test]
fn perf_utf8_solver() {
    let output = run_with_args("perf/utf8_solver", &["perf"]);
    assert_not_contain(&output, "RAPx|ERROR|");

    // Match the whole name so that foo_2_vec_new cannot satisfy the check for foo_2.
    let proved = |name: &str| {
        let message = format!("Proved redundant UTF-8 validation: {name}");
        output.lines().any(|line| line.ends_with(&message))
    };
    assert!(proved("foo_2"), "{output}");
    assert!(!proved("foo_1_1"), "{output}");
}
