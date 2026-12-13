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
