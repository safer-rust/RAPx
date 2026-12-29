#[test]
#[ignore = "path truncation misses the out-of-bounds path and reports LIKELY SOUND"]
fn inbound_unsound_13() {
    let output = run_with_args("verify_units/unsupported/inbound_unsound_13", CMD_VERIFY_TARGETED);
    assert_unproved_exclusive(&output, "unsound_index_past_path_limit", &["InBound"]);
}

#[test]
#[ignore = "bounded loop enumeration misses the interior NUL write"]
fn validcstring_std_unsound_07() {
    let output = run_with_args(
        "verify_units/unsupported/validcstring_std_unsound_07",
        CMD_VERIFY_TARGETED,
    );
    assert_unproved_exclusive(&output, "unsound_loop_writes_interior_nul", &["ValidCString"]);
}
