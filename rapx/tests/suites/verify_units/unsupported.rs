#[test]
fn inbound_unsound_13() {
    let output = run_with_args(
        "verify_units/unsupported/inbound_unsound_13",
        CMD_VERIFY_TARGETED,
    );
    assert_unproved_exclusive(&output, "unsound_index_past_path_limit", &["InBound"]);
}

#[test]
fn validcstring_std_unsound_07() {
    let case = "verify_units/unsupported/validcstring_std_unsound_07";
    let run = |limit: &str| {
        let mut args = CMD_VERIFY_TARGETED.to_vec();
        args.extend(["--path-limit", limit]);
        run_with_args(case, &args)
    };
    let small = run("8");
    assert_eq!(small.matches("path [").count(), 8);
    assert_contain(&small, "LIKELY SOUND (with path limit)");

    let output = run("128");
    assert!(output.matches("path [").count() <= 128);
    assert_unproved_exclusive(
        &output,
        "unsound_loop_writes_interior_nul",
        &["ValidCString"],
    );
}
