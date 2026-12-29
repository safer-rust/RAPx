// Module/Crate Filter Tests
#[test]
fn filter_by_module() {
    let output = run_with_args(
        "verify_units/target_selection/module_filter",
        &["verify", "--mode", "targeted", "--module", "a"],
    );
    assert_contain(&output, "function: a::f");
    assert_contain(&output, "function: <a::S as Call>::call");
    assert_not_contain(&output, "function: <b::S as Call>::call");
    assert_not_contain(&output, "function: b::g");
    assert_not_contain(&output, "function: c::h");

    let output = run_with_args(
        "verify_units/target_selection/module_filter",
        &["verify", "--mode", "scan", "--module", "b"],
    );
    assert_contain(&output, "function: b::g");
    assert_not_contain(&output, "function: b::sum");
    assert_not_contain(&output, "function: a::f");
    assert_not_contain(&output, "function: c::h");
}

#[test]
fn filter_by_crate() {
    let output = run_with_args(
        "verify_units/target_selection/module_filter_crate",
        &[
            "verify",
            "--mode",
            "targeted",
            "--crate",
            "module_filter_crate",
        ],
    );
    assert_contain(&output, "function: a::f");
    assert_contain(&output, "function: b::g");
    assert_contain(&output, "function: c::h");

    let output = run_with_args(
        "verify_units/target_selection/module_filter_crate",
        &[
            "verify",
            "--mode",
            "targeted",
            "--crate",
            "module_filter_crate",
            "--module",
            "a",
        ],
    );
    assert_contain(&output, "function: a::f");
    assert_not_contain(&output, "function: b::g");
    assert_not_contain(&output, "function: c::h");

    let output = run_with_args(
        "verify_units/target_selection/module_filter_crate",
        &[
            "verify",
            "--mode",
            "targeted",
            "--crate",
            "nonexistent_crate",
        ],
    );
    assert_contain(&output, "--crate \"nonexistent_crate\" matched no targets");
}
