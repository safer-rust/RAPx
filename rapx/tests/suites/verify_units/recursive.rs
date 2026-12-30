// Self-recursive Callee
// A self-recursive callee is truncated by the inline-depth bound. Its return
// value feeds `ptr.add`; the base case (no recursion) keeps the offset bounded
// (`InBound | Proved`), while the truncated recursion makes the offset
// unprovable (`Unknown (incomplete inline)`). The call summary must stay
// cycle-detected (no overflow).
#[test]
fn self_recursive_callee() {
    let output = run_with_args(
        "verify_units/recursive/self_recursive_callee",
        CMD_VERIFY_TARGETED,
    );
    assert_not_contain(&output, "overflowed");
    assert_function_result(&output, "target", "UNSOUND");
    assert_contain(&output, "Unknown (incomplete inline)");
    assert_contain(&output, "InBound | Proved");
    assert_contain(&output, "InBound | Failed");
}

#[test]
fn validnum_recursive_divisor() {
    let output = run_with_args(
        "verify_units/recursive/recursive_divisor",
        CMD_VERIFY_TARGETED,
    );
    assert_function_result(&output, "renamed", "SOUND");
    assert_unproved(&output, "wrong_recursion", "ValidNum");
    assert_unproved(&output, "wrong_return", "ValidNum");
    assert_function_result(&output, "both_empty", "SOUND");
}

#[test]
fn validnum_recursive_ensures() {
    let output = run_with_args(
        "verify_units/recursive/recursive_ensures",
        CMD_VERIFY_TARGETED,
    );
    assert_function_result(&output, "annotated", "SOUND");
    assert_function_result(&output, "inline_const", "SOUND");
    assert_unproved_exclusive_with_result(&output, "without_annotation", &["ValidNum"], "UNKNOWN");
    assert_function_result(&output, "same_arguments", "SOUND");
    assert_unproved(&output, "independent_arguments", "ValidNum");
    assert_unproved(&output, "invalid_annotation", "ValidNum");
    assert_contain(&output, "wrong: 1 recursive ensures clause(s) unproved");
}

#[test]
fn recursive_rust_ensures() {
    let output = run_with_args(
        "verify_units/recursive/recursive_rust_ensures",
        CMD_VERIFY_TARGETED,
    );
    for function in ["gcd", "nonzero", "both_divisible", "wrapped_gcd", "correct"] {
        assert_function_result(&output, function, "SOUND");
    }
    assert_contain(
        extract_block_after(&output, "function: gcd"),
        "gcd_post | Proved",
    );
    assert_not_contain(&output, "gcd: 1 recursive ensures");
    assert_not_contain(&output, "parity: 1 recursive ensures");
    assert_not_contain(&output, "parity: 2 recursive ensures");
    assert_unproved(&output, "incorrect", "ValidNum");
    assert_unproved_exclusive_with_result(&output, "undefined_remainder", &["ValidNum"], "UNKNOWN");
    for function in ["wrong", "partial"] {
        assert_contain(
            &output,
            &format!("{function}: 1 recursive ensures clause(s) unproved"),
        );
    }
}
