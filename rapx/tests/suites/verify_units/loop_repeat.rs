// Align Repeat Threshold Cases
#[test]
fn align_repeat_threshold_repeat0() {
    let output = run_with_args("verify_units/loop_repeat/align_repeat_threshold", CMD_VERIFY_REPEAT_0);
    assert_function_result(&output, "repeat2_reveals_delayed_unaligned", "LIKELY SOUND (with loop bound)");
}

#[test]
fn align_repeat_threshold_repeat1() {
    let output = run_with_args("verify_units/loop_repeat/align_repeat_threshold", CMD_VERIFY_REPEAT_1);
    assert_function_result(&output, "repeat2_reveals_delayed_unaligned", "LIKELY SOUND (with loop bound)");
}

#[test]
fn align_repeat_threshold_repeat2() {
    let output = run_with_args("verify_units/loop_repeat/align_repeat_threshold", CMD_VERIFY_REPEAT_2);
    assert_unproved_exclusive(&output, "repeat2_reveals_delayed_unaligned", &["Align"]);
}

// Loop Repeat Threshold Cases
#[test]
fn loop_repeat_threshold_repeat1_all() {
    let output = run_with_args("verify_units/loop_repeat/loop_repeat_threshold", CMD_VERIFY_REPEAT_1);
    for func in [
        "repeat1_sound_repeat2_unsound_align",
        "repeat1_sound_repeat2_unsound_nonnull",
        "repeat1_sound_repeat2_unsound_allocated",
        "repeat1_sound_repeat2_unsound_validptr",
        "repeat1_sound_repeat2_unsound_deref",
        "repeat1_sound_repeat2_unsound_init",
        "repeat1_sound_repeat2_unsound_typed",
        "repeat1_sound_repeat2_unsound_inbound_counter",
        "repeat1_sound_repeat2_unsound_validnum_counter",
        "repeat1_sound_repeat2_unsound_validnum_parity_oscillation",
    ] {
        assert_function_result(&output, func, "LIKELY SOUND (with loop bound)");
    }
}

#[test]
fn loop_repeat_threshold_repeat2_all() {
    let output = run_with_args("verify_units/loop_repeat/loop_repeat_threshold", CMD_VERIFY_REPEAT_2);
    assert_unproved_exclusive(&output, "repeat1_sound_repeat2_unsound_align", &["Align"]);
    assert_unproved_exclusive(
        &output,
        "repeat1_sound_repeat2_unsound_nonnull",
        &["NonNull"],
    );
    assert_unproved_exclusive(
        &output,
        "repeat1_sound_repeat2_unsound_allocated",
        &["Allocated"],
    );
    assert_unproved_exclusive(
        &output,
        "repeat1_sound_repeat2_unsound_validptr",
        &["ValidPtr"],
    );
    assert_unproved_exclusive(&output, "repeat1_sound_repeat2_unsound_deref", &["Deref"]);
    assert_unproved_exclusive(&output, "repeat1_sound_repeat2_unsound_init", &["Init"]);
    assert_unproved_exclusive(&output, "repeat1_sound_repeat2_unsound_typed", &["Typed"]);
    assert_unproved_exclusive(
        &output,
        "repeat1_sound_repeat2_unsound_inbound_counter",
        &["InBound"],
    );
    assert_unproved_exclusive(
        &output,
        "repeat1_sound_repeat2_unsound_validnum_counter",
        &["ValidNum"],
    );
    assert_unproved_exclusive(
        &output,
        "repeat1_sound_repeat2_unsound_validnum_parity_oscillation",
        &["ValidNum"],
    );
}

#[test]
fn loop_repeat_threshold_auto_cases() {
    let output = run_with_args("verify_units/loop_repeat/loop_repeat_threshold", CMD_VERIFY_TARGETED);
    assert_unproved_exclusive(&output, "repeat1_sound_repeat2_unsound_align", &["Align"]);
    assert_unproved_exclusive(
        &output,
        "repeat1_sound_repeat2_unsound_nonnull",
        &["NonNull"],
    );
    assert_unproved_exclusive(
        &output,
        "repeat1_sound_repeat2_unsound_allocated",
        &["Allocated"],
    );
    assert_unproved_exclusive(
        &output,
        "repeat1_sound_repeat2_unsound_validptr",
        &["ValidPtr"],
    );
    assert_unproved_exclusive(&output, "repeat1_sound_repeat2_unsound_deref", &["Deref"]);
    assert_unproved_exclusive(&output, "repeat1_sound_repeat2_unsound_init", &["Init"]);
    assert_unproved_exclusive(&output, "repeat1_sound_repeat2_unsound_typed", &["Typed"]);
    assert_unproved_exclusive(
        &output,
        "repeat1_sound_repeat2_unsound_inbound_counter",
        &["InBound"],
    );
    assert_unproved_exclusive(
        &output,
        "repeat1_sound_repeat2_unsound_validnum_counter",
        &["ValidNum"],
    );
    assert_unproved_exclusive(
        &output,
        "repeat1_sound_repeat2_unsound_validnum_parity_oscillation",
        &["ValidNum"],
    );
}
