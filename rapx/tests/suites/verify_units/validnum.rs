// ValidNum
sound_tests! {
    validnum_sound_01: "verify_units/validnum/validnum_sound_01" => "sound_guarded_less_than",
    validnum_sound_02: "verify_units/validnum/validnum_sound_02" => "sound_guarded_nonzero",
    validnum_sound_03: "verify_units/validnum/validnum_sound_03" => "sound_constant_sum_below_cap",
    validnum_sound_06: "verify_units/validnum/validnum_sound_06" => "sound_guarded_variable_sum",
    validnum_sound_07: "verify_units/validnum/validnum_sound_07" => "sound_interval_guard",
    validnum_sound_08: "verify_units/validnum/validnum_sound_08" => "sound_trait_bound_align_order",
    validnum_std_sound_01: "verify_units/validnum/validnum_std_sound_01" => "sound_std_from_raw_parts_validnum",
    validnum_std_sound_02: "verify_units/validnum/validnum_std_sound_02" => "sound_std_copy_nonoverlapping_validnum",
    nonzero_type_invariant: "verify_units/typed/nonzero_type_invariant" => "sound_nonzero_type_invariant",
    validnum_ifelse_sound_01: "verify_units/validnum/validnum_ifelse_sound_01" => "sound_zst_ifelse",
}

unsound_tests! {
    validnum_unsound_01: "verify_units/validnum/validnum_unsound_01" => "unsound_missing_less_than_guard" => "ValidNum",
    validnum_unsound_02: "verify_units/validnum/validnum_unsound_02" => "unsound_missing_nonzero_guard" => "ValidNum",
    validnum_unsound_03: "verify_units/validnum/validnum_unsound_03" => "unsound_partial_sum_guard" => "ValidNum",
    validnum_unsound_04: "verify_units/validnum/validnum_unsound_04" => "unsound_trait_bound_missing_size_limit" => "ValidNum",
    validnum_unsound_05: "verify_units/validnum/validnum_unsound_05" => "unsound_interval_inclusive_guard" => "ValidNum",
    validnum_ifelse_unsound_01: "verify_units/validnum/validnum_ifelse_unsound_01" => "unsound_sized_ifelse" => "ValidNum",
}

#[test]
fn validnum_invalid_divisor_unknown() {
    let output = run_with_args(
        "verify_units/validnum/validnum_unsound_07",
        CMD_VERIFY_TARGETED,
    );
    assert_unproved_exclusive(&output, "unsound_trait_bound_size_limit", &["ValidNum"]);
    assert_function_result(&output, "invalid_division_unknown", "UNKNOWN");
    assert_function_result(&output, "invalid_remainder_unknown", "UNKNOWN");
}

// Element sizes and slice lengths in contracts (#363).
sound_tests_multi! {
    validnum_sound_09: "verify_units/validnum/validnum_sound_09" => [
        "sound_u8_len_plus_one",
        "sound_sized_generic_len_plus_one",
        "sound_raw_slice_len",
        "sound_field_raw_slice_len",
    ],
}

unsound_tests_multi! {
    validnum_unsound_06: "verify_units/validnum/validnum_unsound_06" => [
        "unsound_generic_len_plus_one" => "ValidNum",
        "unsound_zst_len_plus_one" => "ValidNum",
        "unsound_bounded_len_times_4" => "ValidNum",
    ],
}

// Unchecked integer intrinsics that rustc lowers to MIR binary operations.
sound_tests_multi! {
    validnum_sound_10: "verify_units/validnum/validnum_sound_10" => [
        "sub_signed",
        "shl_in_range",
        "shr_in_range",
    ],
}

unsound_tests_multi! {
    validnum_unsound_08: "verify_units/validnum/validnum_unsound_08" => [
        "sub_unbounded" => "ValidNum",
        "add_unbounded" => "ValidNum",
        "mul_unbounded" => "ValidNum",
        "sub_signed_unbounded" => "ValidNum",
        "shl_unbounded" => "ValidNum",
        "shr_unbounded" => "ValidNum",
    ],
}

#[test]
fn call_summary_cases() {
    let output = run_with_args(
        "verify_units/calls/call_summary_unsound",
        CMD_VERIFY_TARGETED,
    );
    assert_verdicts(&output, &[
        ("SOUND", &["copied_positive", "zero_count_copy"]),
        ("UNSOUND", &[
            "conditional_write",
            "unconditional_write",
            "aliased_write",
            "reborrowed_write",
            "ptr_write_in_helper",
            "copied_zero",
            "copied_zero_in_helper",
            "aliased_write_noninlined",
            "saturating_sub_zero",
            "saturating_add_max",
            "wrapping_sub_max",
        ]),
    ]);
    assert_contain(extract_block_after(&output, "function: aliased_write_noninlined"), "ValidNum | Failed");
}

// A length above capacity should fail at Vec::set_len (#438).
#[test]
fn vec_set_len_capacity() {
    let output = run_with_args(
        "verify_units/validnum/vec_set_len_capacity",
        CMD_VERIFY_TARGETED,
    );
    assert_function_result(&output, "rebuild_with_set_len", "UNSOUND");
    assert_function_result(&output, "set_len_at_capacity", "SOUND");
    let block = extract_block_after(&output, "function: rebuild_with_set_len");
    let checkpoint = block
        .split_once("-> alloc::vec::set_len")
        .expect("missing Vec::set_len checkpoint")
        .1
        .split("checkpoint")
        .next()
        .unwrap();
    assert_contain(checkpoint, "ValidNum | Failed");

    assert_function_result(&output, "rebuild_with_raw_parts", "UNSOUND");
    let block = extract_block_after(&output, "function: rebuild_with_raw_parts");
    assert_contain(block, "Allocated::<T>(ptr, length) | Failed");
    assert_contain(block, "Allocated::<T>(ptr, capacity) | Proved");
    assert_contain(block, "InBound | Failed");
}

// ValidNum Manual
unsound_weak_tests! {
    validnum_std_unsound_01: "verify_units/validnum/validnum_std_unsound_01" => "unsound_std_from_raw_parts_validnum_overflow" => "ValidNum",
    validnum_std_unsound_02: "verify_units/validnum/validnum_std_unsound_02" => "unsound_std_copy_nonoverlapping_validnum" => "ValidNum",
}

#[test]
fn validnum_conjunction() {
    let output = run_with_args("verify_units/validnum/conjunction", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "inside", "SOUND");
    assert_function_result(&output, "below", "UNSOUND");
    assert_function_result(&output, "above", "UNSOUND");
    assert_function_result(&output, "excluded_by_last_condition", "UNSOUND");
    for name in ["add_wrap", "sub_wrap", "mul_wrap", "neg_overflow", "intermediate_overflow", "guarded_round_trip"] {
        assert_function_result(&output, name, "SOUND");
    }
    assert_function_result(&output, "wrap_breaks_order", "UNSOUND");
}

#[test]
fn validnum_release_semantics() {
    let output = run_with_args("verify_units/validnum/semantics", CMD_VERIFY_TARGETED);
    for name in ["signed_div_rem", "bitnot", "short_circuit"] {
        assert_function_result(&output, name, "SOUND");
    }
    for name in ["wrong_remainder", "assume_wrap"] {
        assert_function_result(&output, name, "UNSOUND");
    }
}
