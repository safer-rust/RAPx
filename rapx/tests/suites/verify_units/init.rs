// Init
sound_tests! {
    init_std_sound_01: "verify_units/init/init_std_sound_01" => "sound_assume_init_read_after_write",
    init_std_sound_02: "verify_units/init/init_std_sound_02" => "sound_assume_init_after_write",
    init_std_sound_03: "verify_units/init/init_std_sound_03" => "sound_branch_local_init",
    init_std_sound_04: "verify_units/init/init_std_sound_04" => "sound_intra_helper_initializes",
    init_std_sound_05: "verify_units/init/init_std_sound_05" => "sound_loop_initializes_slice",
    init_std_sound_06: "verify_units/init/init_std_sound_06" => "sound_len_bound_loop_initializes_slice" => "LIKELY SOUND (with loop bound)",
}

sound_tests_multi! {
    init_ctx_sound_01: "verify_units/init/init_ctx_sound_01" => [
        "sound_context_sensitive_conditional_init",
        "maybe_init_slot",
    ],
    init_std_sound_08: "verify_units/init/init_std_sound_08" => [
        "sound_write_uninit_into_maybe_uninit_slice",
        "sound_write_init_maybe_uninit_into_slice",
        "sound_write_uninit_into_maybe_uninit_field",
    ],
    init_std_sound_10: "verify_units/init/init_std_sound_10" => [
        "sound_swap",
        "sound_copy_through_scratch",
        "sound_copy_new_into_slice",
        "sound_copy_uninit_next_to_pointer",
        "sound_restored_after_uninit_copy",
    ],
}

#[test]
fn init_std_sound_07() {
    let output = run_with_args("verify_units/init/init_std_sound_07", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "sound_raw_odd_three", "SOUND");
}

#[test]
fn byte_view_integer_parameter() {
    let output = run_with_args(
        "verify_units/init/byte_view_integer_parameter",
        CMD_VERIFY_TARGETED,
    );
    assert_function_result(&output, "native_bytes_sum", "SOUND");
    assert_function_result(&output, "byte_sum", "SOUND");
}

#[test]
fn loop_ptr_write_init() {
    let output = run_with_args("verify_units/init/loop_ptr_write_init", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "fill_two_with_ptr_write", "LIKELY SOUND (with loop bound)");
    assert_function_result(&output, "fill_two_in_reverse_order", "SOUND");

    assert_function_result(&output, "fill_two_with_maybe_uninit_write", "LIKELY SOUND (with loop bound)");
}

unsound_tests! {
    init_std_unsound_01: "verify_units/init/init_std_unsound_01" => "unsound_assume_init_read_without_write" => "Init",
    init_std_unsound_02: "verify_units/init/init_std_unsound_02" => "unsound_assume_init_without_write" => "Init",
    init_std_unsound_03: "verify_units/init/init_std_unsound_03" => "unsound_conditional_write_then_assume" => "Init",
    init_std_unsound_04: "verify_units/init/init_std_unsound_04" => "unsound_write_different_slot" => "Init",
    init_std_unsound_05: "verify_units/init/init_std_unsound_05" => "unsound_intra_helper_maybe_initializes" => "Init",
    init_std_unsound_06: "verify_units/init/init_std_unsound_06" => "unsound_from_raw_parts_uninitialized" => "Init",
    init_std_unsound_08: "verify_units/init/init_std_unsound_08" => "unsound_len_bound_loop_skips_even_indices" => "Init",
    init_std_unsound_09: "verify_units/init/init_std_unsound_09" => "unsound_write_past_path_limit" => "Init",
}

unsound_tests_multi! {
    init_std_unsound_19: "verify_units/init/init_std_unsound_19" => [
        "unsound_write_uninit_into_slice" => "Init",
        "unsound_assign_uninit_into_slice" => "Init",
    ],
    init_std_unsound_20: "verify_units/init/init_std_unsound_20" => [
        "unsound_uninit_array_chunks" => "Init",
    ],
    init_std_unsound_22: "verify_units/init/init_std_unsound_22" => [
        "unsound_copy_uninit_into_local" => "Init",
        "unsound_copy_spare_capacity" => "Init",
        "unsound_copy_uninit_twice" => "Init",
        "unsound_copy_uninit_over_aliased_pointer" => "Init",
        "unsound_partly_restored" => "Init",
    ],
}

// Regression for #335: aggregate validity does not initialize every byte.
#[test]
fn init_std_unsound_11() {
    let output = run_with_args("verify_units/init/init_std_unsound_11", CMD_VERIFY_TARGETED);
    assert_unproved(&output, "unsound_initialized_prefix_with_one_byte_hole", "Init");
    assert_unproved(&output, "unsound_nested_initialized_prefix_with_one_byte_hole", "Init");
    assert_function_result(&output, "sound_initialized_prefix_before_hole", "SOUND");
    assert_function_result(&output, "sound_fully_initialized_large_array", "SOUND");
    assert_function_result(&output, "sound_default_prefix", "SOUND");
    assert_unproved(&output, "unsound_default_prefix_as_capacity", "Init");
}

#[test]
fn init_ctx_cases() {
    let output = run_with_args("verify_units/init/init_ctx_unsound_01", CMD_VERIFY_TARGETED);
    assert_verdicts(&output, &[
        ("SOUND", &["maybe_init_slot", "sound_literal_true"]),
        ("UNSOUND", &[
            "unsound_literal_false",
            "unsound_wrapper_runtime_flag",
            "unsound_wrapper_literal_true",
        ]),
    ]);
    assert_contain(&output, "Init | Failed");
}

// Pin Init while allowing other properties to fail at the same checkpoint.
unsound_weak_tests! {
    init_std_unsound_07: "verify_units/init/init_std_unsound_07" => "unsound_from_raw_parts_wrong_element_type" => "Init",
    init_std_unsound_10: "verify_units/init/init_std_unsound_10" => "unsound_partial_write_then_read_two" => "Init",
    init_std_unsound_12: "verify_units/init/init_std_unsound_12" => "unsound_raw_write_leaves_second_element_uninitialized" => "Init",
    init_std_unsound_13: "verify_units/init/init_std_unsound_13" => "unsound_symbolic_write_leaves_other_element_uninitialized" => "Init",
    init_std_unsound_15: "verify_units/init/init_std_unsound_15" => "unsound_raw_even_two" => "Init",
    init_std_unsound_16: "verify_units/init/init_std_unsound_16" => "unsound_projected_even_zero" => "Init",
}

#[test]
fn init_std_unsound_14() {
    let output = run_with_args("verify_units/init/init_std_unsound_14", CMD_VERIFY_TARGETED);
    assert_unproved(&output, "unsound_raw_even_zero", "Init");
}

#[test]
fn init_std_unsound_17() {
    let output = run_with_args("verify_units/init/init_std_unsound_17", CMD_VERIFY_TARGETED);
    assert_unproved(&output, "unsound_symbolic_odd_even_zero", "Init");
}

#[test]
fn init_std_unsound_18() {
    let output = run_with_args("verify_units/init/init_std_unsound_18", CMD_VERIFY_TARGETED);
    assert_unproved(&output, "unsound_loop_odd_even_zero", "Init");
}
