// Init
sound_tests_multi! {
    init_std_sound_01: "verify_units/init/init_std_sound_01" => [
        "sound_assume_init_read_after_write",
        "sound_assume_init_after_write",
        "sound_branch_local_init",
        "sound_intra_helper_initializes",
    ],
    init_std_sound_05: "verify_units/init/init_std_sound_05" => [
        "sound_loop_initializes_slice",
        "sound_len_bound_loop_initializes_slice" => "LIKELY SOUND (with loop bound)",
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
    init_std_sound_11: "verify_units/init/init_std_sound_11" => [
        "sound_write_valid_bool",
        "sound_write_through_wrapper",
        "sound_write_byte_into_byte_field",
        "sound_copy_bytes_into_integers",
        "sound_write_byte_next_to_pointer",
        "sound_swap_chars_in_chunks",
    ],
    init_std_sound_12: "verify_units/init/init_std_sound_12" => [
        "sound_swap_through_read_value",
        "sound_shift_and_restore_first",
        "sound_replace_and_return_old",
        "sound_forget_read_value",
        "sound_unused_buffer_copy",
        "sound_guard_writes_value_back",
        "sound_copy_with_copy_contract",
        "sound_copy_with_alias_contract",
        "sound_copy_shared_iterators",
    ],
    init_std_sound_13: "verify_units/init/init_std_sound_13" => [
        "sound_view_as_slice",
        "sound_view_tail_as_slice",
        "sound_view_as_array",
        "sound_view_arrays_as_elements",
    ],
    init_std_sound_14: "verify_units/init/init_std_sound_14" => [
        "sound_bools_as_bytes",
        "sound_elements_as_array",
        "sound_value_as_cell",
        "sound_struct_as_first_field",
        "sound_checked_byte_as_bool",
        "sound_promised_view",
        "sound_promised_align_to",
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
    init_std_unsound_06: "verify_units/init/init_std_unsound_06" => "unsound_from_raw_parts_uninitialized" => "Init",
    init_std_unsound_08: "verify_units/init/init_std_unsound_08" => "unsound_len_bound_loop_skips_even_indices" => "Init",
    init_std_unsound_09: "verify_units/init/init_std_unsound_09" => "unsound_write_past_path_limit" => "Init",
}

unsound_tests_multi! {
    init_std_unsound_01: "verify_units/init/init_std_unsound_01" => [
        "unsound_assume_init_read_without_write" => "Init",
        "unsound_assume_init_without_write" => "Init",
        "unsound_conditional_write_then_assume" => "Init",
        "unsound_write_different_slot" => "Init",
        "unsound_intra_helper_maybe_initializes" => "Init",
    ],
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
    init_std_unsound_23: "verify_units/init/init_std_unsound_23" => [
        "unsound_write_invalid_bool" => "Init",
        "unsound_write_byte_into_generic" => "Init",
        "unsound_write_byte_into_bool_field" => "Init",
        "unsound_write_through_byte_view" => "Init",
        "unsound_copy_bytes_into_bools" => "Init",
        "unsound_copy_bytes_over_bool_field" => "Init",
        "unsound_write_byte_over_aliased_pointer" => "Init",
    ],
    init_std_unsound_24: "verify_units/init/init_std_unsound_24" => [
        "unsound_copy_over_another_element" => "Init",
        "unsound_copy_over_another_slice" => "Init",
        "unsound_swap_without_last_copy" => "Init",
        "unsound_shift_without_restoring" => "Init",
        "unsound_move_elements_in_loop" => "Init",
        "unsound_drop_read_value" => "Init",
        "unsound_drop_read_value_in_box" => "Init",
        "unsound_store_read_value_elsewhere" => "Init",
        "unsound_call_before_write_back" => "Init",
        "unsound_duplicate_mutable_references" => "Init",
        "unsound_copy_with_clone_contract" => "Init",
    ],
    init_std_unsound_25: "verify_units/init/init_std_unsound_25" => [
        "unsound_view_as_slice" => "Init",
        "unsound_view_tail_as_slice" => "Init",
        "unsound_view_as_array" => "Init",
        "unsound_view_arrays_as_elements" => "Init",
    ],
}

#[test]
fn init_std_unsound_26() {
    let output = run_with_args("verify_units/init/init_std_unsound_26", CMD_VERIFY_TARGETED);
    for function in [
        "unsound_bytes_as_bools",
        "unsound_integer_as_char",
        "unsound_second_field_as_bool",
        "unsound_padding_as_bytes",
        "unsound_view_after_write",
        "unsound_promised_view_after_write",
    ] {
        assert_unproved_exclusive(&output, function, &["Init"]);
    }
    // Some choices of the two types are valid.
    assert_function_result(&output, "unsound_generic_view", "UNKNOWN");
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
    let uninitialized = [
        "unsound_literal_false",
        "unsound_wrapper_runtime_flag",
        "unsound_wrapper_literal_true",
    ];
    assert_verdicts(&output, &[
        ("SOUND", &["maybe_init_slot", "sound_literal_true"]),
        ("UNSOUND", &uninitialized),
    ]);
    for function in uninitialized {
        let block = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(block, "Init | Failed");
    }
}

// Pin Init while allowing other properties to fail at the same checkpoint.
unsound_weak_tests! {
    init_std_unsound_07: "verify_units/init/init_std_unsound_07" => "unsound_from_raw_parts_wrong_element_type" => "Init",
    init_std_unsound_10: "verify_units/init/init_std_unsound_10" =>
        "unsound_partial_write_then_read_two"
        | "unsound_raw_write_leaves_second_element_uninitialized"
        | "unsound_symbolic_write_leaves_other_element_uninitialized" => "Init",
    init_std_unsound_14: "verify_units/init/init_std_unsound_14" =>
        "unsound_raw_even_zero"
        | "unsound_raw_even_two"
        | "unsound_projected_even_zero"
        | "unsound_symbolic_odd_even_zero"
        | "unsound_loop_odd_even_zero" => "Init",
}

#[test]
fn uninit_hazard() {
    let output = run_with_args("verify_units/init/uninit_hazard", CMD_VERIFY_TARGETED);
    for (function, result, verdict) in [
        ("invalid_integer", "UNSOUND", "Failed"),
        ("overwritten_integer", "UNSOUND", "Failed"),
        ("valid_storage", "SOUND", "Proved"),
        ("valid_unit", "SOUND", "Proved"),
        ("generic_value", "UNKNOWN", "Unknown"),
    ] {
        assert_function_result(&output, function, result);
        let block = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(block, &format!("[hazard] Uninit | {verdict}"));
    }
}
