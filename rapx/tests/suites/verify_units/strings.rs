// ValidCString
#[test]
fn validcstring_std_sound_05() {
    let output = run_with_args("verify_units/valid_cstr/validcstring_std_sound_05", CMD_VERIFY_TARGETED);
    assert_result_counts(&output, [1, 1, 0]);
    assert_function_result(&output, "sound_input_slice_exact_match", "SOUND");
    assert_function_result(&output, "unsound_input_slice_mismatch", "UNSOUND");
}

sound_tests! {
    validcstring_std_sound_01: "verify_units/valid_cstr/validcstring_std_sound_01" => "sound_literal_bytes_with_nul",
    validcstring_std_sound_02: "verify_units/valid_cstr/validcstring_std_sound_02" => "sound_variable_bytes_with_guard",
    validcstring_std_sound_03: "verify_units/valid_cstr/validcstring_std_sound_03" => "sound_static_from_ptr",
    validcstring_std_sound_04: "verify_units/valid_cstr/validcstring_std_sound_04" => "sound_branch_selects_valid_source",
    validcstring_std_sound_06: "verify_units/valid_cstr/validcstring_std_sound_06" => "sound_vec_with_nul_from_variables",
    validcstring_std_sound_07: "verify_units/valid_cstr/validcstring_std_sound_07" => "sound_loop_builds_valid_c_string",
    validcstring_std_sound_08: "verify_units/valid_cstr/validcstring_std_sound_08" => "sound_from_ptr_suffix_after_add",
    validcstring_std_sound_09: "verify_units/valid_cstr/validcstring_std_sound_subslice" => "sound_subslice_cstr",
}

unsound_tests! {
    validcstring_std_unsound_01: "verify_units/valid_cstr/validcstring_std_unsound_01" => "unsound_bytes_without_nul" => "ValidCString",
    validcstring_std_unsound_02: "verify_units/valid_cstr/validcstring_std_unsound_02" => "unsound_bytes_with_interior_nul" => "ValidCString",
    validcstring_std_unsound_03: "verify_units/valid_cstr/validcstring_std_unsound_03" => "unsound_static_from_ptr_without_nul" => "ValidCString",
    validcstring_std_unsound_04: "verify_units/valid_cstr/validcstring_std_unsound_04" => "unsound_branch_mixes_valid_and_invalid" => "ValidCString",
    validcstring_std_unsound_05: "verify_units/valid_cstr/validcstring_std_unsound_05" => "unsound_input_slice_only_checks_last_nul" => "ValidCString",
    validcstring_std_unsound_06: "verify_units/valid_cstr/validcstring_std_unsound_06" => "unsound_vec_with_variable_interior_nul" => "ValidCString",
    validcstring_std_unsound_08: "verify_units/valid_cstr/validcstring_std_unsound_08" => "unsound_nested_scc_switches_to_invalid" => "ValidCString",
    validcstring_std_unsound_10: "verify_units/valid_cstr/validcstring_std_unsound_subslice" => "unsound_subslice_cstr" => "ValidCString",
}

#[test]
#[ignore = "bounded loop enumeration misses the interior NUL write"]
fn validcstring_std_unsound_07() {
    let output = run_with_args(
        "verify_units/valid_cstr/validcstring_std_unsound_07",
        CMD_VERIFY_TARGETED,
    );
    assert_unproved_exclusive(&output, "unsound_loop_writes_interior_nul", &["ValidCString"]);
}

unsound_weak_tests! {
    validcstring_std_unsound_09: "verify_units/valid_cstr/validcstring_std_unsound_09" => "unsound_from_ptr_suffix_without_nul" => "ValidCString",
}

// ValidString
sound_tests! {
    validstring_std_sound_01: "verify_units/valid_string/validstring_std_sound_01" => "sound_valid_utf8_literal",
    validstring_std_sound_02: "verify_units/valid_string/validstring_std_sound_01" => "sound_utf8_suffix",
    validstring_std_sound_03: "verify_units/valid_string/validstring_std_sound_01" => "sound_utf8_iter",
    validstring_std_sound_04: "verify_units/valid_string/validstring_std_sound_01" => "sound_path_constrained_utf8_len",
    string_as_ptr_sound_01: "verify_units/validptr/string_as_ptr_sound_01" => "sound_string_as_ptr",
}

unsound_tests! {
    validstring_std_unsound_01: "verify_units/valid_string/validstring_std_unsound_01" => "unsound_invalid_utf8_literal" => "ValidString",
    validstring_std_unsound_02: "verify_units/valid_string/validstring_std_unsound_01" => "unsound_truncated_utf8" => "ValidString",
    validstring_std_unsound_03: "verify_units/valid_string/validstring_std_unsound_01" => "unsound_truncated_utf8_iter" => "ValidString",
    validstring_std_unsound_04: "verify_units/valid_string/validstring_std_unsound_01" => "unsound_path_constrained_utf8_len" => "ValidString",
}

#[test]
fn validstring_contract_range() {
    let output = run_with_args("verify_units/valid_string/validstring_std_unsound_01", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "unproved_utf8_extension", "UNKNOWN");
    assert_property_failed(extract_block_after(&output, "function: unproved_utf8_extension"), "ValidString", "unproved_utf8_extension");
    assert_function_result(&output, "ambiguous_utf8_len", "UNKNOWN");
}

#[test]
fn validcstring_ranges() {
    let output = run_with_args("verify_units/valid_cstr/ranges", CMD_VERIFY_TARGETED);
    for name in [
        "first_terminator", "non_utf8", "spare_capacity", "exact_literal", "appends_nul",
        "no_payload", "before_terminator", "terminated_suffix", "empty_by_branch", "valid_second",
    ] {
        assert_function_result(&output, name, "SOUND");
    }
    for name in [
        "interior_only", "terminator_outside", "wrong_literal", "changed_length",
        "overwritten", "already_terminated", "includes_terminator", "invalid_second",
    ] {
        let block = extract_block_after(&output, &format!("function: {name}"));
        assert_contain(block, "ValidCString | Failed");
        assert_function_result(&output, name, "UNSOUND");
    }
}
