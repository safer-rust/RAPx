// Align
sound_tests! {
    align_sound_01: "verify_units/align/align_sound_01"  => "sound_named_contract_binds_callsite_arg",
    align_sound_02: "verify_units/align/align_sound_02"  => "sound_enum_paths_inside_scc" => "LIKELY SOUND (with loop bound)",
    align_sound_03: "verify_units/align/align_sound_03"  => "sound_scc_selects_aligned_source" => "LIKELY SOUND (with loop bound)",
    align_sound_04: "verify_units/align/align_sound_04"  => "sound_scc_computes_aligned_offset" => "LIKELY SOUND (with loop bound)",
    align_sound_05: "verify_units/align/align_sound_05"  => "sound_nested_scc_controller" => "LIKELY SOUND (with loop bound)",
    align_sound_06: "verify_units/align/align_sound_06"  => "sound_iteration_count_switches_aligned_offsets" => "LIKELY SOUND (with loop bound)",
    align_sound_07: "verify_units/align/align_sound_07"  => "sound_unrelated_scc_does_not_pollute_align" => "LIKELY SOUND (with loop bound)",
    align_sound_08: "verify_units/align/align_sound_08"  => "sound_unrelated_nested_scc_with_bad_scratch" => "LIKELY SOUND (with loop bound)",
    align_sound_09: "verify_units/align/align_sound_09"  => "sound_pre_scc_guard_with_scc_offsets" => "LIKELY SOUND (with loop bound)",
    align_sound_10: "verify_units/align/align_sound_10" => "sound_scc_internal_noise_ignored" => "LIKELY SOUND (with loop bound)",
    align_sound_11: "verify_units/align/align_sound_11" => "sound_helper_with_conjunctive_guard",
    align_sound_12: "verify_units/align/align_sound_12" => "sound_nested_if_before_helper",
    align_sound_13: "verify_units/align/align_sound_13" => "sound_helper_return_paths_all_aligned",
    align_sound_14: "verify_units/align/align_sound_14" => "sound_multi_hop_helper",
    align_sound_15: "verify_units/align/align_sound_15" => "sound_unrelated_condition_ignored",
    align_sound_16: "verify_units/align/align_sound_16" => "sound_add_sub_chain",
    align_sound_17: "verify_units/align/align_sound_17" => "sound_offset_zero_preserves_align",
    align_sound_18: "verify_units/align/align_sound_18" => "sound_usize_round_trip",
    align_sound_19: "verify_units/align/align_sound_19" => "sound_usize_add_guarded",
    align_sound_20: "verify_units/align/align_sound_20" => "sound_usize_mul_div_offset",
    align_sound_21: "verify_units/align/align_sound_21" => "sound_repr_c_field",
    align_sound_22: "verify_units/align/align_sound_22" => "sound_repr_align_object",
    align_sound_23: "verify_units/align/align_sound_23" => "sound_zst_trivial_alignment",
    align_sound_24: "verify_units/align/align_sound_24" => "sound_trait_bound_cross_cast",
    align_sound_25: "verify_units/align/align_sound_25" => "sound_contract_type_param_binds_concrete",
    align_sound_26: "verify_units/align/align_sound_26" => "sound_contract_type_param_binds_generic",
}

#[test]
fn align_required_const() {
    let output = run_with_args("verify_units/align/align_sound_27", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "cast_words", "SOUND");
    assert_function_result(&output, "cast_words_mut", "SOUND");
}

unsound_tests! {
    align_unsound_01: "verify_units/align/align_unsound_01"  => "unsound_enum_paths_inside_scc" => "Align",
    align_unsound_02: "verify_units/align/align_unsound_02"  => "unsound_scc_selects_mixed_source" => "Align",
    align_unsound_03: "verify_units/align/align_unsound_03"  => "unsound_scc_computes_misaligned_offset" => "Align",
    align_unsound_04: "verify_units/align/align_unsound_04"  => "unsound_nested_scc_controller" => "Align",
    align_unsound_05: "verify_units/align/align_unsound_05"  => "unsound_iteration_count_can_leave_unaligned" => "Align",
    align_unsound_06: "verify_units/align/align_unsound_06"  => "unsound_pre_scc_guard_overwritten_by_scc" => "Align",
    align_unsound_07: "verify_units/align/align_unsound_07"  => "unsound_scc_guard_only_on_one_branch" => "Align",
    align_unsound_08: "verify_units/align/align_unsound_08"  => "unsound_helper_with_disjunctive_guard" => "Align",
    align_unsound_09: "verify_units/align/align_unsound_09"  => "unsound_helper_return_path_selects_bad_ptr" => "Align",
    align_unsound_10: "verify_units/align/align_unsound_10" => "unsound_multi_hop_missing_offset_guard" => "Align",
    align_unsound_11: "verify_units/align/align_unsound_11" => "unsound_sub_missing_guard" => "Align",
    align_unsound_12: "verify_units/align/align_unsound_12" => "unsound_byte_offset_one" => "Align",
    align_unsound_13: "verify_units/align/align_unsound_13" => "unsound_usize_add_missing_offset_guard" => "Align",
    align_unsound_14: "verify_units/align/align_unsound_14" => "unsound_repr_packed_field" => "Align",
    align_unsound_15: "verify_units/align/align_unsound_15" => "unsound_four_phase_scc_alignment" => "Align",
    align_unsound_16: "verify_units/align/align_unsound_16" => "unsound_trait_bound_cross_cast" => "Align",
    align_unsound_17: "verify_units/align/align_unsound_17" => "unsound_contract_type_param_binds_generic" => "Align",
}

#[test]
fn align_extended_unsound_cases() {
    let output = run_with_args("verify_units/align/align_unsound_18", CMD_VERIFY_TARGETED);
    assert_unproved_exclusive(&output, "unsound_unbounded_generic_cross_cast", &["Align"]);
    assert_function_result(&output, "unsound_vec_u8_buffer_alignment", "UNSOUND");
    let wide = extract_block_after(&output, "function: unsound_wide_call_argument");
    assert_contain(wide, "Align | Failed");
    assert_function_result(&output, "unsound_wide_call_argument", "UNSOUND");
    assert_function_result(&output, "sound_wide_call_argument", "SOUND");
    assert_function_result(&output, "sound_trait_assoc_const_argument", "SOUND");
    assert_function_result(&output, "misaligned_zst_address", "UNSOUND");
    assert_contain(
        &extract_block_after(&output, "function: misaligned_zst_address"),
        "Align | Failed",
    );
    assert_function_result(&output, "aligned_zst_address", "SOUND");
    assert_contain(&output, "Align | Failed");
}

#[test]
fn align_projection_pointee_cases() {
    let output = run_with_args("verify_units/align/align_unsound_19", CMD_VERIFY_TARGETED);
    let unsound = extract_block_after(&output, "function: unsound_projection_pointee");
    assert_contain(unsound, "Align | Failed");
    assert_function_result(&output, "unsound_projection_pointee", "UNSOUND");
    assert_function_result(&output, "sound_projection_pointee", "SOUND");
}

unsound_weak_tests! {
    align_unsound_20: "verify_units/align/align_unsound_20" => "unsound_misaligned_array_chunks" => "Align",
}

// A swap or copy must check its second pointer as well as its first.
unsound_tests_multi! {
    align_unsound_21: "verify_units/align/align_unsound_21" => [
        "unsound_swap_y_unaligned" => "Align",
        "unsound_copy_dst_unaligned" => "Align",
    ],
}
