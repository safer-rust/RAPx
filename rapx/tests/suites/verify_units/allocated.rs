// Allocated
sound_tests! {
    allocated_sound_01: "verify_units/allocated/allocated_sound_01" => "sound_stack_local_allocated",
    allocated_sound_02: "verify_units/allocated/allocated_sound_02" => "sound_slice_prefix_allocated",
    allocated_sound_03: "verify_units/allocated/allocated_sound_03" => "sound_live_vec_allocated",
    allocated_sound_04: "verify_units/allocated/allocated_sound_04" => "sound_live_box_allocated",
    allocated_sound_05: "verify_units/allocated/allocated_sound_05" => "sound_branch_selects_live_local",
    allocated_sound_06: "verify_units/allocated/allocated_sound_06" => "sound_loop_slice_element_allocated",
    allocated_sound_07: "verify_units/allocated/allocated_sound_07" => "sound_scc_selects_live_array",
    allocated_sound_08: "verify_units/allocated/allocated_sound_08" => "sound_intra_returns_slice_pointer",
    allocated_sound_09: "verify_units/allocated/allocated_sound_09" => "sound_chunks_exact",
    allocated_sound_10: "verify_units/allocated/allocated_sound_10" => "sound_boxed_generic_struct_allocated",
    allocated_sound_11: "verify_units/allocated/allocated_sound_11" => "sound_local_view_not_returned",
    // Views returned in a tuple that point into a parameter, a local view that
    // is not returned, and returned views of a function with an unwind exit.
    allocated_sound_12: "verify_units/allocated/allocated_sound_12" => "split_param",
    allocated_sound_12_local_used_inside: "verify_units/allocated/allocated_sound_12" => "local_used_inside",
    allocated_sound_12_tail_after_call: "verify_units/allocated/allocated_sound_12" => "tail_after_call",
    allocated_sound_12_split_after_call: "verify_units/allocated/allocated_sound_12" => "split_after_call",
}

unsound_tests! {
    allocated_unsound_01: "verify_units/allocated/allocated_unsound_01"  => "unsound_null_not_allocated" => "Allocated",
    allocated_unsound_02: "verify_units/allocated/allocated_unsound_02"  => "unsound_stack_scope_ended" => "Allocated",
    allocated_unsound_03: "verify_units/allocated/allocated_unsound_03"  => "unsound_vec_dropped_before_use" => "Allocated",
    allocated_unsound_04: "verify_units/allocated/allocated_unsound_04"  => "unsound_empty_slice_needs_one_element" => "Allocated",
    allocated_unsound_05: "verify_units/allocated/allocated_unsound_05"  => "unsound_branch_may_select_null" => "Allocated",
    allocated_unsound_06: "verify_units/allocated/allocated_unsound_06"  => "unsound_scc_overwrites_with_null" => "Allocated",
    allocated_unsound_08: "verify_units/allocated/allocated_unsound_08"  => "unsound_slice_too_short_for_requested_len" => "Allocated",
    allocated_unsound_09: "verify_units/allocated/allocated_unsound_09"  => "unsound_intra_returns_dangling_pointer" => "Allocated",
    allocated_unsound_10: "verify_units/allocated/allocated_unsound_10" => "unsound_scc_selects_dead_temporary" => "Allocated",
    allocated_unsound_11: "verify_units/allocated/allocated_unsound_11" => "unsound_adjacent_stack_objects_do_not_merge" => "Allocated",
}

unsound_tests_multi! {
    allocated_unsound_13: "verify_units/allocated/allocated_unsound_13" => [
        "unsound_chunks_one_too_many" => "ValidPtr",
        "unsound_chunks_start_late" => "ValidPtr",
    ],
}

unsound_weak_tests! {
    allocated_unsound_14: "verify_units/allocated/allocated_unsound_14" => "unsound_any_generic_struct_pointer" => "Allocated",
    allocated_unsound_15: "verify_units/allocated/allocated_unsound_15" => "unsound_local_array_escape" => "Allocated",
    // The same escape when the views are returned in a tuple, as in
    // `split_at_unchecked`: both fields, and only the second field.
    allocated_unsound_16: "verify_units/allocated/allocated_unsound_16" => "split_local" => "Allocated",
    allocated_unsound_16_second: "verify_units/allocated/allocated_unsound_16" => "split_local_second" => "Allocated",
    allocated_unsound_16_after_call: "verify_units/allocated/allocated_unsound_16" => "split_local_after_call" => "Allocated",
}

// A slice pointer with the start of one in-bounds result and the length of
// another. `--trait-impl-limit 64` covers the impls whose `Output` is `[T]`.
#[test]
fn allocated_unsound_12() {
    let output = run_with_args(
        "verify_units/allocated/allocated_unsound_12",
        &["verify", "--mode", "targeted", "--trait-impl-limit", "64"],
    );
    let block = extract_block_after(&output, "function: unsound_mixed_span");
    assert_property_failed(block, "Allocated", "unsound_mixed_span");
    assert!(
        block.contains("result: UNSOUND") || block.contains("result: UNKNOWN"),
        "Expected the mixed span to remain unproved\n{block}"
    );
    assert_function_result(&output, "sound_same_span", "SOUND");
}

#[test]
fn allocated_unsound_07() {
    let output = run_with_args("verify_units/allocated/allocated_unsound_07", CMD_VERIFY_TARGETED);
    assert_unproved_exclusive(&output, "unsound_vec_reallocates_old_pointer", &["Allocated"]);
    assert!(output.matches("path [").count() >= 6, "{output}");
}

#[test]
fn allocated_layout_requires_range() {
    let output = run_with_args(
        "verify_units/allocated/allocated_unsound_08",
        CMD_VERIFY_TARGETED,
    );
    assert_function_result(&output, "two_uninit_slots", "SOUND");
    for name in ["one_uninit_slot", "second_uninit_slot"] {
        assert_unproved_exclusive(&output, name, &["Allocated"]);
    }
    assert_unproved_exclusive_with_result(&output, "one_generic_slot", &["Allocated"], "UNKNOWN");
}
