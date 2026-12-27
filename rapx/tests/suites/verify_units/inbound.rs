// InBound
#[test]
fn index_in_bound_trait_postcondition() {
    let output = run_with_args("verify_units/inbound/index_in_bound_trait_01", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "guarded_index", "SOUND");
    assert_contain(
        extract_block_after(&output, "function: guarded_index"),
        "IndexInBound | Proved",
    );
}

sound_tests! {
    inbound_sound_01: "verify_units/inbound/inbound_sound_01" => "sound_ptr_add_guarded",
    inbound_sound_02: "verify_units/inbound/inbound_sound_02" => "sound_from_raw_parts_prefix_two",
    inbound_sound_03: "verify_units/inbound/inbound_sound_03" => "sound_get_unchecked_generic",
    inbound_sound_04: "verify_units/inbound/inbound_sound_04" => "sound_copy_nonoverlapping_one",
    inbound_sound_05: "verify_units/inbound/inbound_sound_05" => "sound_intra_slice_add_guarded",
    inbound_sound_06: "verify_units/inbound/inbound_sound_06" => "sound_scc_loop_index_guard",
    inbound_std_sound_01: "verify_units/inbound/inbound_std_sound_01" => "sound_std_get_unchecked",
    inbound_std_sound_02: "verify_units/inbound/inbound_std_sound_02" => "sound_std_copy_nonoverlapping",
    inbound_sound_07: "verify_units/inbound/inbound_sound_07"  => "sound_scalar_index_guard",
    inbound_sound_08: "verify_units/inbound/inbound_sound_08"  => "sound_range_index_guard",
    inbound_sound_09: "verify_units/inbound/inbound_sound_09"  => "sound_std_get_unchecked_sliceindex",
    inbound_sound_10: "verify_units/inbound/inbound_sound_10" => "sound_std_range_get_unchecked",
    inbound_sound_11: "verify_units/inbound/inbound_sound_11" => "sound_vec_from_raw_parts_inbound",
    // `index - 1` is in bounds when `index >= 1` and `InBound(data, index)`
    // records the numeric `index < len` bound.
    inbound_sound_12: "verify_units/inbound/inbound_derived_index_01" => "derived_index_minus_one",
}

sound_tests_multi! {
    inbound_sound_13: "verify_units/inbound/inbound_sound_13" => [
        "sound_pushed_vec_one_past_capacity",
        "sound_reserved_vec_one_past_capacity",
        "sound_pushed_zst_vec_one_past_capacity"
    ],
    inbound_sound_zst: "verify_units/inbound/inbound_sound_zst" => [
        "sound_zst_slice_len",
        "sound_zst_index_in_bounds",
    ],
    // Raw slice pointer indexing, and index arrays such as the ones of
    // `get_disjoint_unchecked_mut`, with every index type it takes.
    inbound_sound_14: "verify_units/inbound/inbound_sound_14" => [
        "sound_raw_slice_at",
        "sound_index_array_elements",
        "sound_range_array_clone",
        "sound_disjoint_indices",
        "sound_raw_slice_range",
        "sound_disjoint_ranges",
        "sound_inclusive_range_array",
        "sound_copy_range_array",
        "sound_copy_inclusive_range_array",
        "sound_inclusive_prefix",
        "sound_suffix_at_end",
        "sound_full_range",
        "sound_prefix_from_suffix",
    ],
    // `assume_init` keeps the elements written into a `MaybeUninit` array.
    inbound_sound_15: "verify_units/inbound/inbound_sound_15" => [
        "sound_written_pointer_array",
        "sound_pointer_array_cast_in_callee",
    ],
    // A subslice has its own length, also after a reborrow in a generic callee.
    inbound_sound_16: "verify_units/inbound/inbound_sound_16" => [
        "sound_first_of_subslice",
        "sound_checked_subslice",
    ],
    // A slice can be empty although its pointer is not null.
    inbound_sound_17: "verify_units/inbound/inbound_sound_17" => [
        "sound_first_of_short_slice",
        "sound_first_of_short_half",
    ],
    // The normal result of an inlined call is kept.
    inbound_sound_18: "verify_units/inbound/inbound_sound_18" => [
        "sound_subslice_of_range",
        "sound_element_at_range_start",
    ],
    // A reference read from an array points to its own memory, not to the array.
    inbound_sound_19: "verify_units/inbound/inbound_sound_19" => ["sound_index_into_row"],
}

unsound_tests! {
    inbound_unsound_01: "verify_units/inbound/inbound_unsound_01" => "unsound_ptr_add_without_guard" => "InBound",
    inbound_unsound_02: "verify_units/inbound/inbound_unsound_02" => "unsound_from_raw_parts_two_only_nonempty" => "InBound",
    inbound_unsound_03: "verify_units/inbound/inbound_unsound_03" => "unsound_get_unchecked_wrong_guard" => "InBound",
    inbound_unsound_04: "verify_units/inbound/inbound_unsound_04" => "unsound_copy_nonoverlapping_dst_unguarded" => "InBound",
    inbound_unsound_05: "verify_units/inbound/inbound_unsound_05" => "unsound_branch_selects_unguarded_index" => "InBound",
    inbound_unsound_06: "verify_units/inbound/inbound_unsound_06" => "unsound_scc_off_by_one" => "InBound",
    inbound_unsound_07: "verify_units/inbound/inbound_unsound_07" => "unsound_len_guard_off_by_one" => "InBound",
    inbound_unsound_08: "verify_units/inbound/inbound_unsound_08" => "unsound_inclusive_range_off_by_one" => "InBound",
    inbound_unsound_09: "verify_units/inbound/inbound_unsound_09" => "unsound_ptr_add_off_by_one" => "InBound",
    inbound_std_unsound_01: "verify_units/inbound/inbound_std_unsound_01" => "unsound_std_get_unchecked_wrong_guard" => "InBound",
    inbound_unsound_10: "verify_units/inbound/inbound_unsound_10" => "unsound_scalar_index_wrong_guard" => "InBound",
    inbound_unsound_11: "verify_units/inbound/inbound_unsound_11" => "unsound_range_index_missing_end_guard" => "InBound",
    inbound_unsound_12: "verify_units/inbound/inbound_unsound_12" => "unsound_std_range_missing_end_guard" => "InBound",
    inbound_unsound_inverted_range: "verify_units/inbound/inbound_unsound_12" => "unsound_std_range_inverted" => "InBound",
}

#[test]
#[ignore = "TODO: path-limit truncation currently reports Proved instead of Unknown"]
fn inbound_unsound_13() {
    let output = run_with_args("verify_units/inbound/inbound_unsound_13", CMD_VERIFY_TARGETED);
    assert_unproved_exclusive(&output, "unsound_index_past_path_limit", &["InBound"]);
}

unsound_weak_tests! {
    inbound_std_unsound_02: "verify_units/inbound/inbound_std_unsound_02" => "unsound_std_copy_nonoverlapping_dst_unguarded" => "ValidPtr",
}

#[test]
fn inbound_unsound_14() {
    let output = run_with_args("verify_units/inbound/inbound_unsound_14", CMD_VERIFY_TARGETED);
    for function in [
        "unsound_pushed_vec_far_add",
        "unsound_reserved_vec_far_add",
        "unsound_pushed_vec_past_capacity",
    ] {
        assert_contain(&output, &format!("function: {function}"));
        let block = extract_block_after(&output, &format!("function: {function}"));
        assert_property_failed(block, "InBound", function);
        assert!(
            block.contains("result: UNSOUND") || block.contains("result: UNKNOWN"),
            "Expected the out-of-bounds offset to remain unproved\n{block}"
        );
    }
}

unsound_tests_multi! {
    inbound_unsound_15: "verify_units/inbound/inbound_unsound_15" => [
        "unsound_index_into_shorter_view" => "InBound",
        "unsound_range_into_shorter_view" => "InBound",
    ],
    // `get_unchecked(_mut)` on a raw slice pointer checks its index.
    inbound_unsound_17: "verify_units/inbound/inbound_unsound_17" => [
        "unsound_raw_slice_next" => "InBound",
        "unsound_const_raw_slice_next" => "InBound",
        "unsound_disjoint_next" => "InBound",
        "unsound_first_with_empty_ranges" => "InBound",
        "unsound_raw_slice_range_longer" => "InBound",
        "unsound_inclusive_start_past_end" => "InBound",
    ],
    inbound_unsound_18: "verify_units/inbound/inbound_unsound_18" => [
        "unsound_written_pointer_array" => "InBound",
        "unsound_pointer_array_cast_in_callee" => "InBound",
    ],
    inbound_unsound_19: "verify_units/inbound/inbound_unsound_19" => [
        "unsound_first_of_subslice" => "InBound",
    ],
    inbound_unsound_20: "verify_units/inbound/inbound_unsound_20" => [
        "unsound_first_of_short_slice" => "InBound",
        "unsound_first_of_short_half" => "InBound",
    ],
    inbound_unsound_21: "verify_units/inbound/inbound_unsound_21" => [
        "unsound_element_at_range_end" => "InBound",
    ],
}

// The row is not known, so the index is not proved to be in it.
#[test]
fn inbound_unsound_22() {
    let output = run_with_args("verify_units/inbound/inbound_unsound_22", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "unsound_index_into_row", "UNKNOWN");
    let block = extract_block_after(&output, "function: unsound_index_into_row");
    assert_property_failed(block, "InBound", "unsound_index_into_row");
}

// A negative `offset` must not go before the start of the allocation.
#[test]
fn inbound_unsound_23() {
    let output = run_with_args("verify_units/inbound/inbound_unsound_23", CMD_VERIFY_TARGETED);
    assert_unproved_exclusive(&output, "unsound_offset_before_start", &["InBound"]);
    assert_unproved_exclusive(&output, "unsound_byte_offset_before_start", &["InBound"]);
    assert_function_result(&output, "sound_offset_back_one", "SOUND");
    assert_function_result(&output, "sound_byte_offset_back_one", "SOUND");
}

// A rule for a forward walk must not prove a backward one.
#[test]
fn inbound_unsound_24() {
    let output = run_with_args("verify_units/inbound/inbound_unsound_24", CMD_VERIFY_TARGETED);
    assert_unproved_exclusive(&output, "unsound_sub_from_reference", &["InBound"]);
    assert_unproved_exclusive(&output, "unsound_byte_sub_offset_of", &["InBound"]);
    assert_unproved_exclusive(&output, "unsound_generic_field_sub", &["InBound"]);
    assert_unproved_exclusive(&output, "unsound_field_offset_before_start", &["InBound"]);
    assert_function_result(&output, "sound_field_add_up_to_one", "SOUND");
    assert_function_result(&output, "sound_field_sub_to_first", "SOUND");
    assert_function_result(&output, "sound_field_add_to_end", "SOUND");
}

// A negative count in a contract covers the elements before the pointer.
#[test]
fn inbound_unsound_25() {
    let output = run_with_args("verify_units/inbound/inbound_unsound_25", CMD_VERIFY_TARGETED);
    assert_unproved_exclusive(&output, "unsound_left_past_start", &["InBound"]);
    assert_function_result(&output, "sound_rotate_left", "SOUND");
}

// The InBound check at `&*` of a slice pointer must cover the slice length,
// not only the first element. Reuses the mixed-span fixture of #339.
#[test]
fn inbound_unsound_16() {
    let output = run_with_args(
        "verify_units/allocated/allocated_unsound_12",
        &["verify", "--mode", "targeted", "--trait-impl-limit", "64"],
    );
    let block = extract_block_after(&output, "function: unsound_mixed_span");
    assert_property_failed(block, "InBound", "unsound_mixed_span");
    assert_function_result(&output, "sound_same_span", "SOUND");
}

// AsChunks
sound_tests_multi! {
    as_chunks_sound: "verify_units/inbound/as_chunks_sound_01" => [
        "sound_as_chunks_unchecked_exact_div",
        "sound_exact_div_guard",
        "sound_generic_exact_div",
        "sound_generic_as_chunks",
        "sound_generic_exact_div_requires",
        "sound_non_zst_flat_len",
        "sound_non_zst_flatten",
    ],
}

unsound_tests_multi! {
    as_chunks_unsound: "verify_units/inbound/as_chunks_unsound_01" => [
        "unsound_as_chunks_unchecked_missing_exact_div" => "ValidNum",
        "unsound_exact_div_missing_guard" => "ValidNum",
        "unsound_generic_exact_div" => "ValidNum",
        "unsound_zst_flat_len" => "ValidNum",
        "unsound_flat_len_wrong_count" => "ValidNum",
    ],
}
