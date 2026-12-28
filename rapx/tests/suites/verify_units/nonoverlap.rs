// NonOverlap
sound_tests! {
    nonoverlap_sound_01: "verify_units/nonoverlap/nonoverlap_sound_01" => "sound_copy_nonoverlapping_adjacent",
}

sound_tests_multi! {
    // Returned references must not overlap when one of them is `&mut`.
    nonoverlap_sound_04: "verify_units/nonoverlap/nonoverlap_sound_04" => [
        "sound_two_elements",
        "sound_two_elements_written",
        "sound_adjacent",
        "sound_shared_twice",
        "sound_zero_sized",
        "sound_two_indices",
        "sound_index_array",
        "sound_range_array",
    ],
    // The same for references in a returned struct or enum.
    nonoverlap_sound_05: "verify_units/nonoverlap/nonoverlap_sound_05" => [
        "sound_split_first_chunk_mut",
        "sound_pair",
        "sound_either_variant",
        "sound_one_of_two_options",
        "sound_received_references",
        "sound_reborrow_through_references",
    ],
}

#[test]
fn nonoverlap_sound_02() {
    let output = run_with_args("verify_units/nonoverlap/nonoverlap_sound_02", CMD_VERIFY_TARGETED);
    for function in [
        "sound_copy_nonoverlapping_disjoint",
        "sound_zero_copy_same_pointer",
        "sound_symbolic_disjoint_copy",
    ] {
        assert_function_result(&output, function, "SOUND");
    }
    for function in [
        "sound_projected_ranges",
        "PointerPair::sound_forward_projected_ranges",
    ] {
        assert_function_result(&output, function, "SOUND");
        let block = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(&block, "NonOverlap | Proved");
    }
    for function in [
        "overlapping_projected_ranges",
        "PointerPair::overlapping_replaced_range",
    ] {
        assert_function_result(&output, function, "UNSOUND");
        let block = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(&block, "NonOverlap | Failed");
    }
    assert_function_result(&output, "sound_loop_ranges", "SOUND");
    assert_function_result(&output, "overlapping_loop_ranges", "UNKNOWN");
    let proof = extract_block_after(&output, "function: overlapping_loop_ranges");
    assert_contain(proof, "first entry) NonOverlap(");
    let (_, backedge) = proof.split_once("backedge) NonOverlap(").unwrap();
    assert_contain(backedge, "NonOverlap | Unknown");
}

#[test]
fn nonoverlap_sound_03() {
    let output = run_with_args("verify_units/nonoverlap/nonoverlap_sound_03", CMD_VERIFY_TARGETED);
    for function in [
        "sound_forward_indices",
        "sound_forward_ranges",
        "sound_forward_inclusive_ranges",
        "sound_forward_some",
        "sound_live_slices",
    ] {
        assert_function_result(&output, function, "SOUND");
    }
    assert_function_result(&output, "sound_forward_symbolic_indices", "SOUND");
}

unsound_tests_multi! {
    nonoverlap_unsound_02: "verify_units/nonoverlap/nonoverlap_unsound_02" => [
        "unsound_forward_indices" => "NonOverlap",
        "unsound_forward_another" => "NonOverlap",
        "unsound_duplicate_symbolic_index" => "NonOverlap",
        "unsound_ranges_from_zero" => "NonOverlap",
        "unsound_live_slices" => "Alias",
    ],
    nonoverlap_unsound_03: "verify_units/nonoverlap/nonoverlap_unsound_03" => [
        "unsound_first_twice" => "NonOverlap",
        "unsound_first_twice_in_array" => "NonOverlap",
        "unsound_first_twice_written" => "NonOverlap",
        "unsound_partial_overlap" => "NonOverlap",
        "unsound_two_indices" => "NonOverlap",
        "unsound_index_array" => "NonOverlap",
    ],
    nonoverlap_unsound_04: "verify_units/nonoverlap/nonoverlap_unsound_04" => [
        "unsound_split_first_chunk_mut" => "NonOverlap",
        "unsound_pair" => "NonOverlap",
        "unsound_two_options" => "NonOverlap",
    ],
}

// The VM does not know where the `&mut` points, so it cannot compare the two
// references, or tell that they are alive.
#[test]
fn nonoverlap_unsound_05() {
    let output = run_with_args("verify_units/nonoverlap/nonoverlap_unsound_05", CMD_VERIFY_TARGETED);
    assert_unproved_exclusive_with_result(
        &output,
        "unsound_reborrow_twice",
        &["NonOverlap", "Alive"],
        "UNKNOWN",
    );
}

#[test]
fn manually_drop_reinit_cases() {
    let output = run_with_args("verify_units/init/manually_drop_reinit", CMD_VERIFY_TARGETED);
    assert_verdicts(&output, &[
        ("SOUND", &[
            "sound_reinitialize_after_drop",
            "sound_reinitialize_box_after_drop",
            "sound_moved_payload_stays_allocated",
        ]),
        ("UNSOUND", &[
            "unsound_double_drop_box",
            "unsound_branch_drop_then_use",
            "reject_released_box_storage",
        ]),
    ]);
    let proof = extract_block_after(&output, "function: reject_released_box_storage");
    assert_contain(proof, "Allocated | Failed");
}

#[test]
fn nonoverlap_unsound_01() {
    let output = run_with_args("verify_units/nonoverlap/nonoverlap_unsound_01", CMD_VERIFY_TARGETED);
    assert_unproved_exclusive(
        &output,
        "unsound_copy_nonoverlapping_overlap",
        &["NonOverlap"],
    );
    assert_function_result(&output, "unsound_symbolic_overlapping_copy", "UNSOUND");
    let block = extract_block_after(&output, "function: unsound_symbolic_overlapping_copy");
    assert_contain(&block, "NonOverlap | Failed");
}
