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
        assert_successful_verdict(&output, function);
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
    assert_function_result(&output, "sound_loop_next_link", "SOUND");
    assert_function_result(&output, "overlapping_loop_next_link", "UNKNOWN");
    let proof = extract_block_after(&output, "function: overlapping_loop_next_link");
    assert_contain(proof, "first entry) NonOverlap(");
    assert_contain(proof, "incoming heap state does not establish the pointer invariant");
    assert_function_result(&output, "overlapping_loop_rebound_next_link", "UNKNOWN");
    let proof = extract_block_after(&output, "function: overlapping_loop_rebound_next_link");
    assert_contain(proof, "incoming paths | SOUND");
    let (_, backedge) = proof.split_once("backedge) NonOverlap(").unwrap();
    assert_contain(backedge, "NonOverlap | Unknown");
    let proof = extract_block_after(&output, "function: sound_drop_two_nodes");
    assert_contain(proof, "loop contract proof: SOUND");
    assert_contain(proof, "reachable backedges | SOUND");
    assert_contain(proof, "OwnedList | Proved");
    assert_contain(proof, "raw-ptr-deref");
    assert_contain(proof, "alloc::boxed::from_raw");
    assert_function_result(&output, "sound_drop_two_nodes", "SOUND");
    assert_function_result(&output, "overlapping_two_node_cycle", "UNSOUND");
    let proof = extract_block_after(&output, "function: overlapping_two_node_cycle");
    assert_contain(proof, "first entry) OwnedList(");
    assert_contain(proof, "OwnedList | Failed");
    assert_function_result(&output, "reject_detached_owned_list_head", "UNSOUND");
    let proof = extract_block_after(&output, "function: reject_detached_owned_list_head");
    assert_contain(proof, "OwnedList | Failed");

    let limited = run_with_args(
        "verify_units/nonoverlap/nonoverlap_sound_02",
        &["verify", "--mode", "targeted", "--aggressive", "--path-limit", "2"],
    );
    let proof = extract_block_after(&limited, "function: sound_drop_two_nodes");
    assert_contain(proof, "loop contract proof: UNKNOWN");
    assert_contain(proof, "result: LIKELY SOUND (with path limit, loop bound)");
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
        assert_successful_verdict(&output, function);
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
    assert_result_counts(&output, [3, 3, 0]);
    assert_function_result(&output, "unsound_branch_drop_then_use", "UNSOUND");
    assert_function_result(&output, "sound_moved_payload_stays_allocated", "SOUND");
    assert_function_result(&output, "reject_released_box_storage", "UNSOUND");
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
