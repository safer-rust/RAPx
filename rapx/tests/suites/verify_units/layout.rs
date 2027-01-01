// NoPadding (intrinsics::raw_eq) Cases
sound_tests! {
    raw_eq_sound_01: "verify_units/no_padding/raw_eq_sound_01" => "sound_raw_eq_no_padding",
}

unsound_tests! {
    raw_eq_unsound_01: "verify_units/no_padding/raw_eq_unsound_01" => "unsound_raw_eq_padded" => "NoPadding",
}

// SubsliceTransmute
sound_tests! {
    subslice_transmute_sound_contract: "verify_units/subslice_transmute/subslice_transmute_sound" => "align_to_u8_sound",
}

#[test]
fn subslice_transmute_layout_cases() {
    let output = run_with_args("verify_units/subslice_transmute/subslice_transmute_unsound", CMD_VERIFY_TARGETED);
    assert_verdicts(&output, &[
        ("SOUND", &[
            "align_without_contract_u32",
            "align_without_contract_u16",
            "align_without_contract_u8",
        ]),
        ("UNSOUND", &["align_without_contract_generic", "unsound_align_to_bool_from_bytes"]),
    ]);
    assert_contain(&output, "SubsliceTransmute | Failed");
    // The three views it returns are otherwise valid at exit.
    assert_unproved_exclusive(&output, "align_without_contract_generic", &["SubsliceTransmute"]);
}

unsound_tests_multi! {
    subslice_transmute_unsound_nonzero: "verify_units/subslice_transmute/subslice_transmute_nonzero" => [
        "align_to_nonzero_u16" => "SubsliceTransmute",
        "align_to_nonzero_u32" => "SubsliceTransmute",
        "align_to_nonzero_u8" => "SubsliceTransmute",
    ],
}

#[test]
fn size_contract_layout() {
    let output = run_with_args("verify_units/size/layout", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "public_zst_offset", "SOUND");
    assert_function_result(&output, "intrinsic_non_zst_offset", "SOUND");
    assert_function_result(&output, "intrinsic_zst_offset", "UNSOUND");
    assert_contain(extract_block_after(&output, "function: intrinsic_zst_offset"), "NonZST | Failed");
    assert_function_result(&output, "exact_size", "SOUND");
    assert_function_result(&output, "union_field_bound", "SOUND");
    assert_function_result(&output, "tuple_field_read", "SOUND");
    for name in ["packed_field_alignment", "union_field_sum", "array_element_stride", "strict_slice_limit"] {
        assert_function_result(&output, name, "UNSOUND");
        assert_contain(extract_block_after(&output, &format!("function: {name}")), "ValidNum | Failed");
    }
    for name in ["dynamic_alignment", "layout_size_limit", "excludes_three", "literal_alignment"] {
        assert_function_result(&output, name, "SOUND");
    }
    assert_function_result(&output, "dynamic_misalignment", "UNSOUND");
    assert_contain(extract_block_after(&output, "function: possibly_zero_divisor"), "divisor is provably nonzero");
    assert_function_result(&output, "aligned_empty", "SOUND");
    assert_function_result(&output, "ignores_alignment", "UNSOUND");
    assert_function_result(&output, "possibly_zero_divisor", "UNKNOWN");
    assert_function_result(&output, "wrong_size", "UNSOUND");
    assert_function_result(&output, "guarded_size", "SOUND");
    assert_function_result(&output, "missing_metadata", "UNKNOWN");
    assert_function_result(&output, "nullable_does_not_imply_nonnull", "UNSOUND");
    assert_function_result(&output, "neither_null_nor_aligned", "UNSOUND");
    for name in ["assumed_size", "known_null", "assumed_null", "guarded_null", "nullable_aligned"] {
        assert_function_result(&output, name, "SOUND");
    }
    for name in ["known_non_null", "unconstrained_ptr"] {
        assert_function_result(&output, name, "UNSOUND");
        assert_contain(extract_block_after(&output, &format!("function: {name}")), "Null | Failed");
    }
}

#[test]
fn contract_layout_rules() {
    let output = run_with_args("verify_units/contracts/layout_rules", CMD_VERIFY_TARGETED);
    for name in ["same_width", "empty_array", "literal_array_size", "generic_array_size"] {
        assert_function_result(&output, name, "SOUND");
    }
    for name in [
        "wrong_width",
        "from_zst",
        "invalid_bits",
        "nested_padding",
        "wrong_array_size",
        "wrong_generic_array_size",
    ] {
        assert_function_result(&output, name, "UNSOUND");
    }
    assert_function_result(&output, "unknown_width", "UNKNOWN");
    assert_function_result(&output, "unsized_tail", "UNKNOWN");
    assert_function_result(&output, "sized_tail", "SOUND");
}

#[test]
fn allocator_postconditions() {
    let output = run_with_args("verify_units/contracts/allocator", CMD_VERIFY_TARGETED);
    for (name, result) in [("Reject", "SOUND"), ("Empty", "SOUND"), ("Short", "UNSOUND"), ("One", "SOUND")] {
        let block = output.split(&format!("impl for: {name}\n")).nth(1).unwrap()
            .split("result: ").nth(1).unwrap();
        assert!(block.starts_with(result), "{name}: {block}");
    }
    assert_contain(&output, "return.unwrap_if_ok().len() >= layout.size()) | Failed");
}
