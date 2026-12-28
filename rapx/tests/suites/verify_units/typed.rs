// Typed Cases
#[test]
fn typed_cases() {
    let output = run_with_args("verify_units/typed/typed_cases", CMD_VERIFY_TARGETED);
    assert_verdicts(&output, &[
        ("SOUND", &[
            "sound_reference_source",
            "sound_slice_element_source",
            "sound_repr_c_field_source",
            "sound_generic_reference_source",
            "sound_branch_all_sources_typed",
            "sound_maybeuninit_after_write",
            "sound_maybeuninit_new_as_ptr",
            "sound_align_to_same_type",
            "padded_field",
            "reordered_field",
            "field_after_zst",
            "char_array_range",
            "adjacent_chars",
            "empty_range",
            "constrained_empty",
            "constrained_field",
            "constrained_write",
            "constrained_adjacent",
            "bounded_extent",
            "manually_drop_field",
            "unsafe_cell_field",
        ]),
        ("LIKELY SOUND (with loop bound)", &["sound_scc_preserves_typed_source"]),
        ("UNSOUND", &[
            "unsound_u8_bytes_as_u32",
            "unsound_u16_slice_as_u32",
            "unsound_uninit_memory_as_u32",
            "unsound_invalid_bool_bits",
            "unsound_invalid_char_bits",
            "unsound_invalid_enum_discriminant",
            "unsound_branch_selects_untyped_source",
            "unsound_scc_overwrites_with_untyped_source",
            "single_write_for_pair",
            "literal_overflow",
            "constrained_overflow",
            "lower_bound_overflow",
            "array_overflow",
        ]),
        ("UNKNOWN", &[
            "padded_range",
            "union_view",
            "unknown_range",
            "ambiguous_extent",
            "wrapped_range",
        ]),
    ]);
    for name in [
        "single_write_for_pair",
        "literal_overflow",
        "constrained_overflow",
        "lower_bound_overflow",
        "array_overflow",
    ] {
        assert_unproved(&output, name, "Typed");
    }
    for name in [
        "union_view",
        "wrapped_range",
        "padded_range",
        "unknown_range",
        "ambiguous_extent",
    ] {
        let block = extract_block_after(&output, &format!("function: {name}"));
        assert_contain(block, "Typed | Unknown");
    }
    assert_contain(extract_block_after(&output, "function: unsound_uninit_memory_as_u32"), "Typed | Failed");
}
