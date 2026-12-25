// Typed Cases
#[test]
fn typed_cases() {
    let output = run_with_args("verify_units/typed/typed_cases", CMD_VERIFY_TARGETED);
    assert_result_counts(&output, [22, 13, 5]);
    for name in [
        "padded_field",
        "manually_drop_field",
        "unsafe_cell_field",
        "reordered_field",
        "field_after_zst",
        "adjacent_chars",
        "constrained_adjacent",
        "bounded_extent",
        "char_array_range",
        "empty_range",
        "constrained_empty",
        "constrained_field",
        "constrained_write",
    ] {
        assert_function_result(&output, name, "SOUND");
    }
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
        assert_function_result(&output, name, "UNKNOWN");
        let block = extract_block_after(&output, &format!("function: {name}"));
        assert_contain(block, "Typed | Unknown");
    }
    assert_function_result(&output, "sound_maybeuninit_new_as_ptr", "SOUND");
    assert_function_result(&output, "unsound_uninit_memory_as_u32", "UNSOUND");
    assert_contain(&output, "Typed | Failed");
}
