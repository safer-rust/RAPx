// Typed Cases
#[test]
fn typed_cases() {
    let output = run_with_args("verify_units/typed/typed_cases", CMD_VERIFY_TARGETED);
    assert_result_counts(&output, [12, 8, 0]);
    for name in ["padded_field", "reordered_field", "field_after_zst"] {
        assert_function_result(&output, name, "SOUND");
    }
    assert_function_result(&output, "sound_maybeuninit_new_as_ptr", "SOUND");
    assert_function_result(&output, "unsound_uninit_memory_as_u32", "UNSOUND");
    assert_contain(&output, "Typed | Failed");
}
