// NonNull
// Chained contract propagation through a named contract: the middle caller and
// the outer caller share one fixture, verified once.
sound_tests_multi! {
    nonnull_sound_01: "verify_units/nonnull/nonnull_sound_01" => [
        "caller_with_contract",
        "sound_chained_propagation",
    ],
}

sound_tests! {
    nonnull_sound_02: "verify_units/nonnull/nonnull_sound_02" => "sound_slice_as_ptr_branch",
    nonnull_sound_03: "verify_units/nonnull/nonnull_sound_03" => "sound_intra_helper_from_ref",
    nonnull_sound_04: "verify_units/nonnull/nonnull_sound_04" => "sound_scc_unrelated_state" => "LIKELY SOUND (with loop bound)",
    nonnull_sound_05: "verify_units/nonnull/nonnull_sound_05" => "sound_raw_arg_guarded",
    nonnull_sound_06: "verify_units/nonnull/nonnull_sound_06" => "sound_nonnull_wrapper_from_ref",
    nonnull_sound_07: "verify_units/nonnull/nonnull_sound_07" => "sound_ref_cast_copy_chain",
    nonnull_sound_08: "verify_units/nonnull/nonnull_sound_08" => "sound_nonnull_identity_result",
    nonnull_sound_09: "verify_units/nonnull/nonnull_sound_09" => "sound_no_std_nonnull_round_trip",
}

unsound_tests! {
    nonnull_unsound_01: "verify_units/nonnull/nonnull_unsound_01" => "unsound_explicit_null_constant" => "NonNull",
    nonnull_unsound_02: "verify_units/nonnull/nonnull_unsound_02" => "unsound_raw_pointer_argument" => "NonNull",
    nonnull_unsound_03: "verify_units/nonnull/nonnull_unsound_03" => "unsound_branch_selects_null" => "NonNull",
    nonnull_unsound_04: "verify_units/nonnull/nonnull_unsound_04" => "unsound_scc_overwrites_with_null" => "NonNull",
    nonnull_unsound_05: "verify_units/nonnull/nonnull_unsound_05" => "unsound_unrelated_guard" => "NonNull",
    nonnull_unsound_06: "verify_units/nonnull/nonnull_unsound_06" => "unsound_nonnull_wrapper_from_null" => "NonNull",
}

#[test]
fn nonnull_unsound_07() {
    let output = run_with_args("verify_units/nonnull/nonnull_unsound_07", CMD_VERIFY_TARGETED);
    assert_unproved(&output, "unsound_nullable_identity_result", "NonNull");
}

// ValidPtr
sound_tests! {
    validptr_sound_01: "verify_units/validptr/validptr_sound_01" => "sound_zst_dangling_valid_for_any_len",
    validptr_sound_02: "verify_units/validptr/validptr_sound_02" => "sound_stack_array_full_range",
    validptr_sound_03: "verify_units/validptr/validptr_sound_03" => "sound_slice_suffix_guarded",
    validptr_sound_04: "verify_units/validptr/validptr_sound_04" => "sound_scc_each_slice_element" => "LIKELY SOUND (with loop bound)",
    validptr_sound_05: "verify_units/validptr/validptr_sound_05" => "sound_signed_suffix_guarded",
    validptr_sound_06: "verify_units/validptr/validptr_sound_06" => "sound_signed_division_selects_in_bounds_read",
    validptr_sound_08: "verify_units/validptr/validptr_sound_08" => "sound_array_chunks",
}

sound_tests_multi! {
    validptr_sound_09: "verify_units/validptr/validptr_sound_09" => [
        "sound_halves_after_constant_division",
        "sound_inline_const_divisor",
    ],
}

#[test]
fn validptr_sound_07() {
    let output = run_with_args("verify_units/validptr/validptr_sound_07", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "sound_unsigned_not_selects_in_bounds_read", "SOUND");
}

unsound_tests! {
    validptr_unsound_01: "verify_units/validptr/validptr_unsound_01" => "unsound_non_zst_dangling_not_allocated" => "ValidPtr",
    validptr_unsound_02: "verify_units/validptr/validptr_unsound_02" => "unsound_one_past_requires_one_element" => "ValidPtr",
    validptr_unsound_03: "verify_units/validptr/validptr_unsound_03" => "unsound_stack_array_len_too_large" => "ValidPtr",
    validptr_unsound_04: "verify_units/validptr/validptr_unsound_04" => "unsound_scc_branch_uses_one_past" => "ValidPtr",
}

// A negative `start` moves `offset` before the slice, so the offset fails
// `InBound` and the access after it fails `ValidPtr`.
#[test]
fn validptr_unsound_05() {
    let output = run_with_args("verify_units/validptr/validptr_unsound_05", CMD_VERIFY_TARGETED);
    assert_unproved_exclusive(
        &output,
        "unsound_signed_suffix_missing_lower_bound",
        &["InBound", "ValidPtr"],
    );
}

// A division by a constant must not hide the path after its zero check.
unsound_tests_multi! {
    validptr_unsound_12: "verify_units/validptr/validptr_unsound_12" => [
        "unsound_halves_after_constant_division" => "ValidPtr",
        "unsound_remainder_by_constant" => "ValidPtr",
        "unsound_inline_const_divisor" => "ValidPtr",
        "unsound_early_return_before_division" => "ValidPtr",
    ],
}

// Regression for #337: narrowing 256u16 to u8 must keep the zero branch reachable.
#[test]
fn validptr_unsound_06() {
    let output = run_with_args("verify_units/validptr/validptr_unsound_06", CMD_VERIFY_TARGETED);
    assert_unproved(&output, "unsound_narrow_cast_selects_out_of_bounds_read", "ValidPtr");
}

unsound_weak_tests! {
    validptr_unsound_07: "verify_units/validptr/validptr_unsound_07" => "unsound_vec_one_past_read" => "ValidPtr",
}

#[test]
fn validptr_unsound_08() {
    let output = run_with_args("verify_units/validptr/validptr_unsound_08", CMD_VERIFY_TARGETED);
    assert_unproved(&output, "unsound_signed_division_selects_out_of_bounds_read", "ValidPtr");
}

#[test]
fn validptr_unsound_09() {
    let output = run_with_args("verify_units/validptr/validptr_unsound_09", CMD_VERIFY_TARGETED);
    assert_unproved(&output, "unsound_unsigned_not_selects_out_of_bounds_read", "ValidPtr");
}

#[test]
#[ignore = "TODO: an unresolved callback preserves a stale pointer value"]
fn validptr_unsound_10() {
    let output = run_with_args("verify_units/validptr/validptr_unsound_10", CMD_VERIFY_TARGETED);
    assert_unproved(&output, "unsound_callback_write_invalidates_pointer", "ValidPtr");
}

// A swap or copy must check its second pointer as well as its first.
#[test]
fn validptr_unsound_13() {
    let output = run_with_args("verify_units/validptr/validptr_unsound_13", CMD_VERIFY_TARGETED);
    assert_unproved(&output, "unsound_swap_y_past_end", "ValidPtr");
    assert_unproved(&output, "unsound_copy_dst_past_end", "ValidPtr");
    assert_function_result(&output, "sound_swap_same_len", "SOUND");
}

// Deref
#[test]
fn deref_sound_cases() {
    let output = run_with_args("verify_units/deref/deref_sound_01", CMD_VERIFY_TARGETED);
    assert_contain(&output, "function: sound_deref_slice_prefix");
    assert_contain(&output, "Deref | Proved");
    assert_contain(&output, "result: SOUND");
}

unsound_tests! {
    deref_unsound_01: "verify_units/deref/deref_unsound_01" => "unsound_deref_one_past" => "Deref",
}
