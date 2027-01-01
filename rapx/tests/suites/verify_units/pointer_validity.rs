// NonNull
// Chained contract propagation through a named contract: the middle caller and
// the outer caller share one fixture, verified once.
sound_tests_multi! {
    nonnull_sound_01: "verify_units/nonnull/nonnull_sound_01" => [
        "caller_with_contract",
        "sound_chained_propagation",
    ],
    nonnull_sound_02: "verify_units/nonnull/nonnull_sound_02" => [
        "sound_slice_as_ptr_branch",
        "sound_intra_helper_from_ref",
        "sound_scc_unrelated_state" => "LIKELY SOUND (with loop bound)",
        "sound_raw_arg_guarded",
        "sound_nonnull_wrapper_from_ref",
        "sound_ref_cast_copy_chain",
    ],
}

sound_tests! {
    nonnull_sound_08: "verify_units/nonnull/nonnull_sound_08" => "sound_nonnull_identity_result",
    nonnull_sound_09: "verify_units/nonnull/nonnull_sound_09" => "sound_no_std_nonnull_round_trip",
}

unsound_tests_multi! {
    nonnull_unsound_01: "verify_units/nonnull/nonnull_unsound_01" => [
        "unsound_explicit_null_constant" => "NonNull",
        "unsound_raw_pointer_argument" => "NonNull",
        "unsound_branch_selects_null" => "NonNull",
        "unsound_scc_overwrites_with_null" => "NonNull",
        "unsound_unrelated_guard" => "NonNull",
        "unsound_nonnull_wrapper_from_null" => "NonNull",
    ],
}

#[test]
fn nonnull_unsound_07() {
    let output = run_with_args("verify_units/nonnull/nonnull_unsound_07", CMD_VERIFY_TARGETED);
    assert_unproved(&output, "unsound_nullable_identity_result", "NonNull");
}

// ValidPtr
sound_tests! {
    validptr_sound_01: "verify_units/validptr/validptr_sound_01" => "sound_zst_dangling_valid_for_any_len",
    validptr_sound_04: "verify_units/validptr/validptr_sound_04" => "sound_scc_each_slice_element" => "LIKELY SOUND (with loop bound)",
    validptr_sound_08: "verify_units/validptr/validptr_sound_08" => "sound_array_chunks",
}

sound_tests_multi! {
    validptr_sound_02: "verify_units/validptr/validptr_sound_02" => [
        "sound_stack_array_full_range",
        "sound_slice_suffix_guarded",
        "sound_signed_suffix_guarded",
    ],
    validptr_sound_06: "verify_units/validptr/validptr_sound_06" => [
        "sound_signed_division_selects_in_bounds_read",
        "sound_unsigned_not_selects_in_bounds_read",
    ],
    validptr_sound_09: "verify_units/validptr/validptr_sound_09" => [
        "sound_halves_after_constant_division",
        "sound_inline_const_divisor",
    ],
}

unsound_tests! {
    validptr_unsound_03: "verify_units/validptr/validptr_unsound_03" => "unsound_stack_array_len_too_large" => "ValidPtr",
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

unsound_tests_multi! {
    validptr_unsound_01: "verify_units/validptr/validptr_unsound_01" => [
        "unsound_non_zst_dangling_not_allocated" => "ValidPtr",
        "unsound_one_past_requires_one_element" => "ValidPtr",
    ],
}

// A division by a constant must not hide the path after its zero check.
#[test]
fn validptr_unsound_12() {
    let output = run_with_args("verify_units/validptr/validptr_unsound_12", CMD_VERIFY_TARGETED);
    for function in [
        "unsound_halves_after_constant_division",
        "unsound_inline_const_divisor",
        "unsound_early_return_before_division",
    ] {
        assert_unproved_exclusive(&output, function, &["ValidPtr"]);
    }
    // len + len % 3 + 1 can also exceed isize::MAX.
    let remainder = "unsound_remainder_by_constant";
    assert_unproved_exclusive(&output, remainder, &["ValidPtr", "ValidNum"]);
    assert_unproved(&output, remainder, "ValidNum");
}

unsound_weak_tests! {
    // Numeric operations select the one-past read, including the cast in #337.
    validptr_unsound_06: "verify_units/validptr/validptr_unsound_06" =>
        "unsound_narrow_cast_selects_out_of_bounds_read"
        | "unsound_signed_division_selects_out_of_bounds_read"
        | "unsound_unsigned_not_selects_out_of_bounds_read" => "ValidPtr",
    validptr_unsound_07: "verify_units/validptr/validptr_unsound_07" => "unsound_vec_one_past_read" => "ValidPtr",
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
