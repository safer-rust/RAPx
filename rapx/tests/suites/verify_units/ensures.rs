// Slice-Typed Postconditions
#[test]
fn slice_postcond_verify() {
    let output = run_with_args("verify_units/contracts/slice_postcond_01", CMD_VERIFY_TARGETED);
    let block = |name: &str| {
        output
            .split(&format!("unsafe trait impl: {name}\n"))
            .nth(1)
            .unwrap_or_else(|| panic!("missing {name} impl target"))
            .split("[rapx::verify]")
            .next()
            .unwrap()
            .to_string()
    };
    // A concrete `[T]` result is checked over its whole length.
    let sub = block("Sub");
    assert_contain(&sub, "InBound | Proved");
    assert_contain(&sub, "result: SOUND");
    let sub_long = block("SubLong");
    assert_contain(&sub_long, "InBound | Failed");
    assert_contain(&sub_long, "result: UNSOUND");
    // `Self::Output` comes from the trait, however the impl spells its return type.
    let at = block("At");
    assert_contain(&at, "InBound(return, T)");
    assert_contain(&at, "InBound | Proved");
    assert_contain(&at, "result: SOUND");
    // `InBound(s, r)` bounds the end of the range `r`.
    assert_function_result(&output, "range_deref", "SOUND");
}

// SliceIndex Without Monomorphization
#[test]
fn slice_index_generic_verify() {
    let output = run_with_args("verify_units/trait_resolution/slice_index_generic_01", CMD_VERIFY_TARGETED);
    // The conditional `ensures` of `SliceIndex::get_unchecked(_mut)` proves
    // the generic body, so no implementation is enumerated.
    for function in ["get_generic", "get_generic_mut"] {
        assert_function_result(&output, function, "SOUND");
        let block = extract_block_after(&output, &format!("function: {function}"));
        assert_not_contain(block, "mono limit");
    }
    // Not proved generically: the result comes from the instances.
    assert_function_result(&output, "misaligned_generic", "UNSOUND");
    let mixed = extract_block_after(&output, "function: mixed_span");
    assert_contain(mixed, "mono limit");
    // A projection has no alignment unless a fact names it.
    let raw = extract_block_after(&output, "function: raw_projection");
    assert_contain(raw, "Align | Unknown");
}

// Trait Object Inline
#[test]
fn trait_obj_inline_default_limit() {
    let output = run_with_args("verify_units/trait_resolution/trait_obj_inline_01", CMD_VERIFY_TARGETED);
    // Single-implementor trait: inlined, so the sole impl's `dangling()` pointer
    // proves NonNull.
    assert_function_result(&output, "single_impl_sound", "LIKELY SOUND (with mono limit)");
    assert_function_result(&output, "multi_impl_truncated", "LIKELY SOUND (with mono limit)");
}

#[test]
fn trait_obj_inline_limit_four() {
    let output = run_with_args(
        "verify_units/trait_resolution/trait_obj_inline_01",
        &["verify", "--mode", "targeted", "--trait-impl-limit", "4"],
    );
    // All four impls inlined: `Dd`'s null pointer now fails NonNull.
    assert_function_result(&output, "multi_impl_truncated", "UNSOUND");
    let typed = extract_block_after(&output, "function: typed_trait_argument");
    assert_contain(typed, "result: LIKELY SOUND (with mono limit)");
    let default_method = extract_block_after(&output, "function: default_method_dispatch");
    assert_contain(default_method, "result: LIKELY SOUND (with mono limit)");
    let unresolved_default = extract_block_after(&output, "function: unresolved_default_dispatch");
    assert_contain(unresolved_default, "result: LIKELY SOUND (with mono limit)");
}

// Generic Monomorphization
#[test]
fn generic_mono() {
    let output = run_with_args(
        "verify_units/trait_resolution/generic_mono_01",
        &["verify", "--mode", "targeted", "--trait-impl-limit", "2"],
    );
    // The generic caller is monomorphized per impl and merged into one report:
    //   I = Dangling -> inlined `dangling()` -> NonNull Proved
    //   I = Null     -> inlined `null()`     -> NonNull Failed
    // so the merged verdict is UNSOUND (a generic function must be sound for
    // every impl).
    assert_function_result(&output, "generic_ptr", "UNSOUND");
    let block = extract_block_after(&output, "function: generic_known_impl");
    assert_contain(block, "result: LIKELY SOUND (with mono limit)");
}
