// Conditional Ensures
#[test]
fn conditional_ensures_verify() {
    let output = run_with_args("verify_units/contracts/conditional_ensures_01", CMD_VERIFY_TARGETED);
    // Callers get `NonNull(return)` only when `NonNull(p)` holds before the
    // call: from a precondition, a reference, or inside an inlined callee.
    assert_function_result(&output, "caller_premise", "SOUND");
    assert_function_result(&output, "caller_from_ref", "SOUND");
    assert_function_result(&output, "caller_in_callee", "SOUND");
    assert_function_result(&output, "caller_generic", "SOUND");
    assert_function_result(&output, "caller_no_premise", "UNSOUND");
    // An implementation assumes the premise and must prove the conclusion.
    let same = output
        .split("impl for: Same")
        .nth(1)
        .expect("missing Same impl target")
        .split("[rapx::verify] unsafe trait impl")
        .next()
        .unwrap();
    assert_contain(same, "NonNull(return) when NonNull(p)");
    assert_contain(same, "NonNull | Proved");
    assert_contain(same, "result: SOUND");
    let nulled = output
        .split("impl for: Nulled")
        .nth(1)
        .expect("missing Nulled impl target")
        .split("[rapx::verify] unsafe trait impl")
        .next()
        .unwrap();
    assert_contain(nulled, "NonNull | Failed");
    assert_contain(nulled, "result: UNSOUND");
    // Without the premise, the same body breaks an unconditional `ensures`.
    let always = output
        .split("impl for: SameAlways")
        .nth(1)
        .expect("missing SameAlways impl target");
    assert_contain(always, "NonNull | Failed");
    // `when` must not mention `return`, and only `ensures` may have it.
    assert_contain(&output, "`when` must not mention `return`");
    assert_contain(&output, "`when` is only supported in RAPx ensures attrs");
    assert_function_result(&output, "when_in_requires", "UNSOUND");
    // The `T` of the trait is `[U]` in the impl, not the impl's own `U`.
    let whole = output
        .split("impl for: Whole")
        .nth(1)
        .expect("missing Whole impl target")
        .split("[rapx::verify]")
        .next()
        .unwrap();
    assert_contain(whole, "when Ptr2Ref(slice, T)");
    assert_contain(whole, "result: SOUND");
    // The aliasing part of `Ptr2Ref` does not become a fact after the call.
    assert_unproved_exclusive(&output, "mut_while_shared", &["Alias"]);
}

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
    assert_function_result(&output, "single_impl_sound", "SOUND");
    assert_function_result(&output, "multi_impl_truncated", "SOUND");
    let block = extract_block_after(&output, "function: multi_impl_truncated");
    assert_contain(block, "result: SOUND (with mono limit)");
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
    assert_contain(typed, "result: SOUND (with mono limit)");
    let default_method = extract_block_after(&output, "function: default_method_dispatch");
    assert_contain(default_method, "result: SOUND (with mono limit)");
    let unresolved_default = extract_block_after(&output, "function: unresolved_default_dispatch");
    assert_contain(unresolved_default, "result: SOUND (with mono limit)");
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
    assert_contain(block, "result: SOUND (with mono limit)");
}
