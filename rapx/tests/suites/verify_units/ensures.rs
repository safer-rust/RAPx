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
    assert_contain(&sub, "SliceOffset | Proved");
    assert_contain(&sub, "result: SOUND");
    let sub_long = block("SubLong");
    assert_contain(&sub_long, "InBound | Failed");
    assert_contain(&sub_long, "SliceOffset | Failed");
    assert_contain(&sub_long, "result: UNSOUND");
    // These match empty selections or selections starting at zero, respectively.
    for name in ["Short", "Shift"] {
        let mismatch = block(name);
        assert_contain(&mismatch, "SliceOffset | Failed");
        assert_contain(&mismatch, "result: UNSOUND");
    }
    assert_contain(&block("Opaque"), "result: UNKNOWN");
    // `Self::Output` comes from the trait, however the impl spells its return type.
    let at = block("At");
    assert_contain(&at, "InBound::<T>(return)");
    assert_contain(&at, "InBound | Proved");
    assert_contain(&at, "SliceOffset | Proved");
    assert_contain(&at, "result: SOUND");
    for (name, verdict) in [
        ("first_ptr", "Proved"),
        ("second_ptr", "Proved"),
        ("wrong_second_ptr", "Failed"),
        ("wrong_zst_length", "Failed"),
        ("unrelated_allocation", "Unknown"),
    ] {
        let function = extract_block_after(&output, &format!("function: {name}"));
        assert_contain(function, &format!("SliceOffset | {verdict}"));
    }
    assert_contain(&block("ZstRange"), "SliceOffset | Proved");
    let different = block("Different");
    assert_contain(&different, "Size::<u32>(1)");
    assert_contain(&different, "Size | Failed");
    assert_contain(&different, "result: UNSOUND");
    // `InBound(s, r)` bounds the end of the range `r`.
    assert_function_result(&output, "range_deref", "SOUND");
}

// Check callers of the standard unsafe trait using its declared postconditions.
#[test]
fn slice_index_get_unchecked_verify() {
    let output = run_with_args(
        "verify_units/contracts/slice_index_get_unchecked",
        CMD_VERIFY_TARGETED,
    );
    let call = |name: &str, method: &str| {
        let block = extract_block_after(&output, &format!("function: {name}"));
        assert_contain(block, &format!("SliceIndex::{method} ("));
        assert_contain(block, "Allocated | Proved");
        block
    };
    for name in [
        "element",
        "range_mut",
        "suffix",
        "inclusive_prefix",
        "bounds",
        "copy_prefix",
        "inclusive",
        "zst_range",
        "prefix_mut",
        "full",
    ] {
        let method = if name.ends_with("_mut") {
            "get_unchecked_mut"
        } else {
            "get_unchecked"
        };
        let block = call(name, method);
        assert_contain(block, "InBound | Proved");
        assert_contain(block, "SliceOffset | Proved");
        assert_contain(block, "result: SOUND");
    }
    let projected = extract_block_after(&output, "function: projected");
    assert_contain(projected, "SliceOffset | Proved");
    assert_contain(projected, "result: SOUND");
    for name in ["wrong_start", "wrong_length", "wrong_bounds_length"] {
        let block = call(name, "get_unchecked");
        assert_contain(block, "InBound | Proved");
        assert_contain(block, "SliceOffset | Failed");
        assert_contain(block, "result: UNSOUND");
    }
    for name in ["clamp_element", "clamp_range", "clamp_inclusive"] {
        let block = call(name, "get_unchecked");
        assert_contain(block, "InBound | Proved");
        assert_contain(block, "SliceOffset | Proved");
        assert_contain(block, "result: SOUND");
    }
    assert_function_result(&output, "last", "SOUND");
    for name in ["last_of_empty", "clamp_empty", "clamp_reversed"] {
        assert_function_result(&output, name, "UNSOUND");
        let block = extract_block_after(&output, &format!("function: {name}"));
        assert_contain(block, "InBound | Failed");
    }
    // The result is only wrong for an end past the slice.
    assert_function_result(&output, "wrong_clamp", "UNKNOWN");
    let block = call("past_end", "get_unchecked");
    assert_contain(block, "InBound | Failed");
    assert_contain(block, "result: UNSOUND");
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
    let misaligned = extract_block_after(&output, "function: misaligned_generic");
    assert_contain(misaligned, "Align | Failed");
    let mixed = extract_block_after(&output, "function: mixed_span");
    assert_contain(mixed, "mono limit");
    // A projection has no alignment unless a fact names it.
    let raw = extract_block_after(&output, "function: raw_projection");
    assert_contain(raw, "Align | Unknown");
}

// An open safe trait can have downstream implementations, even if only
// one local implementation or a default body is visible.
#[test]
fn trait_obj_inline_default_limit() {
    let output = run_with_args("verify_units/trait_resolution/trait_obj_inline_01", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "single_impl", "UNKNOWN");
    assert_function_result(&output, "multi_impl", "UNKNOWN");
    assert_not_contain(&output, "mono limit");
}

#[test]
fn trait_obj_inline_limit_four() {
    let output = run_with_args(
        "verify_units/trait_resolution/trait_obj_inline_01",
        &["verify", "--mode", "targeted", "--trait-impl-limit", "4"],
    );
    for name in ["multi_impl", "typed_trait_argument", "default_method_dispatch", "unresolved_default_dispatch"] {
        assert_function_result(&output, name, "UNKNOWN");
    }
    assert_not_contain(&output, "mono limit");
}

#[test]
fn generic_mono() {
    let output = run_with_args(
        "verify_units/trait_resolution/generic_mono_01",
        &["verify", "--mode", "targeted", "--trait-impl-limit", "2"],
    );
    // An unsafe trait without a contract still enumerates both implementations.
    assert_function_result(&output, "generic_ptr", "UNSOUND");
    assert_function_result(&output, "generic_known_impl", "UNKNOWN");
}

#[test]
fn trait_contract_first() {
    let output = run_with_args("verify_units/trait_resolution/contract_first", CMD_VERIFY_TARGETED);
    for name in [
        "accepted", "not_rejected", "explicit_guards", "generic", "dynamic", "guarded",
        "numeric", "abstract_ptr", "with_array",
    ] {
        assert_function_result(&output, name, "SOUND");
        let block = extract_block_after(&output, &format!("function: {name}"));
        assert_not_contain(block, "mono limit");
    }
    for name in ["open_generic", "open_dynamic", "clone_may_change", "possible_write", "interior_write"] {
        assert_function_result(&output, name, "UNKNOWN");
        assert_not_contain(extract_block_after(&output, &format!("function: {name}")), "mono limit");
    }
    assert_unproved(&output, "open_concrete", "NonNull");
    assert_function_result(&output, "open_checked", "SOUND");
    assert_function_result(&output, "checked_write", "SOUND");
    assert_function_result(&output, "clone_opaque", "SOUND");
    for name in ["range_endpoints", "guarded_bound", "reference_result"] {
        assert_function_result(&output, name, "SOUND");
        assert_not_contain(extract_block_after(&output, &format!("function: {name}")), "mono limit");
    }
    assert_function_result(&output, "unchecked_bound", "UNKNOWN");
    assert_unproved(&output, "wrong_branch", "ValidNum");
    assert_unproved(&output, "missing_guard", "NonNull");
    assert_unproved(&output, "mutable_input", "ValidNum");
    assert_function_result(&output, "dynamic_fallback", "LIKELY SOUND (with mono limit)");
    assert_function_result(&output, "insufficient", "LIKELY SOUND (with mono limit)");
    // Specializing S still permits a proof for every array length.
    assert_function_result(&output, "array_fallback", "LIKELY SOUND (with mono limit)");
    let bounded = run_with_args(
        "verify_units/trait_resolution/contract_first",
        &["verify", "--mode", "targeted", "--array-length-limit", "2"],
    );
    assert_function_result(
        &bounded,
        "array_fallback",
        "LIKELY SOUND (with mono limit, array length limit)",
    );
}
