// Alive
#[test]
fn alive_sound_01() {
    let output = run_with_args("verify_units/alive/alive_sound_01", CMD_VERIFY_TARGETED);
    assert_contain(&output, "function: SliceHost::<'a, T>::get");
    assert_contain(&output, "Alive | Proved");
}

#[test]
fn alive_sound_02() {
    let output = run_with_args("verify_units/alive/alive_sound_02", CMD_VERIFY_TARGETED);
    assert_contain(&output, "function: MutSliceHost::<'a, T>::get_mut");
    assert_contain(&output, "Alive | Proved");
}

#[test]
fn alive_sound_03() {
    let output = run_with_args("verify_units/alive/alive_sound_03", CMD_VERIFY_TARGETED);
    assert_contain(&output, "function: slice_from_host");
    assert_contain(&output, "Alive | Proved");
}

// A caller holding `Alive(ptr, 'a)` that calls a callee requiring
// `Alive(ptr, 'b)` with `'a: 'b` is a lifetime narrowing: the longer `'a`
// assumption covers the shorter `'b` demand, so `Alive` is proved.
#[test]
fn alive_sound_04() {
    let output = run_with_args("verify_units/alive/alive_sound_04", CMD_VERIFY_TARGETED);
    for name in ["as_ref_mut", "narrow", "same_spelling"] {
        assert_function_result(&output, name, "SOUND");
        let block = extract_block_after(&output, &format!("function: {name}"));
        assert_contain(block, "Alive | Proved");
    }
}

unsound_weak_tests! {
    alive_unsound_01: "verify_units/alive/alive_unsound_01" => "DangerousAliaser::<'a, T>::get_mut" => "Alive",
    alive_unsound_02: "verify_units/alive/alive_unsound_02" => "slice_tied_to_unrelated_host" => "ValidNum",
    alive_unsound_03: "verify_units/alive/alive_unsound_03" => "static_slice_from_local_vec" => "Alive",
}

// A safe method exposing a raw-pointer field without an `Alive` invariant:
// `Alive(h.ptr)` (and the `Alias`/`ValidPtr`/`Align` parts that also lack
// invariants) cannot be proved.
unsound_weak_tests! {
    alive_unsound_04: "verify_units/alive/alive_unsound_04" => "use_after_free" => "Alive",
}

#[test]
fn alive_unsound_06() {
    let output = run_with_args("verify_units/alive/alive_unsound_06", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "as_ref_mut", "SOUND");
    for (name, failed) in [
        ("widen", "Alive"),
        ("missing_alias", "Alias"),
        ("two_views", "Alias"),
    ] {
        assert_function_result(&output, name, "UNSOUND");
        let block = extract_block_after(&output, &format!("function: {name}"));
        assert_contain(block, &format!("{failed} | Failed"));
    }
}

#[test]
fn alive_unsound_07() {
    let output = run_with_args("verify_units/alive/alive_unsound_07", CMD_VERIFY_TARGETED);
    let name = "Slot::<'a>::replace_unbounded";
    assert_contain(
        extract_block_after(&output, &format!("function: {name}")),
        "Alive | Failed",
    );
    assert_function_result(&output, name, "UNSOUND");
}

// A returned reference must still be live when the function returns.
sound_tests_multi! {
    alive_sound_05: "verify_units/alive/alive_sound_05" => [
        "sound_ref_to_param",
        "sound_ref_to_constant",
        "sound_local_ref_not_returned",
    ],
    // Each element of a returned array is checked.
    alive_sound_06: "verify_units/alive/alive_sound_06" => [
        "sound_refs_in_array",
        "sound_written_refs",
        "sound_slices_in_array",
    ],
    // A reference that the function received is valid by its type.
    alive_sound_07: "verify_units/alive/alive_sound_07" => [
        "sound_received_slices",
        "sound_received_element",
        "sound_received_vec_element",
    ],
    // Each reference in a returned enum or struct is checked.
    alive_sound_08: "verify_units/alive/alive_sound_08" => [
        "sound_first_chunk_mut",
        "sound_first_or_len",
        "sound_option_param",
        "sound_option_from_get" => "LIKELY SOUND (with mono limit)",
        "sound_split_view",
        "sound_received_slices",
        "sound_ends",
    ],
    // A struct invariant names the lifetime of the struct, which an impl can
    // call differently.
    alive_sound_09: "verify_units/alive/alive_sound_09" => ["Cursor::<'x>::sound_get"],
}

unsound_tests_multi! {
    alive_unsound_08: "verify_units/alive/alive_unsound_08" => [
        "unsound_ref_to_local" => "Alive",
        "unsound_shared_ref_to_local" => "Alive",
        "unsound_ref_to_local_in_tuple" => "Alive",
    ],
    alive_unsound_11: "verify_units/alive/alive_unsound_11" => [
        "unsound_first_chunk_of_local" => "Alive",
        "unsound_split_first_of_local" => "Alive",
        "unsound_err_of_local" => "Alive",
        "unsound_view_of_local" => "Alive",
        "unsound_ends_of_local" => "Alive",
    ],
    alive_unsound_12: "verify_units/alive/alive_unsound_12" => [
        "Cursor::<'x>::unsound_get_static" => "Alive",
    ],
}

#[test]
fn alive_unsound_09() {
    let output = run_with_args("verify_units/alive/alive_unsound_09", CMD_VERIFY_TARGETED);
    assert_unproved_exclusive(&output, "unsound_refs_to_local_in_array", &["Alive"]);
    assert_unproved_exclusive(&output, "unsound_written_refs_to_local", &["Alive"]);
    // Returned slices also have the invariants of their element storage.
    assert_unproved(&output, "unsound_slices_of_local_in_array", "Allocated");
}

// A reference that the VM loses track of is not taken for a received one.
#[test]
fn alive_unsound_10() {
    let output = run_with_args("verify_units/alive/alive_unsound_10", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "unsound_selected_ref", "UNKNOWN");
    assert_function_result(&output, "unsound_stored_ref", "UNKNOWN");
}

// A caller with `Alive(ptr, 'a)` calling a callee that requires
// `Alive(ptr, 'static)` is a lifetime widening — the returned reference claims
// a longer region than the source guarantees. `Alive` fails with no
// use-after-free (the memory is never freed).
#[test]
fn alive_reference_requires_explicit_lifetime() {
    let output = run_with_args("verify_units/alive/alive_unsound_05", CMD_VERIFY_TARGETED);
    assert_unproved(&output, "widen", "Alive");
    for (name, verdict) in [
        ("static_reference", "Proved"),
        ("borrowed_reference", "Failed"),
    ] {
        let block = extract_block_after(&output, &format!("function: {name}"));
        assert_contain(block, &format!("Alive | {verdict}"));
    }
}
