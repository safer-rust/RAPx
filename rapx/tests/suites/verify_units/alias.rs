// Alias
sound_tests! {
    alias_sound_01: "verify_units/alias/alias_sound_01" => "sound_shared_slice_no_raw_mutation",
    alias_sound_02: "verify_units/alias/alias_sound_02" => "sound_raw_use_after_slice_scope",
    alias_sound_04: "verify_units/alias/alias_sound_04" => "sound_struct_slice_only",
    alias_sound_05: "verify_units/alias/alias_sound_05" => "sound_helper_shared_slice",
    alias_sound_07: "verify_units/alias/alias_sound_07" => "PrivateSlot::<'a>::as_slice_mut",
    alias_sound_08: "verify_units/alias/alias_sound_08" => "ReadOnlySlot::<'a>::as_slice",
    alias_sound_09: "verify_units/alias/alias_sound_09" => "sound_box_from_raw_then_into_raw",
    alias_sound_10: "verify_units/alias/alias_sound_10" => "sound_cstring_from_raw_no_reuse",
    alias_sound_12: "verify_units/alias/alias_sound_12" => "sound_vec_reserve_before_raw_slice",
    alias_sound_13: "verify_units/alias/alias_sound_13" => "as_bytes_mut_sound",
    alias_sound_14: "verify_units/alias/alias_sound_14" => "as_bytes_sound",
    alias_sound_15: "verify_units/alias/alias_sound_15" => "sound_split_shared_dead_then_mut",
    alias_sound_16: "verify_units/alias/alias_sound_16" => "sound_two_independent_fields",
    lifetime_escape_sound_01: "verify_units/alive/lifetime_escape_sound_01" => "return_longer",
    lifetime_escape_sound_02: "verify_units/alive/lifetime_escape_sound_02" => "same_region_mut",
}

#[test]
fn lifetime_escape_sound_03() {
    let output = run_with_args("verify_units/alive/lifetime_escape_sound_03", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "split_bounded", "SOUND");
    assert_function_result(&output, "two_sources", "SOUND");

    let split = extract_block_after(&output, "function: split_bounded");
    let subtraction = split
        .split("unsafe checkpoint:")
        .find(|check| check.contains("::unchecked_sub"))
        .expect("missing unchecked_sub checkpoint");
    assert_contain(subtraction, "ValidNum | Proved");
    let (_, returned) = split
        .split_once("--- invariants ---")
        .expect("missing return invariants");
    for part in ["return.0", "return.1"] {
        assert_contain(returned, &format!("Allocated::<T>({part}, {part}.len()) | Proved"));
        assert_contain(returned, &format!("Alive({part}) | Proved"));
    }
}

sound_tests_multi! {
    // Disjoint mutable views, zero-sized elements, and a parent used after its view.
    alias_sound_17: "verify_units/alias/alias_sound_17" => [
        "sound_split_mut_disjoint",
        "sound_split_mut_disjoint_reversed",
        "sound_split_mut_zst_overlap",
        "sound_mut_view_then_parent",
    ],
    // Reborrowing a local subslice retains the parameter lifetime.
    lifetime_escape_sound_04: "verify_units/alive/lifetime_escape_sound_04" => [
        "subslice_bounded",
        "subslice_mut_bounded",
    ],
    lifetime_escape_sound_06: "verify_units/alive/lifetime_escape_sound_06" => [
        "first_chunk_bounded",
        "split_first_bounded",
        "returns_the_other_element",
    ],
}

#[test]
fn alias_sound_03() {
    let output = run_with_args("verify_units/alias/alias_sound_03", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "sound_box_from_raw_consumes_pointer", "SOUND");
    assert_function_result(&output, "independent_raw_owners", "SOUND");
    assert_function_result(&output, "take_pair", "SOUND");
    let pair = extract_block_after(&output, "function: take_pair");
    // Each Box::from_raw carries its own hazard even without a wrapper annotation.
    let calls: Vec<_> = pair.split("unsafe checkpoint: ").skip(1).collect();
    assert_eq!(calls.len(), 2, "{pair}");
    for call in calls {
        assert_contain(call, "alloc::boxed::from_raw");
        assert_contain(call, "[hazard] Alias | Proved");
    }
}

sound_tests_multi! {
    // The memory of a returned reference is live for its region, however the
    // function makes the reference and returns it.
    lifetime_escape_sound_07: "verify_units/alive/lifetime_escape_sound_07" => [
        "split_first_chunk_bounded",
        "split_first_chunk_mut_bounded",
        "written_refs_bounded",
        "wrapped_slice_bounded",
        "element_bounded",
        "Cursor::<'x>::get_bounded",
    ],
}

#[test]
fn alias_sound_22() {
    let output = run_with_args("verify_units/alias/alias_sound_22", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "reborrow_nonnull", "SOUND");
    assert_function_result(&output, "unrelated_return", "SOUND");
    assert_function_result(&output, "mutable_reborrow", "SOUND");
    let block = extract_block_after(&output, "function: reborrow_nonnull");
    assert_eq!(block.matches("unsafe checkpoint: ").count(), 1);
    assert_contain(block, "[hazard] Ptr2Ref | Proved");
    assert_not_contain(block, "[hazard] Alias |");
}

#[test]
fn lifetime_escape_sound_05() {
    let output = run_with_args(
        "verify_units/alive/lifetime_escape_sound_05",
        CMD_VERIFY_TARGETED,
    );
    assert_function_result(&output, "choose_slice", "SOUND");
    let block = extract_block_after(&output, "function: choose_slice");
    assert_eq!(block.matches("unsafe checkpoint: ").count(), 1);
    assert_contain(block, "Alive | Proved");
    assert_contain(block, "[hazard] Alias | Proved");
}

// CString's unknown extent no longer proves the later raw write's bounds.
// Keep the ownership/aliasing violation as this fixture's primary signal.
unsound_weak_tests! {
    alias_unsound_09: "verify_units/alias/alias_unsound_09" => "unsound_cstring_from_raw_then_raw_write" => "Alias",
}

unsound_tests! {
    alias_unsound_03: "verify_units/alias/alias_unsound_03" => "unsound_vec_push_while_raw_slice_live" => "Alias",
    alias_unsound_04: "verify_units/alias/alias_unsound_04" => "unsound_box_from_raw_then_raw_write" => "Alias",
    alias_unsound_10: "verify_units/alias/alias_unsound_10" => "unsound_cstr_from_ptr_then_raw_mutation" => "Alias",
    alias_unsound_15: "verify_units/alias/alias_unsound_15" => "unsound_vec_from_raw_parts_then_raw_write" => "Alias",
    alias_unsound_16: "verify_units/alias/alias_unsound_16" => "unsound_vec_reserve_while_raw_slice_live" => "Alias",
    alias_unsound_29: "verify_units/alias/alias_unsound_29" => "unsound_split_shared_then_mut" => "Alias",
}

// A returned reference that claims a longer region also fails `Alive` at the
// return.
unsound_weak_tests! {
    // Re-borrowing `y: &'b str` and returning it as `&'a str` (`'a: 'b`)
    // claims a region longer than the source's: the returned region outlives
    // the source reference's region, so the escape is a lifetime violation.
    lifetime_escape_unsound_01: "verify_units/alive/lifetime_escape_unsound_01" => "return_shorter_as_longer" => "Alias",
    // The same escape when the raw pointer is the return value of a call.
    lifetime_escape_unsound_02: "verify_units/alive/lifetime_escape_unsound_02" => "extend_via_call" => "Alias",
    // The same escapes for a `&mut` view: through a raw-pointer deref, and
    // through `from_raw_parts_mut`.
    lifetime_escape_unsound_03: "verify_units/alive/lifetime_escape_unsound_03" => "extend_mut_via_call" => "Alias",
    lifetime_escape_unsound_04: "verify_units/alive/lifetime_escape_unsound_04" => "extend_mut_view" => "Alias",
    // The same escape when the views are returned in a tuple, as in
    // `split_at_unchecked`: both fields, and only the second field.
    lifetime_escape_unsound_05: "verify_units/alive/lifetime_escape_unsound_05" => "split_unbounded" | "split_second_unbounded" => "Alias",
    // The same escape when the view is re-borrowed from a local sub-slice
    // (`rest`) of the parameter, as in `align_to`.
    lifetime_escape_unsound_06: "verify_units/alive/lifetime_escape_unsound_06" => "subslice_unbounded" | "subslice_mut_unbounded" => "Alias",
    // The same escape when the view is returned in `Some`, as in
    // `first_chunk`, also in a tuple inside it.
    lifetime_escape_unsound_07: "verify_units/alive/lifetime_escape_unsound_07" => "first_chunk_unbounded" | "split_first_unbounded" => "Alias",
}

unsound_tests_multi! {
    // The same escape when `Alias` does not find the parameter or the returned
    // reference: the pointer comes from a call that returns its references in a
    // tuple inside `Some`, the references are returned through memory or a
    // call, or the pointer is a struct field.
    lifetime_escape_unsound_08: "verify_units/alive/lifetime_escape_unsound_08" => [
        "split_first_chunk_static" => "Alive",
        "split_first_chunk_mut_static" => "Alive",
        "written_refs_unbounded" => "Alive",
        "wrapped_slice_unbounded" => "Alive",
        "Cursor::<'x>::get_unbounded" => "Alive",
    ],
}

// A property proved without the conditional `ensures` of `get_unchecked_mut`
// stays proved when they are added for `Alias`.
unsound_tests! {
    alias_unsound_32: "verify_units/alias/alias_unsound_32" => "unsound_shared_element" => "Alias",
}

// A `&mut` may only be made from a pointer that may write, whatever the type of
// the parameter it points into.
sound_tests_multi! {
    alias_sound_24: "verify_units/alias/alias_sound_24" => [
        "sound_first",
        "sound_shared_ref",
        "sound_cell",
        "sound_zero_sized",
        "sound_nonnull_as_mut",
    ],
}

#[test]
fn alias_unsound_33() {
    let output = run_with_args("verify_units/alias/alias_unsound_33", CMD_VERIFY_TARGETED);
    for name in ["unsound_first", "unsound_whole_slice", "unsound_element"] {
        assert_unproved_exclusive(&output, name, &["Alias"]);
    }
    assert_unproved_exclusive(&output, "unsound_nonnull_as_mut", &["Ptr2Ref"]);
    assert_unproved_exclusive(&output, "unbounded_nonnull", &["Ptr2Ref", "Alive"]);
    let block = extract_block_after(&output, "function: unbounded_nonnull");
    assert_contain(&block, "[hazard] Ptr2Ref | Failed");
    assert_contain(&block, "Alive | Failed");
}

#[test]
fn alias_issue_432() {
    let output = run_with_args("verify_units/alias/alias_issue_432", CMD_VERIFY_TARGETED);
    for name in [
        "fill_tuple",
        "fill",
        "write_after_sibling_update",
        "write_nested_tuple",
        "write_tuple_pointer_method",
        "write_struct_field",
        "write_array_element",
        "write_enum_payload",
        "write_after_same_assignment",
        "write_returned_tuple_field",
        "write_conditional_enum_payload",
        "write_copied_pointer_field",
        "write_overlapping_offset_field",
        "write_overlapping_byte_offset_field",
        "write_shifted_identity_pointer",
        "write_origin_payload_of_same_variant",
        "write_overlapping_dynamic_length",
        "write_method_overlapping_dynamic_length",
        "write_bytes_overlapping_shifted_slice",
        "write_bytes_with_conditional_count",
        "write_before_reassigning_to_view",
        "write_after_shared_borrow_of_slice_binding",
        "write_before_reading_shared_binding",
        "write_before_call_that_reads",
        "write_before_call_that_reads_and_panics",
        "write_before_call_with_no_return_path",
        "write_before_normal_read",
        "write_before_tail_read",
        "write_before_reading_aggregate_view",
        "write_before_reading_local_binding",
        "write_before_reading_dynamic_slot",
        "write_before_reading_repeated_fixed_slot",
        "write_before_reading_boxed_slice_slot",
        "write_before_reading_boxed_slice_value",
        "write_before_reading_through_new_box",
    ] {
        assert_function_result(&output, name, "UNSOUND");
        let block = extract_block_after(&output, &format!("function: {name}"));
        assert_contain(block, "[hazard] Alias | Failed");
    }
    for name in [
        "write_other_field",
        "write_other_array_element",
        "write_after_reassignment",
        "write_view_derived_field",
        "write_disjoint_offset_field",
        "write_before_shifted_slice",
        "write_other_payload_of_same_variant",
        "write_disjoint_dynamic_length",
        "write_other_payload_via_guard_call",
        "write_other_payload_via_numeric_guard",
        "use_copied_scalar_after_write",
        "write_origin_only_on_infeasible_path",
        "call_writer_only_on_infeasible_path",
        "symbolic_length_write_on_infeasible_path",
        "write_after_reassigning_to_view",
        "write_before_implicit_drop_of_boxed_reference",
        "write_before_explicit_drop_of_boxed_reference",
        "write_before_moving_reference_into_box",
        "write_before_wrapping_unused_reference",
        "write_before_passing_reference_to_black_box",
        "write_before_drop_of_nested_boxed_reference",
        "write_before_passing_unused_slice",
        "write_before_call_that_panics_before_read",
        "write_before_call_with_out_of_bounds_index",
    ] {
        assert_function_result(&output, name, "SOUND");
    }
    for name in [
        "write_after_mutable_borrow_of_slice_binding",
        "write_before_wrapping_then_reading_reference",
        "write_before_drop_that_reads_slice",
        "write_before_reading_possible_dynamic_slot",
        "write_after_changing_dynamic_index",
        "write_before_reading_repeated_dynamic_slot",
        "write_before_reading_large_repeat",
        "check_slice_slot_via_get",
        "check_slice_slot_via_first",
        "check_slice_slot_via_ref_return",
        "check_write_after_call_stores_view",
        "check_write_after_call_wraps_view",
        "check_write_after_call_stores_into_returned_slot",
        "check_write_after_call_stores_into_get_mut_slot",
        "check_direct_store_into_returned_slot",
        "check_direct_store_into_get_mut_slot",
        "write_before_reading_box_passed_through_call",
        "write_before_reading_box_created_by_wrapper",
    ] {
        assert_function_result(&output, name, "UNKNOWN");
        let block = extract_block_after(&output, &format!("function: {name}"));
        assert_contain(block, "[hazard] Alias | Unknown");
    }
}

// An *independent* `*mut T` must be assumed to alias the shared `&[T]`
// (raw pointers carry no borrow information): Ptr2Ref from it is an Alias
// hazard, not discharged by the presence of a shared reference.  The raw
// pointer is also not known non-null (the `Init` requires does not imply
// `NonNull` in the current model), so both properties are unproved.
unsound_weak_tests! {
    alias_unsound_21: "verify_units/alias/alias_unsound_21" => "unsound_independent_mut_ptr_aliases_shared" => "Alias",
    alias_unsound_24: "verify_units/alias/alias_unsound_24" => "unsound_shared_slice_cast_write" => "Alias",
    alias_unsound_28: "verify_units/alias/alias_unsound_28" => "shared_then_mut" => "Alias",
}

// Missing exclusivity evidence alone does not establish a conflicting access.
fn assert_alias_unknown(output: &str, function: &str) {
    assert_function_result(output, function, "UNKNOWN");
    let block = extract_block_after(output, &format!("function: {function}"));
    assert_contain(block, "[hazard] Alias | Unknown");
}

#[test]
fn alias_unsound_18() {
    let output = run_with_args("verify_units/alias/alias_unsound_18", CMD_VERIFY_TARGETED);
    assert_alias_unknown(&output, "as_bytes_mut_unsound");
}

#[test]
fn alias_unsound_19() {
    let output = run_with_args("verify_units/alias/alias_unsound_19", CMD_VERIFY_TARGETED);
    assert_alias_unknown(&output, "as_bytes_mut_ptr_missing_alias");
}

#[test]
fn alias_unsound_20() {
    let output = run_with_args("verify_units/alias/alias_unsound_20", CMD_VERIFY_TARGETED);
    assert_alias_unknown(&output, "as_bytes_mut_ptr_len_missing_alias");
}

unsound_weak_tests! {
    alias_unsound_02: "verify_units/alias/alias_unsound_02" => "unsound_mut_slice_then_raw_read" => "Alias",
}

#[test]
fn alias_unsound_01() {
    let output = run_with_args("verify_units/alias/alias_unsound_01", CMD_VERIFY_TARGETED);
    assert_unproved(&output, "unsound_shared_slice_then_raw_write", "Alias");
    for function in [
        "unsound_mut_slice_then_write_method",
        "unsound_enabled_write",
    ] {
        assert_function_result(&output, function, "UNSOUND");
        let block = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(block, "[hazard] Alias | Failed");
    }
    for function in [
        "sound_write_through_slice_pointer",
        "sound_disabled_write",
        "sound_copy_zero_elements",
    ] {
        assert_function_result(&output, function, "SOUND");
    }
}

// The memory-shape invariants do not establish a lifetime for the returned
// reference. The alias hazard still fails independently of that missing fact.
fn assert_alias_failure_with_untracked_lifetime(case: &str, function: &str) {
    let output = run_with_args(case, CMD_VERIFY_TARGETED);
    assert_unproved_exclusive_with_result(&output, function, &["Alias", "Alive"], "UNSOUND");
    let block = extract_block_after(&output, &format!("function: {function}"));
    assert_contain(&block, "[hazard] Alias | Failed");
    assert_contain(&block, "Alive | Unknown");
}

#[test]
fn alias_unsound_25() {
    assert_alias_failure_with_untracked_lifetime(
        "verify_units/alias/alias_unsound_25",
        "Node::next_mut",
    );
}

#[test]
fn alias_unsound_26() {
    assert_alias_failure_with_untracked_lifetime(
        "verify_units/alias/alias_unsound_26",
        "Node::get_next",
    );
}

// An unannotated raw-pointer field cannot discharge any of its `Ptr2Ref`
// memory-shape obligations: `NonNull`/`Allocated`/`InBound`/`Align`/`Init` all
// fail, alongside the `Alias` hazard.
unsound_weak_tests! {
    alias_unsound_30: "verify_units/alias/alias_unsound_30" => "Node::next_ref" => "NonNull",
}

// A safe method exposing a raw field (`as_slice_mut`) while the view may live:
// the produced mutable view aliases the field's target, an undeclared hazard.
unsound_weak_tests! {
    alias_unsound_05: "verify_units/alias/alias_unsound_05" => "unsound_box_from_raw_drop_then_raw_read" => "Alias",
    alias_unsound_06: "verify_units/alias/alias_unsound_06" => "RawSlot::as_slice_mut" => "Alias",
    alias_unsound_11: "verify_units/alias/alias_unsound_11" => "PublicRawSlot::as_slice_mut" => "Alias",
    alias_unsound_12: "verify_units/alias/alias_unsound_12" => "GetterSlot::as_slice_mut" => "Alias",
    alias_unsound_13: "verify_units/alias/alias_unsound_13" => "WriterSlot::as_slice_mut" => "Alias",
    alias_unsound_14: "verify_units/alias/alias_unsound_14" => "SplitSlot::as_slice_mut" => "Alias",
    alias_unsound_17: "verify_units/alias/alias_unsound_17" => "TraitSlot::as_slice_mut" => "Alias",
}

// Two live `&mut` views that overlap: a split with one element too many. The
// returned views overlap too.
#[test]
fn alias_unsound_31() {
    let output = run_with_args("verify_units/alias/alias_unsound_31", CMD_VERIFY_TARGETED);
    for name in [
        "unsound_split_mut_overlap",
        "unsound_split_mut_overlap_reversed",
    ] {
        assert_function_result(&output, name, "UNSOUND");
        let block = extract_block_after(&output, &format!("function: {name}"));
        assert_contain(block, "[hazard] Alias | Failed");
        assert_contain(block, "NonOverlap | Failed");
    }
}

#[test]
fn alias_unsound_07() {
    let output = run_with_args("verify_units/alias/alias_unsound_07", &["verify"]);
    assert_unproved(&output, "make_mut_slice", "Alias");
}

#[test]
fn alias_unsound_22() {
    let output = run_with_args("verify_units/alias/alias_unsound_22", CMD_VERIFY_TARGETED);
    assert_unproved_exclusive(
        &output,
        "unsound_oob_deref_missing_validptr",
        &["InBound", "Allocated"],
    );
}

#[test]
fn alias_reference_views() {
    let output = run_with_args("verify_units/alias/reference_views", CMD_VERIFY_TARGETED);
    for name in [
        "null_ref",
        "null_mut",
        "valid_mut",
        "unrelated_return",
        "replaced_view",
        "disjoint_branches",
        "shared_then_unique",
        "unique_then_shared",
        "reborrow_shared",
        "reborrow_exclusive",
    ] {
        assert_function_result(&output, name, "SOUND");
    }
    for name in ["alias_ref", "alias_mut", "same_branch"] {
        assert_function_result(&output, name, "UNSOUND");
        let block = extract_block_after(&output, &format!("function: {name}"));
        assert_contain(block, "any(Null(self), Ptr2Ref::<T>(self)) | Failed");
        assert_not_contain(block, "[hazard] Alias |");
    }
    assert_function_result(&output, "custom_borrow", "UNSOUND");
    let block = extract_block_after(&output, "function: custom_borrow");
    assert_contain(block, "[hazard] Alias | Failed");
    assert_function_result(&output, "ffi_borrow", "UNKNOWN");
    let block = extract_block_after(&output, "function: ffi_borrow");
    assert_contain(block, "[hazard] Ptr2Ref | Unknown");
    assert_not_contain(block, "[hazard] Alias |");
    assert_unproved_exclusive(&output, "same_origin", &["Alias"]);

    // Parent reuse needs child lifetime evidence. Interior mutability alone
    // cannot grant exclusivity.
    for name in ["reborrow_use_parent_after_child", "shared_cell_to_unique"] {
        assert_unproved_exclusive_with_result(&output, name, &["Alias"], "UNKNOWN");
    }

    // ValidPtr independently rejects the oversized child. Alias must
    // still withhold the reborrow exemption.
    assert_function_result(&output, "exceeds_parent", "UNSOUND");
    let block = extract_block_after(&output, "function: exceeds_parent");
    assert_contain(block, "ValidPtr | Failed");
    assert_contain(block, "[hazard] Alias | Unknown");
}

#[test]
fn alias_unsound_23() {
    let output = run_with_args("verify_units/alias/alias_unsound_23", CMD_VERIFY_TARGETED);
    let cell = extract_block_after(&output, "function: sound_write_through_unsafe_cell");
    assert_not_contain(&output, "[hazard] Writable");
    assert_contain(cell, "Writable | Proved");
    let shared = extract_block_after(&output, "function: unsound_direct_write_through_shared");
    assert_contain(shared, "Writable | Failed");
    assert_function_result(&output, "sound_write_through_mut", "SOUND");
    assert_function_result(&output, "sound_write_through_unsafe_cell", "SOUND");
    assert_function_result(&output, "sound_write_through_cell", "SOUND");
    assert_function_result(&output, "sound_zero_sized_write_through_shared", "SOUND");
    assert_function_result(&output, "sound_zero_count_copy_through_shared", "SOUND");
    assert_function_result(&output, "sound_swap_two_mut_slices", "SOUND");
    assert_function_result(&output, "sound_mut_view_through_cell_slice", "SOUND");
    assert_function_result(&output, "sound_zero_sized_mut_view_through_shared", "SOUND");
    assert_unproved_exclusive(&output, "unsound_const_slice_then_cast_write", &["Alias"]);
    assert_unproved_exclusive(&output, "unsound_swap_through_shared", &["Writable"]);
    assert_unproved_exclusive(&output, "unsound_write_through_shared", &["Writable"]);
    assert_unproved_exclusive(&output, "unsound_direct_write_through_shared", &["Writable"]);
    assert_unproved_exclusive(&output, "unsound_local_shared_write", &["Writable"]);
    assert_unproved_exclusive(&output, "unsound_nonzero_copy_through_shared", &["Writable"]);
    assert_unproved_exclusive(&output, "unsound_mut_view_through_shared_borrow", &["Alias"]);
    for (name, result) in [
        ("unsound_mut_view_through_shared_borrow", "Failed"),
        ("view_from_shared", "Failed"),
        ("sound_mut_view_through_cell_slice", "Proved"),
        ("sound_zero_sized_mut_view_through_shared", "Proved"),
    ] {
        let block = extract_block_after(&output, &format!("function: {name}"));
        assert_contain(block, &format!("[hazard] Alias | {result}"));
        assert_not_contain(block, "Writable |");
    }
    for (name, obligation) in [
        ("unchecked_view_from_shared", "[hazard] Alias"),
        ("write_other_through_shared", "Writable"),
    ] {
        assert_function_result(&output, name, "UNSOUND");
        let block = extract_block_after(&output, &format!("function: {name}"));
        assert_contain(block, &format!("{obligation} | Failed"));
        assert_not_contain(block, "Writable | Proved");
    }
}
