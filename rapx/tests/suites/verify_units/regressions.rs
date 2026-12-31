#[test]
fn shared_owner_contracts() {
    let output = run_with_args("verify_units/contracts/ptr_from_shared_owner_01", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "raw_pointer_argument", "UNSOUND");
    let raw = extract_block_after(&output, "function: raw_pointer_argument");
    assert_contain(raw, "PtrFrom | Failed");

    for function in ["rc_new_roundtrip", "arc_new_roundtrip", "rc_count_roundtrip", "arc_count_roundtrip"] {
        assert_function_result(&output, function, "SOUND");
        let block = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(block, "ValidNum | Proved");
    }
    for function in ["rc_count_exhausted", "arc_count_exhausted"] {
        assert_function_result(&output, function, "UNSOUND");
        let block = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(block, "ValidNum | Failed");
    }

    let borrowed = extract_block_after(&output, "function: rc_reference_argument");
    assert_contain(borrowed, "PtrFrom | Proved");
    assert_function_result(&output, "rc_reference_argument", "UNKNOWN");

    assert_function_result(&output, "reused_raw_with_other_share", "UNSOUND");
    let reused = extract_block_after(&output, "function: reused_raw_with_other_share");
    assert_contain(reused, "PtrFrom | Failed");

    assert_function_result(&output, "custom_owner_contract", "SOUND");
    let block = extract_block_after(&output, "function: custom_owner_contract");
    assert_contain(block, "ValidNum | Proved");
}

#[test]
fn vm_state_precision_01() {
    for mode in [CMD_VERIFY_TARGETED, CMD_VERIFY_STANDARD] {
        let output = run_with_args("verify_units/vm/vm_state_precision_01", mode);
        assert_function_result(&output, "fresh_loop", "LIKELY SOUND");
        for function in ["fresh_slot", "boxed_zero_sound", "boxed_scalar_sound", "constant_big_sound", "maximum_constant_sound", "shifted_big_sound", "shifted_twice_big_sound", "literal_big_sound"] {
            assert_function_result(&output, function, "SOUND");
        }
        for function in ["stale_loop", "expired_slot", "boxed_zero_unsound", "boxed_unknown_unsound", "boxed_scalar_unsound", "constant_zero_unsound"] {
            assert_function_result(&output, function, "UNSOUND");
        }
    }
}

#[test]
fn vm_inline_args_01() {
    let output = run_with_args("verify_units/vm/vm_inline_args_01", CMD_VERIFY_TARGETED);
    // An inlined argument takes the fields of its own copy chain in the
    // caller, not those of an unrelated caller local with the same index.
    assert_function_result(&output, "start_nonzero", "UNSOUND");
    let block = extract_block_after(&output, "function: start_nonzero");
    assert_contain(block, "ValidNum | Failed");
    assert_function_result(&output, "one_nonzero", "SOUND");
    assert_function_result(&output, "composite_layouts", "SOUND");
    assert_function_result(&output, "distinct_composite_layouts", "UNSOUND");
}

// Regression coverage for issue #375.
#[test]
fn init_std_unsound_21() {
    let output = run_with_args("verify_units/init/init_std_unsound_21", CMD_VERIFY_TARGETED);
    for name in ["read_partial", "restored", "symbolic_unaffected"] {
        assert_function_result(&output, name, "SOUND");
    }
    for name in ["read_changed", "partial_restore"] {
        assert_unproved_exclusive_with_result(&output, name, &["Init"], "UNSOUND");
    }
    for name in ["init_before_range", "init_after_range", "ownership_without_init"] {
        assert_unproved_exclusive_with_result(&output, name, &["Init"], "UNSOUND");
    }
    assert_function_result(&output, "param_spare_read", "UNSOUND");
    assert_contain(&output, "ValidPtr | Proved");
    assert_contain(&output, "Init | Failed");
    assert_function_result(&output, "string_spare_read", "UNSOUND");
    assert_function_result(&output, "mut_vec_spare_read", "UNSOUND");
    assert_function_result(&output, "mut_string_spare_read", "UNSOUND");
    assert_function_result(&output, "shared_vec_spare_read", "UNSOUND");
    assert_function_result(&output, "shared_string_spare_read", "UNSOUND");
    assert_function_result(&output, "my_vec_spare_read", "UNSOUND");
    assert_unproved(&output, "my_vec_spare_read", "Init");
    for function in ["my_vec_mut_ref_spare_read", "my_vec_shared_ref_spare_read", "nested_my_vec_spare_read", "referenced_holder_spare_read", "boxed_holder_spare_read", "boxed_my_vec_spare_read", "boxed_packet_spare_read"] {
        assert_unproved(&output, function, "Init");
    }
    assert_function_result(&output, "nonnull_packet_without_contract", "UNSOUND");
    assert_contain(extract_block_after(&output, "function: nonnull_packet_without_contract"), "ValidPtr | Failed");
    assert_function_result(&output, "my_vec_initialized_read", "SOUND");
    assert_function_result(&output, "my_vec_full_capacity_read", "SOUND");
}

#[test]
fn validptr_unsound_10() {
    for mode in [CMD_VERIFY_TARGETED, CMD_VERIFY_STANDARD] {
        let output = run_with_args("verify_units/validptr/validptr_unsound_10", mode);
        assert_unproved(&output, "unsound_callback_write_invalidates_pointer", "ValidPtr");
    }
}

#[test]
fn validptr_unsound_11() {
    for mode in [CMD_VERIFY_TARGETED, CMD_VERIFY_STANDARD] {
        let output = run_with_args("verify_units/validptr/validptr_unsound_11", mode);
        assert_function_result(&output, "input_drop_read", "UNSOUND");
        assert_contain(&output, "ValidPtr | Failed");
    }
}

#[test]
fn init_std_sound_09() {
    let output = run_with_args("verify_units/init/init_std_sound_09", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "header_read_inside", "SOUND");
    assert_contain(&output, "ValidPtr | Proved");
    assert_contain(&output, "Init | Proved");
}

#[test]
fn vm_numeric_semantics_01() {
    for mode in [CMD_VERIFY_TARGETED, CMD_VERIFY_STANDARD] {
        let output = run_with_args("verify_units/vm/vm_numeric_semantics_01", mode);
        assert_result_counts(&output, [23, 23, 0]);
        for case in [
            "add_overflow_tuple",
            "sub_overflow_tuple",
            "mul_overflow_tuple",
            "add_no_overflow",
            "signed_add_overflow",
            "signed_sub_overflow",
            "signed_mul_overflow",
            "narrow_cast",
            "sign_extend",
            "zero_extend",
            "signed_to_unsigned",
            "unsigned_to_signed",
            "signed_div_rem",
            "negative_divisor",
            "positive_dividend",
            "unsigned_not",
            "signed_not",
            "boolean_not",
            "arbitrary_mask",
            "bitwise_or_xor",
            "signed_ctlz",
            "signed_cttz",
            "address_subtraction",
        ] {
            let function = format!("sound_{case}");
            assert_function_result(&output, &function, "SOUND");
            let block = extract_block_after(&output, &format!("function: {function}"));
            assert_contain(block, "ValidNum | Proved");
            let function = format!("unsound_{case}");
            assert_function_result(&output, &function, "UNSOUND");
            let block = extract_block_after(&output, &format!("function: {function}"));
            assert_contain(block, "ValidNum | Failed");
        }
    }
}

#[test]
fn vm_integer_domain_01() {
    for mode in [CMD_VERIFY_TARGETED, CMD_VERIFY_STANDARD] {
        let output = run_with_args("verify_units/vm/vm_integer_domain_01", mode);
        assert_result_counts(&output, [5, 2, 0]);
        for case in [
            "sound_unsigned_parameter",
            "sound_signed_parameter",
            "sound_struct_field",
            "sound_reference_parameter",
            "sound_overwritten_parameter",
        ] {
            assert_function_result(&output, case, "SOUND");
        }
        for case in ["unsound_unsigned_maximum", "unsound_signed_negative"] {
            assert_function_result(&output, case, "UNSOUND");
            assert_unproved(&output, case, "ValidNum");
        }
    }
}

#[test]
fn alias_unsound_27() {
    let output = run_with_args("verify_units/alias/alias_unsound_27", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "Outer::get", "UNSOUND");
    assert_contain(extract_block_after(&output, "function: Outer::get"), "[hazard] Alias | Failed");
    assert_unproved(&output, "Outer::get", "NonNull");
}

#[test]
fn pointer_slot_origin_cases() {
    let output = run_with_args("verify_units/vm/pointer_slot_origin_01", CMD_VERIFY_TARGETED);
    assert_verdicts(&output, &[
        ("SOUND", &[
            "sound_pointer_slot_roundtrip",
            "sound_guarded_pointer_slot_read",
            "sound_pointer_slot_raw_write",
            "sound_distinct_symbolic_slot_write",
            "sound_nested_pointer_slot",
            "sound_nested_repeated_pointer_slot",
            "sound_nested_guarded_pointer_slot",
            "sound_nested_guarded_both_indices",
            "sound_nested_distinct_column_write",
            "sound_three_dimensional_pointer_slot",
            "sound_boxed_nested_pointer_slot",
            "sound_nested_other_row_reassigned",
            "sound_nested_scalar_write",
            "sound_nested_scalar_initial",
            "sound_nested_scalar_guarded",
            "sound_raw_scalar_array_write",
            "sound_raw_struct_field_write",
            "sound_raw_struct_field_preserves_sibling",
            "sound_raw_boxed_struct_field_write",
            "sound_raw_borrowed_struct_field_write",
            "sound_exposed_struct_field_write",
            "sound_exposed_transmuted_field_write",
            "sound_replaced_pair_in_helper",
            "sound_replaced_inner_in_helper",
            "sound_replaced_struct_field",
            "sound_replaced_whole_struct",
            "sound_boxed_pointer_slot_roundtrip",
        ]),
        ("UNSOUND", &[
            "unsound_raw_pointer_slot_write",
            "unsound_raw_scalar_array_write",
            "unsound_raw_struct_field_write",
            "unsound_raw_boxed_struct_field_write",
            "unsound_raw_borrowed_struct_field_write",
            "unsound_exposed_struct_field_write",
            "unsound_aliased_raw_parameters",
            "unsound_exposed_transmuted_field_write",
            "unsound_replaced_pair_in_helper",
            "unsound_replaced_inner_in_helper",
            "unsound_replaced_struct_field",
            "unsound_replaced_whole_struct",
            "unsound_nested_scalar_overwrite",
            "unsound_nested_scalar_row_reassigned",
            "unsound_nested_scalar_array_reassigned",
            "unsound_nested_pointer_slot",
            "unsound_nested_array_reassigned",
            "unsound_pointer_slot_overwrite",
            "unsound_pointer_array_reassigned",
        ]),
        ("UNKNOWN", &[
            "unsound_guarded_pointer_slot_read",
            "unsound_nested_other_row",
            "unsound_nested_row_reassigned",
            "unknown_external_pointer_slot",
            "unsound_pointer_array_alias_overwrite",
            "InvalidBucket::new",
        ]),
    ]);
    assert_contain(&output, "Allocated | Failed");
    assert_contain(&output, "ValidNum | Failed");
}

#[test]
fn checkpoint_regression_01() {
    let output = run_with_args("verify_units/target_selection/checkpoint_regression_01", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "deref_before_reassign", "UNSOUND");
    let statics = extract_block_after(&output, "function: two_static_mut_accesses");
    assert_eq!(
        statics.matches("unsafe checkpoint: bb0 -> static-mut-access").count(),
        2,
        "{statics}"
    );
    for block in statics.split("unsafe checkpoint: bb0 -> static-mut-access").skip(1) {
        let block = block.split("unsafe checkpoint:").next().unwrap();
        assert_contain(block, "Allocated | Proved");
        assert_contain(block, "Align | Proved");
    }
    let auto_trait = extract_block_after(&output, "unsafe impl Send for PlainWriteWithAtomicRead");
    assert_contain(auto_trait, "verdict: UNSAFE");
    let mixed_update = extract_block_after(&output, "unsafe impl Send for PlainWriteWithAtomicUpdate");
    assert_contain(mixed_update, "verdict: UNSAFE");

    let default_output = run_with_args("verify_units/target_selection/checkpoint_regression_01", &["verify", "--mode", "targeted"]);
    assert_function_result(&default_output, "deref_before_reassign", "UNKNOWN");
    let missing_contract = extract_block_after(&default_output, "function: deref_before_reassign");
    assert_contain(missing_contract, "missing target safety contract");
    assert_not_contain(missing_contract, "unsafe checkpoint");
}

#[test]
fn property_checker_regression_01() {
    let output = run_with_args(
        "verify_units/target_selection/property_checker_regression_01",
        CMD_VERIFY_TARGETED,
    );
    assert_unproved_exclusive(&output, "one_byte_reference", &["InBound"]);
    assert_unproved_exclusive(&output, "one_byte_array", &["Allocated"]);
    for function in [
        "borrowed_not_owner",
        "TwoFields::other_field_is_not_owned",
        "TwoPointers::other_pointer_is_not_owned",
        "option_not_owner",
        "offset_is_not_owner",
        "owned_struct_does_not_own_pointee",
        "stack_not_owner",
        "unknown_is_empty",
        "unknown_owner",
        "unknown_utf8",
    ] {
        assert_function_result(&output, function, "UNKNOWN");
    }
    for (function, property) in [
        ("unknown_external_inbound", "InBound"),
        ("unknown_external_allocated", "Allocated"),
        ("TwoByteBuffer::unknown_suffix", "Allocated"),
        ("TwoByteBuffer::unknown_prefix", "InBound"),
    ] {
        assert_function_result(&output, function, "UNKNOWN");
        let block = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(block, &format!("{property} | Unknown"));
    }
    assert_function_result(&output, "TwoByteBuffer::covered_range", "SOUND");
    assert_function_result(&output, "owner_from_precondition", "SOUND");
}

#[test]
fn mut_ptr_read_precond() {
    let output = run_with_args("verify_units/contracts/mut_ptr_read_precond", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "read_slot", "SOUND");
    assert_function_result(&output, "read_slot_without_init", "UNSOUND");
}
