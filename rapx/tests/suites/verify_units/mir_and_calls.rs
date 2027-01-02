// Unannotated Callee (Unknown) Cases
// A non-std unsafe callee with no `#[rapx::requires]`, no std JSON entry, and no
// `#[rapx::verify]` attribute cannot be discharged: the call site is reported as
// `Unknown`.  With no *confirmed* violation (`Failed`), the function's verdict is
// `UNKNOWN` (rather than `UNSOUND`), which is the "unannotated ⇒ unknown" rule.
#[test]
fn unknown_unsound_01() {
    let output = run_with_args("verify_units/contracts/unknown_unsound_01", CMD_VERIFY_TARGETED);
    assert_contain(&output, "function: unsound_callsite_without_contract");
    assert_contain(&output, "Unknown (missing safety contract:");
    assert_contain(&output, "result: UNKNOWN");
}

#[test]
fn invariant_unknown_01() {
    let output = run_with_args("verify_units/contracts/invariant_unknown_01", CMD_VERIFY_TARGETED);
    assert_contain(&output, "Pinned | Unknown (unsupported property)");
    assert_contain(&output, "result: UNKNOWN (1 unproved)");
}

#[test]
fn unsupported_mir_01() {
    let output = run_with_args("verify_units/vm/unsupported_mir_01", CMD_VERIFY_TARGETED);
    assert_verdicts(&output, &[
        ("UNKNOWN", &["unknown_inline_asm_write", "unknown_external_call_without_mir"]),
        ("UNSOUND", &[
            "unknown_fnmut_writes_argument",
            "unsound_direct_intrinsic_copy",
            "unsound_direct_assume",
        ]),
    ]);
    assert_unproved(&output, "unsound_direct_intrinsic_copy", "NonOverlap");
    assert_unproved(&output, "unsound_direct_assume", "ValidNum");
    assert_contain(&output, "Unknown (unsupported MIR)");
    let block = extract_block_after(&output, "function: unknown_inline_asm_write");
    assert_contain(block, "  unsupported operations:");
    assert_contain(block, "TerminatorKind::InlineAsm");
    assert_contain(block, "asm!(\"xor {0:e}, {0:e}\"");
    assert_contain(block, "unknown categories:");
    assert_contain(block, "unsupported_mir:");
    let block = extract_block_after(&output, "function: unknown_external_call_without_mir");
    assert_contain(block, "Unknown (MIR unavailable)");
    assert_contain(block, "  unsupported operations:");
    assert_contain(block, "MIR unavailable: external_clobber");
    assert_contain(block, "missing_mir:");
    let block = extract_block_after(&output, "function: unknown_fnmut_writes_argument");
    assert_contain(block, "ValidNum | Failed");
}

#[test]
fn closure_calls_01() {
    let output = run_with_args("verify_units/calls/closure_calls_01", CMD_VERIFY_TARGETED);
    assert_verdicts(&output, &[
        ("SOUND", &[
            "direct_closure",
            "direct_once_closure",
            "array_map_closure",
            "generic_bool_callback",
            "generic_callback_checked",
            "generic_readonly_callback",
            "generic_numeric_checked",
            "generic_field_callback_keeps_other",
            "array_map_generic",
            "array_simple_generic",
        ]),
        ("UNSOUND", &[
            "array_map_generic_bad",
            "array_map_generic_first_bad",
            "array_map_generic_stateful_bad",
            "array_simple_generic_bad",
            "generic_field_callback",
            "generic_callback",
            "generic_numeric_callback",
            "generic_once_callback",
        ]),
    ]);
    let callback = extract_block_after(&output, "function: generic_callback");
    assert_contain(callback, "ValidNum | Failed");
}

#[test]
fn array_length_limit_zero() {
    let output = run_with_args("verify_units/calls/closure_calls_01", &["verify", "--mode", "targeted", "--array-length-limit", "0"]);
    for function in ["array_map_generic_bad", "array_map_generic_first_bad", "array_simple_generic_bad"] {
        assert_function_result(&output, function, "LIKELY SOUND (with array length limit)");
    }
}

#[test]
fn array_length_limit_two() {
    let output = run_with_args("verify_units/calls/closure_calls_01", &["verify", "--mode", "targeted", "--array-length-limit", "2"]);
    assert_function_result(&output, "array_map_generic", "LIKELY SOUND (with array length limit)");
    assert_function_result(&output, "array_map_generic_bad", "UNSOUND");
    assert_function_result(&output, "array_map_generic_first_bad", "UNSOUND");
}

#[test]
fn copy_uninit_unsound_01() {
    let output = run_with_args("verify_units/init/copy_uninit_unsound_01", CMD_VERIFY_TARGETED);
    assert_unproved_exclusive(&output, "copy_uninit_into_slice", &["Init"]);
}

#[test]
fn copy_multi_unsound_01() {
    let output = run_with_args("verify_units/vm/copy_multi_unsound_01", CMD_VERIFY_TARGETED);
    assert_unproved_exclusive(&output, "copy_changes_second_element", &["ValidNum"]);
}

#[test]
fn copy_scratch_prefix_01() {
    let output = run_with_args("verify_units/vm/copy_scratch_prefix_01", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "copy_symbolic_prefix", "SOUND");
    assert_unproved_exclusive(&output, "copy_past_prefix", &["Init"]);
}

#[test]
fn intrinsic_coverage_01() {
    let output = run_with_args(
        "verify_units/vm/intrinsic_coverage_01",
        &["verify", "--mode", "targeted", "--path-limit", "64"],
    );
    for name in [
        "atomic::atomic_intrinsics",
        "atomic::atomic_store_load_flow",
        "atomic::atomic_store_load_zero_unsound",
        "integer::integer_intrinsics",
        "integer::integer_arithmetic_intrinsics",
        "integer::integer_control_intrinsics",
        "layout::layout_intrinsics",
        "layout::layout_reflection_intrinsics",
        "math::scalar_float_intrinsics",
        "math::scalar_float_arithmetic_intrinsics",
        "math::scalar_float_unchecked_intrinsics",
        "memory::memory_intrinsics",
        "memory::more_memory_intrinsics",
        "memory::pointer_misc_intrinsics",
        "memory::volatile_store_flow",
        "memory::nontemporal_store_flow",
        "memory::volatile_copy_flow",
        "memory::volatile_copy_nonoverlapping_flow",
        "memory::volatile_copy_nonoverlapping_overlap_unsound",
        "simd::more_simd_intrinsics",
        "simd::simd_float_intrinsics",
        "simd::simd_add_flow",
        "simd::simd_insert_flow",
        "simd::simd_dyn_insert_flow",
        "simd::simd_extract_bounds_unsound",
        "simd::simd_compare_flow",
        "simd::simd_zero_flow_unsound",
        "simd::simd_gather_zero_mask_flow",
        "simd::simd_masked_load_zero_mask_flow",
        "simd::simd_scatter_zero_mask_flow",
        "simd::simd_masked_store_zero_mask_flow",
        "simd::simd_masked_store_active_unsound",
        "simd::simd_intrinsics",
        "simd::simd_pointer_intrinsics",
        "simd::simd_reduction_intrinsics",
        "simd::simd_reduce_invalid_mask_unsound",
        "simd::simd_reduce_add_flow",
        "simd::simd_reduce_add_zero_unsound",
    ] {
        assert_contain(&output, &format!("function: {name}"));
    }
    assert_not_contain(&output, "verifier crashed");
    let atomic = extract_block_after(&output, "function: atomic::atomic_intrinsics");
    assert_contain(atomic, "atomic_singlethreadfence");
    let atomic_flow = extract_block_after(&output, "function: atomic::atomic_store_load_flow");
    assert_contain(atomic_flow, "result: SOUND");
    let atomic_zero = extract_block_after(&output, "function: atomic::atomic_store_load_zero_unsound");
    assert_contain(atomic_zero, "result: UNSOUND");
    let memory = extract_block_after(&output, "function: memory::memory_intrinsics");
    assert_contain(memory, "volatile_store");
    assert_contain(memory, "compare_bytes");
    let more_memory = extract_block_after(&output, "function: memory::more_memory_intrinsics");
    assert_contain(more_memory, "nontemporal_store");
    let simd = extract_block_after(&output, "function: simd::simd_intrinsics");
    assert_contain(simd, "simd_bitmask");
    let more_simd = extract_block_after(&output, "function: simd::more_simd_intrinsics");
    assert_contain(more_simd, "simd_reduce_add_unordered");
    let invalid_mask = extract_block_after(&output, "function: simd::simd_reduce_invalid_mask_unsound");
    assert_eq!(invalid_mask.matches("ValidSimdMask | Failed").count(), 2, "{invalid_mask}");
    let unsigned_mask = extract_block_after(&output, "function: simd::simd_reduce_unsigned_mask");
    assert_contain(unsigned_mask, "ValidSimdMask | Proved");
    assert_contain(invalid_mask, "result: UNSOUND");
    let reduction_flow = extract_block_after(&output, "function: simd::simd_reduce_add_flow");
    // Published catalogs before the empty-list migration used a numeric condition.
    let reduction = "core::intrinsics::simd::simd_reduce_add_ordered";
    if safety_tags::json::requirements(reduction).unwrap().is_empty() {
        assert_contain(reduction_flow, &format!("Unknown (missing safety contract: {reduction} "));
        assert_contain(reduction_flow, "result: UNKNOWN (1 unproved)");
    } else {
        assert_contain(reduction_flow, "result: SOUND");
    }
    assert_contain(reduction_flow.rsplit("-> need_nonzero").next().unwrap(), "ValidNum | Proved");
    let reduction_zero = extract_block_after(&output, "function: simd::simd_reduce_add_zero_unsound");
    assert_contain(reduction_zero, "ValidNum | Failed");
    assert_contain(reduction_zero, "result: UNSOUND");
    let float_simd = extract_block_after(&output, "function: simd::simd_float_intrinsics");
    assert_contain(float_simd, "simd_flog");
    let pointer_simd = extract_block_after(&output, "function: simd::simd_pointer_intrinsics");
    assert_contain(pointer_simd, "simd_with_exposed_provenance");
    let extract_bounds = extract_block_after(&output, "function: simd::simd_extract_bounds_unsound");
    assert_contain(extract_bounds, "ValidNum | Failed");
    assert_contain(extract_bounds, "result: UNSOUND");
    let overlap = extract_block_after(&output, "function: memory::volatile_copy_nonoverlapping_overlap_unsound");
    assert_contain(overlap, "NonOverlap | Failed");
    assert_contain(overlap, "result: UNSOUND");
    for (name, outcome) in [
        ("simd::simd_add_flow", "ValidNum | Proved"),
        ("simd::simd_insert_flow", "ValidNum | Proved"),
        ("simd::simd_dyn_insert_flow", "ValidNum | Proved"),
        ("simd::simd_compare_flow", "ValidNum | Proved"),
        ("simd::simd_zero_flow_unsound", "ValidNum | Failed"),
        ("simd::simd_gather_zero_mask_flow", "ValidNum | Proved"),
        ("simd::simd_masked_load_zero_mask_flow", "ValidNum | Proved"),
        ("simd::simd_scatter_zero_mask_flow", "ValidNum | Proved"),
        ("simd::simd_masked_store_zero_mask_flow", "ValidNum | Proved"),
        ("simd::simd_masked_store_active_unsound", "ValidNum | Failed"),
        ("memory::volatile_store_flow", "ValidNum | Proved"),
        ("memory::nontemporal_store_flow", "ValidNum | Proved"),
        ("memory::volatile_copy_flow", "ValidNum | Proved"),
        ("memory::volatile_copy_nonoverlapping_flow", "ValidNum | Proved"),
        ("atomic::atomic_store_load_flow", "ValidNum | Proved"),
        ("atomic::atomic_store_load_zero_unsound", "ValidNum | Failed"),
    ] {
        let block = extract_block_after(&output, &format!("function: {name}"));
        let final_checkpoint = block.rsplit("-> need_nonzero").next().unwrap();
        assert_contain(final_checkpoint, outcome);
        if matches!(name, "simd::simd_add_flow" | "simd::simd_insert_flow" | "simd::simd_dyn_insert_flow") {
            let splat = "core::intrinsics::simd::simd_splat";
            if safety_tags::json::requirements(splat).unwrap().is_empty() {
                assert_contain(block, &format!("Unknown (missing safety contract: {splat} "));
                assert_contain(block, "result: UNKNOWN");
            } else {
                assert_not_contain(block, "missing safety contract");
            }
            assert_not_contain(block, "unmodeled intrinsic");
        }
        if matches!(name, "memory::volatile_copy_flow" | "memory::volatile_copy_nonoverlapping_flow") {
            assert_contain(block, "result: SOUND");
        }
    }
    for name in [
        "simd::simd_intrinsics",
        "simd::more_simd_intrinsics",
        "simd::simd_reduction_intrinsics",
        "simd::simd_float_intrinsics",
        "simd::simd_pointer_intrinsics",
    ] {
        let block = extract_block_after(&output, &format!("function: {name}"));
        assert_not_contain(block, "unmodeled intrinsic");
    }
}

#[test]
fn intrinsic_effects_01() {
    let output = run_with_args("verify_units/vm/intrinsic_effects_01", CMD_VERIFY_TARGETED);
    assert_verdicts(&output, &[
        ("SOUND", &[
            "sound_after_write_bytes",
            "sound_after_zero_count_write_bytes",
            "sound_after_array_fill",
            "sound_raw_eq_same_pointer",
            "sound_raw_eq_equal_values",
            "sound_after_exact_div",
            "sound_after_float_to_int",
            "sound_after_typed_swap",
        ]),
        ("UNSOUND", &[
            "unsound_after_write_bytes",
            "unsound_after_array_fill",
            "unsound_after_typed_swap",
        ]),
        ("UNKNOWN", &["unknown_after_symbolic_write_bytes"]),
    ]);
    assert_not_contain(&output, "Numeric expression in ");
    let block = extract_block_after(&output, "function: unknown_after_symbolic_write_bytes");
    assert_contain(block, "Unknown (unsupported call effect)");
    assert_contain(block, "unsupported_effect: 1");
    let block = extract_block_after(&output, "function: unsound_after_write_bytes");
    assert_contain(block, "bb1 -> need_nonzero");
    assert_contain(block, "ValidNum | Failed");
}

#[test]
fn intrinsic_flow_01() {
    let output = run_with_args("verify_units/vm/intrinsic_flow_01", CMD_VERIFY_TARGETED);
    assert_verdicts(&output, &[
        ("SOUND", &[
            "sound_repeated_array_field",
            "sound_symbolic_repeated_array_field",
            "sound_thread_local_value",
            "sound_thread_local_wide_value",
            "sound_thread_local_mut_write",
            "sound_thread_local_mut_inlined_write",
            "sound_unrelated_black_box",
            "sound_black_box_value",
            "sound_inline_write_bytes",
            "sound_direct_intrinsic_copy",
            "sound_repeated_array_read",
            "sound_large_repeated_array_read",
            "sound_large_symbolic_array_read",
            "sound_reassigned_repeated_array",
            "sound_repeated_array_reference",
            "sound_symbolic_array_write",
            "sound_array_overwrite",
            "sound_explicit_array_read",
            "sound_symbolic_array_read",
        ]),
        ("UNSOUND", &[
            "unsound_repeated_array_field",
            "unsound_thread_local_value",
            "unsound_thread_local_mut_write",
            "unsound_thread_local_mut_initial",
            "unsound_thread_local_mut_inlined_write",
            "unsound_black_box_value",
            "unsound_inline_write_bytes",
            "unsound_direct_intrinsic_copy",
            "unsound_symbolic_array_write",
            "unsound_repeated_array_read",
            "unsound_array_overwrite",
            "unsound_symbolic_array_read",
        ]),
        ("UNKNOWN", &["unknown_volatile_store_wrapper"]),
    ]);
    // The NonVolatile placeholder only applies to the contract on the copy.
    let copy = extract_block_after(&output, "function: sound_direct_intrinsic_copy");
    assert_contain(copy, "NonVolatile::<T>(src, count) | Proved");
    assert_contain(copy, "NonVolatile::<T>(dst, count) | Proved");
    let block = extract_block_after(&output, "function: unknown_volatile_store_wrapper");
    assert_contain(block, "  unsupported operations:");
    assert_contain(block, "volatile_store");
    assert_contain(block, " | UNKNOWN:");
}

#[test]
fn tail_call_unsafe_checkpoint() {
    let output = run_with_args("verify_units/calls/tail_call_01", CMD_VERIFY_TARGETED);
    assert_verdicts(&output, &[
        ("SOUND", &["sound_tail_call", "sound_tail_call_guarded", "sound_after_tail_helper"]),
        ("UNSOUND", &[
            "unsound_tail_call",
            "unsound_tail_call_input",
            "unsound_after_tail_helper",
            "unsound_after_tail_write",
        ]),
        ("UNKNOWN", &["unknown_tail_fnptr", "unknown_indirect_call"]),
    ]);
}

#[test]
fn rvalue_rare_sound_01() {
    let output = run_with_args("verify_units/vm/rvalue_rare_sound_01", CMD_VERIFY_TARGETED);
    assert_verdicts(&output, &[
        ("SOUND", &["sound_thread_local_ref", "sound_wrap_unsafe_binder"]),
        ("UNSOUND", &["unsound_wrap_unsafe_binder", "unsound_scalar_deref_zero"]),
    ]);
    assert_not_contain(&output, "verifier crashed");
}

#[test]
fn contract_method_call_01() {
    let output = run_with_args("verify_units/contracts/contract_method_call_01", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "Capacity::sound_len", "SOUND");
    assert_function_result(&output, "Capacity::sound_iter", "SOUND");
    assert_function_result(&output, "Capacity::sound_nonzero", "SOUND");
    assert_function_result(&output, "Capacity::unsound_zero", "UNSOUND");
}
