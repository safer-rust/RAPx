// ============================================================
// Property-oriented verify units.
//
// Each property block lists its SOUND cases first, then its UNSOUND
// cases.  Sound cases assert `result: SOUND`; unsound cases assert
// that the named property is unproved — either *exclusively*
// (`unsound_tests!` / `unsound_hazard_tests!`, the failing property is
// the only one) or *weakly* (`unsound_weak_tests!`, the failing set may
// cascade and only the primary property is pinned).
// ============================================================

fn assert_result_counts(output: &str, expected: [usize; 3]) {
    let actual = ["SOUND", "UNSOUND", "UNKNOWN"]
        .map(|result| output.matches(&format!("result: {result}")).count());
    assert_eq!(actual, expected, "unexpected result counts\n{output}");
    assert_eq!(
        output.matches("[rapx::verify] function: ").count(),
        expected.iter().sum::<usize>(),
        "unexpected function count\n{output}"
    );
}

#[test]
fn annotated_loop_operations() {
    let fixture = project_path("verify_units/loop_annotations_01");
    let _lock = LockGuard::new(fixture.join(".rapx-test.lock"));
    let result = Command::new("cargo")
        .args(["test", "--lib", "--quiet"])
        .current_dir(fixture)
        .output()
        .expect("run annotated loop cases");
    assert!(result.status.success(), "{}\n{}",
        String::from_utf8_lossy(&result.stdout), String::from_utf8_lossy(&result.stderr));
}

#[test]
fn loop_annotations_by_header() {
    let output = run_with_args(
        "verify_units/loop_annotations_01",
        &["verify", "--mode", "targeted", "--debug-contracts", "--array-length-limit", "2"],
    );
    // The first loop has three attributes and four properties. The second has two of each.
    let heads: Vec<_> = output.split("loop annotations in ")
        .filter(|s| s.starts_with("count_up_and_down at ")).collect();
    assert_eq!(heads.len(), 2, "{output}");
    assert_contain(heads[0], "rapx::loops::requires: i == 0");
    assert_contain(heads[0], "rapx::loops::invariant: 0 <= i, i <= limit");
    assert_contain(heads[0], "rapx::loops::ensures: i == limit");
    assert_eq!(heads[0].matches("operands:").count(), 4, "{output}");
    assert_contain(heads[1], "rapx::loops::invariant: i >= 0");
    assert_contain(heads[1], "rapx::loops::ensures: i == 0");
    assert_eq!(heads[1].matches("operands:").count(), 2, "{output}");

    // Point to the rejected attribute, including on a function without a verify target.
    let source = include_str!("../verify_units/loop_annotations_01/src/lib.rs");
    for clause in ["invariant(i + 1 <= 4)", "ensures(i == 0)"] {
        let line = source[..source.rfind(clause).unwrap()].lines().count();
        assert_contain(&output, &format!("invalid loop annotation at src/lib.rs:{line}:"));
    }
}

#[test]
fn loop_ensures_init() {
    let output = run_with_args(
        "verify_units/loop_annotations_01",
        &[
            "verify", "--mode", "targeted", "--debug-contracts",
            "--module", "initialize", "--array-length-limit", "2",
        ],
    );
    assert_not_contain(&output, "invalid loop annotation");
    assert_contain(&output, "loop annotations in initialize at ");
    assert_contain(&output, "rapx::loops::ensures: Init(buf, u32, N)");
    // buf is the first argument. Check all three bound operands, including N = 0.
    assert_contain(&output, "operands: [_1], [u32], [0, 1, 2]");
}

#[test]
fn loop_ensures_init_summary() {
    let output = run_with_args(
        "verify_units/loop_annotations_01",
        &["verify", "--mode", "targeted", "--module", "init_effect"],
    );
    for (function, verdict) in [
        ("init_effect::full_buffer", "SOUND (with assumed loop contract)"),
        // The call uses a summary, while the function-exit invariant still unrolls the loop.
        ("init_effect::full_slice", "SOUND (with loop bound, assumed loop contract)"),
    ] {
        assert_function_result(&output, function, verdict);
        let full = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(full, "assumed ensures");
        assert_contain(full, "Init | Proved");
    }

    for function in ["init_effect::overwritten_tail", "init_effect::overwritten_after_summary"] {
        assert_function_result(&output, function, "UNKNOWN");
        let partial = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(partial, "assumed ensures");
        assert_contain(partial, "Init | Unknown");
    }
}

#[test]
fn loop_invariant_init_summary() {
    let output = run_with_args(
        "verify_units/loop_annotations_01",
        &["verify", "--mode", "targeted", "--module", "init_effect"],
    );
    let previous = "init_effect::read_previous_iteration";
    assert_function_result(&output, previous, "SOUND");
    let proof = extract_block_after(&output, &format!("function: {previous}"));
    assert_contain(proof, "proved invariant");
    assert_not_contain(proof, "with assumed loop contract");
    assert_not_contain(proof, "loop bound");
    assert_contain(proof, "Init | Proved");

    let overwrite = "init_effect::read_after_previous_overwrite";
    assert_function_result(&output, overwrite, "UNKNOWN");
    let proof = extract_block_after(&output, &format!("function: {overwrite}"));
    assert_contain(proof, "assumed invariant");
    assert_contain(proof, "Init | Unknown");

    let rebound = extract_block_after(&output, "function: init_effect::rebound_buffer");
    assert_not_contain(rebound, "assumed invariant");
    assert_contain(rebound, "Init |");
}

#[test]
fn loop_ensures_normal_break_exits() {
    let output = run_with_args(
        "verify_units/loop_annotations_01",
        &["verify", "--mode", "targeted", "--module", "multi_exit"],
    );
    for function in ["multi_exit::condition_or_break", "multi_exit::two_breaks"] {
        assert_function_result(&output, function, "SOUND");
        let proof = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(proof, "proved ensures");
        assert_not_contain(proof, "with assumed loop contract");
        assert_contain(proof, "ValidNum | Proved");
    }

    for (function, property) in [
        ("multi_exit::break_changes_value", "ValidNum"),
        ("multi_exit::break_overwrites_tail", "Init"),
    ] {
        assert_function_result(&output, function, "UNKNOWN");
        let proof = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(proof, "assumed ensures");
        assert_contain(proof, &format!("{property} | Unknown"));
    }

    for function in [
        "multi_exit::return_before_loop_exit",
        "multi_exit::break_to_outer",
        "multi_exit::checkpoint_before_break",
    ] {
        assert_function_result(&output, function, "UNSOUND");
        let proof = extract_block_after(&output, &format!("function: {function}"));
        assert_not_contain(proof, "assumed ensures");
    }
}

#[test]
fn verify_independent_loop_contracts() {
    let output = run_with_args(
        "verify_units/loop_annotations_01",
        &["verify", "--module", "induction"],
    );
    let correct = "induction::condition_or_break";
    assert_function_result(&output, correct, "SOUND");
    let proof = extract_block_after(&output, &format!("function: {correct}"));
    for phase in ["first entry", "backedge", "normal exit"] {
        assert_contain(proof, phase);
    }
    assert_not_contain(proof, "assumed loop contract");

    let bad_entry = "induction::false_on_entry";
    assert_function_result(&output, bad_entry, "UNSOUND");
    let proof = extract_block_after(&output, &format!("function: {bad_entry}"));
    assert_contain(proof, "first entry");
    assert_contain(proof, "ValidNum | Failed");

    for (function, phase) in [
        ("induction::false_on_backedge", "backedge"),
        ("induction::false_on_continue", "backedge"),
        ("induction::false_on_break", "normal exit"),
    ] {
        assert_function_result(&output, function, "UNKNOWN");
        let proof = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(proof, phase);
        assert_contain(proof, "obligation does not follow from the loop invariant");
    }
    assert_function_result(&output, "induction::malformed_contract", "UNKNOWN");

    let limited = run_with_args(
        "verify_units/loop_annotations_01",
        &["verify", "--module", correct, "--path-limit", "1"],
    );
    assert_function_result(&limited, correct, "UNKNOWN");
    assert_contain(&limited, "coverage incomplete");

    let memory = "init_effect::full_buffer";
    let unsupported = run_with_args(
        "verify_units/loop_annotations_01",
        &["verify", "--module", memory],
    );
    assert_function_result(&unsupported, memory, "SOUND (with assumed loop contract)");
    assert_contain(&unsupported, "loop contract proof: UNKNOWN");

    let refuted = "induction::refuted_assumption";
    assert_function_result(&output, refuted, "UNSOUND");
    let proof = extract_block_after(&output, &format!("function: {refuted}"));
    assert_contain(proof, "unsafe checkpoint:");
    assert_not_contain(proof, "assumed invariant");
}

#[test]
fn verify_loop_init_contracts() {
    let output = run_with_args(
        "verify_units/loop_annotations_01",
        &["verify", "--mode", "targeted", "--module", "memory_induction"],
    );
    for function in [
        "memory_induction::certified_array",
        "memory_induction::certified_slice",
        "memory_induction::extend_caller_prefix",
        "memory_induction::read_then_append",
    ] {
        assert_function_result(&output, function, "SOUND");
        let proof = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(proof, "loop contract proof: SOUND");
        assert_contain(proof, "proved ensures");
        assert_not_contain(proof, "with assumed loop contract");
    }

    for function in ["memory_induction::skip_write", "memory_induction::overwrite_prefix"] {
        assert_function_result(&output, function, "SOUND (with assumed loop contract)");
        let proof = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(proof, "loop contract proof: UNKNOWN");
        assert_contain(proof, "the initialized prefix does not cover the loop obligation");
    }

    let reading = "memory_induction::read_at_prefix_end";
    assert_function_result(&output, reading, "UNKNOWN");
    let proof = extract_block_after(&output, &format!("function: {reading}"));
    assert_contain(proof, "loop read is not covered by the initialized prefix");
    assert_contain(proof, "assumed invariant");
    assert_not_contain(proof, "proved invariant");
}

#[test]
fn loop_invariant_disjoint_indices() {
    let output = run_with_args(
        "verify_units/loop_annotations_01",
        &[
            "verify", "--mode", "targeted", "--debug-contracts",
            "--module", "disjoint_indices", "--array-length-limit", "2",
        ],
    );
    assert_not_contain(&output, "invalid loop annotation");
    assert_contain(&output, "loop annotations in disjoint_indices::get_disjoint_unchecked_mut");
    assert_contain(&output, "(header bb");
    assert_eq!(output.matches("rapx::loops::invariant: i <= N").count(), 1, "{output}");

    // MIR local numbers vary by compiler. The predicate must read the iterator's
    // start at the head, where the body item is not yet available.
    let iterator = output.lines().find_map(|line| {
        line.split_once("i: ")?.1.strip_suffix(".start at head")
    }).unwrap_or_else(|| panic!("missing range binding\n{output}"));
    assert_contain(&output, &format!("operands: [{iterator}.start], [0, 1, 2]"));
}

#[test]
fn loop_invariant_symbolic_range() {
    let output = run_with_args(
        "verify_units/loop_annotations_01",
        &[
            "verify", "--mode", "targeted",
            "--module", "disjoint_indices", "--array-length-limit", "2",
        ],
    );
    assert_function_result(&output, "disjoint_indices::get_disjoint_unchecked_mut", "SOUND");
    let checkpoint = |name: &str| {
        output.split("unsafe checkpoint:").skip(1)
            .find(|block| block.lines().next().is_some_and(|line| line.contains(name)))
            .unwrap_or_else(|| panic!("missing {name}\n{output}"))
    };
    let assumed = "symbolic index, assumed invariant";
    for name in ["::get_unchecked (", "::add ("] {
        let block = checkpoint(name);
        assert_contain(block, assumed);
        assert_contain(block, "InBound | Proved");
    }
    // A numeric bound alone cannot establish initialization on loop exit.
    let exit = checkpoint("::assume_init (");
    assert_not_contain(exit, assumed);
    assert_contain(exit, "Init | Proved");
}

#[test]
fn loop_exit_effect_with_deeper_repeat() {
    let output = run_with_args(
        "verify_units/loop_annotations_01",
        &[
            "verify", "--mode", "targeted", "--module", "exit_effect", "--postfix-repeat", "13",
        ],
    );
    assert_unproved_exclusive(&output, "exit_effect::delayed_loop_write", &["ValidNum"]);
}

#[test]
fn loop_exit_effect_with_auto_repeat() {
    let output = run_with_args(
        "verify_units/loop_annotations_01",
        &["verify", "--mode", "targeted", "--module", "exit_effect"],
    );
    assert_function_result(&output, "exit_effect::delayed_loop_write", "UNKNOWN");
    let delayed = extract_block_after(&output, "function: exit_effect::delayed_loop_write");
    assert_contain(delayed, "assumed ensures");
    assert_not_contain(delayed, "ValidNum | Failed");
    assert_function_result(&output, "exit_effect::inconsistent_loop_exit", "UNKNOWN");
    assert_contain(&output, "inconsistent loop contract");

    let exact = "exit_effect::exact_loop_exit";
    assert_function_result(&output, exact, "SOUND");
    let exact_proof = extract_block_after(&output, &format!("function: {exact}"));
    assert_contain(exact_proof, "proved ensures");
    assert_not_contain(exact_proof, "with assumed loop contract");

    for (name, assumption) in [
        ("check_inside_loop", "assumed invariant"),
        ("check_inside_loop", "assumed ensures"),
        ("check_before_loop_effect", "assumed invariant"),
    ] {
        let function = format!("exit_effect::{name}");
        assert_function_result(&output, &function, "SOUND (with assumed loop contract)");
        let block = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(block, assumption);
        assert_contain(block, "ValidNum | Proved");
    }

    let effect_before_check =
        extract_block_after(&output, "function: exit_effect::loop_effect_before_check");
    assert_not_contain(effect_before_check, "assumed invariant");
    assert_contain(effect_before_check, "ValidNum | Failed");
}

#[test]
fn ptr_from_raw_pointer_argument() {
    let output = run_with_args("verify_units/ptr_from_shared_owner_01", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "raw_pointer_argument", "UNSOUND");
    let raw = extract_block_after(&output, "function: raw_pointer_argument");
    assert_contain(raw, "PtrFrom | Failed");
}

#[test]
fn shared_owner_strong_count_contracts() {
    let output = run_with_args("verify_units/ptr_from_shared_owner_01", CMD_VERIFY_TARGETED);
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
}

#[test]
fn ptr_from_rc_reference_argument() {
    let output = run_with_args("verify_units/ptr_from_shared_owner_01", CMD_VERIFY_TARGETED);
    let borrowed = extract_block_after(&output, "function: rc_reference_argument");
    assert_contain(borrowed, "PtrFrom | Proved");
    assert_not_contain(borrowed, "result: UNSOUND");
}

#[test]
fn ptr_from_reused_raw_with_other_share() {
    let output = run_with_args("verify_units/ptr_from_shared_owner_01", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "reused_raw_with_other_share", "UNSOUND");
    let reused = extract_block_after(&output, "function: reused_raw_with_other_share");
    assert_contain(reused, "PtrFrom | Failed");
}

#[test]
fn custom_owner_count_contract() {
    let output = run_with_args("verify_units/ptr_from_shared_owner_01", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "custom_owner_contract", "SOUND");
    let block = extract_block_after(&output, "function: custom_owner_contract");
    assert_contain(block, "ValidNum | Proved");
}

#[test]
fn vm_state_precision_01() {
    let modes: [&[&str]; 2] = [
        CMD_VERIFY_TARGETED,
        &["verify", "--mode", "targeted", "--", "--release"],
    ];
    for mode in modes {
        let output = run_with_args("verify_units/vm_state_precision_01", mode);
        for function in ["boxed_zero_sound", "boxed_scalar_sound", "constant_big_sound", "maximum_constant_sound", "shifted_big_sound", "shifted_twice_big_sound", "literal_big_sound"] {
            assert_function_result(&output, function, "SOUND");
        }
        for function in ["boxed_zero_unsound", "boxed_unknown_unsound", "boxed_scalar_unsound", "constant_zero_unsound"] {
            assert_function_result(&output, function, "UNSOUND");
        }
    }
}

#[test]
fn vm_inline_args_01() {
    let output = run_with_args("verify_units/vm_inline_args_01", CMD_VERIFY_TARGETED);
    // An inlined argument takes the fields of its own copy chain in the
    // caller, not those of an unrelated caller local with the same index.
    assert_function_result(&output, "start_nonzero", "UNSOUND");
    let block = extract_block_after(&output, "function: start_nonzero");
    assert_contain(block, "ValidNum | Failed");
    assert_function_result(&output, "one_nonzero", "SOUND");
}

// Regression coverage for issue #375.
#[test]
fn init_std_unsound_21() {
    let output = run_with_args("verify_units/init_std_unsound_21", CMD_VERIFY_TARGETED);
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
fn validptr_unsound_11() {
    let release = &["verify", "--mode", "targeted", "--", "--release"];
    for mode in [CMD_VERIFY_TARGETED, release.as_slice()] {
        let output = run_with_args("verify_units/validptr_unsound_11", mode);
        assert_function_result(&output, "input_drop_read", "UNSOUND");
        assert_contain(&output, "ValidPtr | Failed");
    }
}

#[test]
fn init_std_sound_09() {
    let output = run_with_args("verify_units/init_std_sound_09", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "header_read_inside", "SOUND");
    assert_contain(&output, "ValidPtr | Proved");
    assert_contain(&output, "Init | Proved");
}

#[test]
fn vm_numeric_semantics_01() {
    let modes: [&[&str]; 2] = [
        CMD_VERIFY_TARGETED,
        &["verify", "--mode", "targeted", "--", "--release"],
    ];
    for mode in modes {
        let output = run_with_args("verify_units/vm_numeric_semantics_01", mode);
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
    let modes: [&[&str]; 2] = [
        CMD_VERIFY_TARGETED,
        &["verify", "--mode", "targeted", "--", "--release"],
    ];
    for mode in modes {
        let output = run_with_args("verify_units/vm_integer_domain_01", mode);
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
    let output = run_with_args("verify_units/alias_unsound_27", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "Outer::get", "UNSOUND");
    assert_contain(extract_block_after(&output, "function: Outer::get"), "[hazard] Alias | Failed");
    assert_unproved(&output, "Outer::get", "NonNull");
}

#[test]
fn pointer_slot_origin_cases() {
    let output = run_with_args("verify_units/pointer_slot_origin_01", CMD_VERIFY_TARGETED);
    assert_result_counts(&output, [27, 19, 6]);
    assert_contain(&output, "Allocated | Failed");
    assert_contain(&output, "ValidNum | Failed");
}

#[test]
fn checkpoint_regression_01() {
    let output = run_with_args("verify_units/checkpoint_regression_01", CMD_VERIFY_TARGETED);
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

    let default_output = run_with_args("verify_units/checkpoint_regression_01", &["verify", "--mode", "targeted"]);
    assert_function_result(&default_output, "deref_before_reassign", "UNKNOWN");
    let missing_contract = extract_block_after(&default_output, "function: deref_before_reassign");
    assert_contain(missing_contract, "missing target safety contract");
    assert_not_contain(missing_contract, "unsafe checkpoint");
}

#[test]
fn property_checker_regression_01() {
    let output = run_with_args(
        "verify_units/property_checker_regression_01",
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

// Align
sound_tests! {
    align_sound_01: "verify_units/align_sound_01"  => "sound_named_contract_binds_callsite_arg",
    align_sound_02: "verify_units/align_sound_02"  => "sound_enum_paths_inside_scc",
    align_sound_03: "verify_units/align_sound_03"  => "sound_scc_selects_aligned_source",
    align_sound_04: "verify_units/align_sound_04"  => "sound_scc_computes_aligned_offset",
    align_sound_05: "verify_units/align_sound_05"  => "sound_nested_scc_controller",
    align_sound_06: "verify_units/align_sound_06"  => "sound_iteration_count_switches_aligned_offsets",
    align_sound_07: "verify_units/align_sound_07"  => "sound_unrelated_scc_does_not_pollute_align",
    align_sound_08: "verify_units/align_sound_08"  => "sound_unrelated_nested_scc_with_bad_scratch",
    align_sound_09: "verify_units/align_sound_09"  => "sound_pre_scc_guard_with_scc_offsets",
    align_sound_10: "verify_units/align_sound_10" => "sound_scc_internal_noise_ignored",
    align_sound_11: "verify_units/align_sound_11" => "sound_helper_with_conjunctive_guard",
    align_sound_12: "verify_units/align_sound_12" => "sound_nested_if_before_helper",
    align_sound_13: "verify_units/align_sound_13" => "sound_helper_return_paths_all_aligned",
    align_sound_14: "verify_units/align_sound_14" => "sound_multi_hop_helper",
    align_sound_15: "verify_units/align_sound_15" => "sound_unrelated_condition_ignored",
    align_sound_16: "verify_units/align_sound_16" => "sound_add_sub_chain",
    align_sound_17: "verify_units/align_sound_17" => "sound_offset_zero_preserves_align",
    align_sound_18: "verify_units/align_sound_18" => "sound_usize_round_trip",
    align_sound_19: "verify_units/align_sound_19" => "sound_usize_add_guarded",
    align_sound_20: "verify_units/align_sound_20" => "sound_usize_mul_div_offset",
    align_sound_21: "verify_units/align_sound_21" => "sound_repr_c_field",
    align_sound_22: "verify_units/align_sound_22" => "sound_repr_align_object",
    align_sound_23: "verify_units/align_sound_23" => "sound_zst_trivial_alignment",
    align_sound_24: "verify_units/align_sound_24" => "sound_trait_bound_cross_cast",
    align_sound_25: "verify_units/align_sound_25" => "sound_contract_type_param_binds_concrete",
    align_sound_26: "verify_units/align_sound_26" => "sound_contract_type_param_binds_generic",
}

#[test]
fn align_required_const() {
    let output = run_with_args("verify_units/align_sound_27", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "cast_words", "SOUND");
    assert_function_result(&output, "cast_words_mut", "SOUND");
}

unsound_tests! {
    align_unsound_01: "verify_units/align_unsound_01"  => "unsound_enum_paths_inside_scc" => "Align",
    align_unsound_02: "verify_units/align_unsound_02"  => "unsound_scc_selects_mixed_source" => "Align",
    align_unsound_03: "verify_units/align_unsound_03"  => "unsound_scc_computes_misaligned_offset" => "Align",
    align_unsound_04: "verify_units/align_unsound_04"  => "unsound_nested_scc_controller" => "Align",
    align_unsound_05: "verify_units/align_unsound_05"  => "unsound_iteration_count_can_leave_unaligned" => "Align",
    align_unsound_06: "verify_units/align_unsound_06"  => "unsound_pre_scc_guard_overwritten_by_scc" => "Align",
    align_unsound_07: "verify_units/align_unsound_07"  => "unsound_scc_guard_only_on_one_branch" => "Align",
    align_unsound_08: "verify_units/align_unsound_08"  => "unsound_helper_with_disjunctive_guard" => "Align",
    align_unsound_09: "verify_units/align_unsound_09"  => "unsound_helper_return_path_selects_bad_ptr" => "Align",
    align_unsound_10: "verify_units/align_unsound_10" => "unsound_multi_hop_missing_offset_guard" => "Align",
    align_unsound_11: "verify_units/align_unsound_11" => "unsound_sub_missing_guard" => "Align",
    align_unsound_12: "verify_units/align_unsound_12" => "unsound_byte_offset_one" => "Align",
    align_unsound_13: "verify_units/align_unsound_13" => "unsound_usize_add_missing_offset_guard" => "Align",
    align_unsound_14: "verify_units/align_unsound_14" => "unsound_repr_packed_field" => "Align",
    align_unsound_15: "verify_units/align_unsound_15" => "unsound_four_phase_scc_alignment" => "Align",
    align_unsound_16: "verify_units/align_unsound_16" => "unsound_trait_bound_cross_cast" => "Align",
    align_unsound_17: "verify_units/align_unsound_17" => "unsound_contract_type_param_binds_generic" => "Align",
    align_unsound_18: "verify_units/align_unsound_18" => "unsound_unbounded_generic_cross_cast" => "Align",
}

#[test]
fn align_extended_unsound_cases() {
    let output = run_with_args("verify_units/align_unsound_18", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "unsound_vec_u8_buffer_alignment", "UNSOUND");
    let wide = extract_block_after(&output, "function: unsound_wide_call_argument");
    assert_contain(wide, "Align | Failed");
    assert_function_result(&output, "unsound_wide_call_argument", "UNSOUND");
    assert_function_result(&output, "sound_wide_call_argument", "SOUND");
    assert_function_result(&output, "sound_trait_assoc_const_argument", "SOUND");
    assert_contain(&output, "Align | Failed");
}

#[test]
fn align_projection_pointee_cases() {
    let output = run_with_args("verify_units/align_unsound_19", CMD_VERIFY_TARGETED);
    let unsound = extract_block_after(&output, "function: unsound_projection_pointee");
    assert_contain(unsound, "Align | Failed");
    assert_function_result(&output, "unsound_projection_pointee", "UNSOUND");
    assert_function_result(&output, "sound_projection_pointee", "SOUND");
}

unsound_weak_tests! {
    align_unsound_20: "verify_units/align_unsound_20" => "unsound_misaligned_array_chunks" => "Align",
}

// Allocated
sound_tests! {
    allocated_sound_01: "verify_units/allocated_sound_01" => "sound_stack_local_allocated",
    allocated_sound_02: "verify_units/allocated_sound_02" => "sound_slice_prefix_allocated",
    allocated_sound_03: "verify_units/allocated_sound_03" => "sound_live_vec_allocated",
    allocated_sound_04: "verify_units/allocated_sound_04" => "sound_live_box_allocated",
    allocated_sound_05: "verify_units/allocated_sound_05" => "sound_branch_selects_live_local",
    allocated_sound_06: "verify_units/allocated_sound_06" => "sound_loop_slice_element_allocated",
    allocated_sound_07: "verify_units/allocated_sound_07" => "sound_scc_selects_live_array",
    allocated_sound_08: "verify_units/allocated_sound_08" => "sound_intra_returns_slice_pointer",
    allocated_sound_09: "verify_units/allocated_sound_09" => "sound_chunks_exact",
    allocated_sound_10: "verify_units/allocated_sound_10" => "sound_boxed_generic_struct_allocated",
    allocated_sound_11: "verify_units/allocated_sound_11" => "sound_local_view_not_returned",
    // Views returned in a tuple that point into a parameter, a local view that
    // is not returned, and returned views of a function with an unwind exit.
    allocated_sound_12: "verify_units/allocated_sound_12" => "split_param",
    allocated_sound_12_local_used_inside: "verify_units/allocated_sound_12" => "local_used_inside",
    allocated_sound_12_tail_after_call: "verify_units/allocated_sound_12" => "tail_after_call",
    allocated_sound_12_split_after_call: "verify_units/allocated_sound_12" => "split_after_call",
}

unsound_tests! {
    allocated_unsound_01: "verify_units/allocated_unsound_01"  => "unsound_null_not_allocated" => "Allocated",
    allocated_unsound_02: "verify_units/allocated_unsound_02"  => "unsound_stack_scope_ended" => "Allocated",
    allocated_unsound_03: "verify_units/allocated_unsound_03"  => "unsound_vec_dropped_before_use" => "Allocated",
    allocated_unsound_04: "verify_units/allocated_unsound_04"  => "unsound_empty_slice_needs_one_element" => "Allocated",
    allocated_unsound_05: "verify_units/allocated_unsound_05"  => "unsound_branch_may_select_null" => "Allocated",
    allocated_unsound_06: "verify_units/allocated_unsound_06"  => "unsound_scc_overwrites_with_null" => "Allocated",
    allocated_unsound_08: "verify_units/allocated_unsound_08"  => "unsound_slice_too_short_for_requested_len" => "Allocated",
    allocated_unsound_09: "verify_units/allocated_unsound_09"  => "unsound_intra_returns_dangling_pointer" => "Allocated",
    allocated_unsound_10: "verify_units/allocated_unsound_10" => "unsound_scc_selects_dead_temporary" => "Allocated",
    allocated_unsound_11: "verify_units/allocated_unsound_11" => "unsound_adjacent_stack_objects_do_not_merge" => "Allocated",
}

unsound_tests_multi! {
    allocated_unsound_13: "verify_units/allocated_unsound_13" => [
        "unsound_chunks_one_too_many" => "ValidPtr",
        "unsound_chunks_start_late" => "ValidPtr",
    ],
}

unsound_weak_tests! {
    allocated_unsound_14: "verify_units/allocated_unsound_14" => "unsound_any_generic_struct_pointer" => "Allocated",
    allocated_unsound_15: "verify_units/allocated_unsound_15" => "unsound_local_array_escape" => "Allocated",
    // The same escape when the views are returned in a tuple, as in
    // `split_at_unchecked`: both fields, and only the second field.
    allocated_unsound_16: "verify_units/allocated_unsound_16" => "split_local" => "Allocated",
    allocated_unsound_16_second: "verify_units/allocated_unsound_16" => "split_local_second" => "Allocated",
    allocated_unsound_16_after_call: "verify_units/allocated_unsound_16" => "split_local_after_call" => "Allocated",
}

// A slice pointer with the start of one in-bounds result and the length of
// another. `--trait-impl-limit 64` covers the impls whose `Output` is `[T]`.
#[test]
fn allocated_unsound_12() {
    let output = run_with_args(
        "verify_units/allocated_unsound_12",
        &["verify", "--mode", "targeted", "--trait-impl-limit", "64"],
    );
    let block = extract_block_after(&output, "function: unsound_mixed_span");
    assert_property_failed(block, "Allocated", "unsound_mixed_span");
    assert!(
        block.contains("result: UNSOUND") || block.contains("result: UNKNOWN"),
        "Expected the mixed span to remain unproved\n{block}"
    );
    assert_function_result(&output, "sound_same_span", "SOUND");
}

#[test]
fn allocated_unsound_07() {
    let output = run_with_args("verify_units/allocated_unsound_07", CMD_VERIFY_TARGETED);
    assert_unproved_exclusive(&output, "unsound_vec_reallocates_old_pointer", &["Allocated"]);
    assert!(output.matches("path [").count() >= 6, "{output}");
}

// NonNull
// Chained contract propagation through a named contract: the middle caller and
// the outer caller share one fixture, verified once.
sound_tests_multi! {
    nonnull_sound_01: "verify_units/nonnull_sound_01" => [
        "caller_with_contract",
        "sound_chained_propagation",
    ],
}

sound_tests! {
    nonnull_sound_02: "verify_units/nonnull_sound_02" => "sound_slice_as_ptr_branch",
    nonnull_sound_03: "verify_units/nonnull_sound_03" => "sound_intra_helper_from_ref",
    nonnull_sound_04: "verify_units/nonnull_sound_04" => "sound_scc_unrelated_state",
    nonnull_sound_05: "verify_units/nonnull_sound_05" => "sound_raw_arg_guarded",
    nonnull_sound_06: "verify_units/nonnull_sound_06" => "sound_nonnull_wrapper_from_ref",
    nonnull_sound_07: "verify_units/nonnull_sound_07" => "sound_ref_cast_copy_chain",
    nonnull_sound_08: "verify_units/nonnull_sound_08" => "sound_nonnull_identity_result",
    nonnull_sound_09: "verify_units/nonnull_sound_09" => "sound_no_std_nonnull_round_trip",
}

unsound_tests! {
    nonnull_unsound_01: "verify_units/nonnull_unsound_01" => "unsound_explicit_null_constant" => "NonNull",
    nonnull_unsound_02: "verify_units/nonnull_unsound_02" => "unsound_raw_pointer_argument" => "NonNull",
    nonnull_unsound_03: "verify_units/nonnull_unsound_03" => "unsound_branch_selects_null" => "NonNull",
    nonnull_unsound_04: "verify_units/nonnull_unsound_04" => "unsound_scc_overwrites_with_null" => "NonNull",
    nonnull_unsound_05: "verify_units/nonnull_unsound_05" => "unsound_unrelated_guard" => "NonNull",
    nonnull_unsound_06: "verify_units/nonnull_unsound_06" => "unsound_nonnull_wrapper_from_null" => "NonNull",
}

#[test]
fn nonnull_unsound_07() {
    let output = run_with_args("verify_units/nonnull_unsound_07", CMD_VERIFY_TARGETED);
    assert_unproved(&output, "unsound_nullable_identity_result", "NonNull");
}

// ValidPtr
sound_tests! {
    validptr_sound_01: "verify_units/validptr_sound_01" => "sound_zst_dangling_valid_for_any_len",
    validptr_sound_02: "verify_units/validptr_sound_02" => "sound_stack_array_full_range",
    validptr_sound_03: "verify_units/validptr_sound_03" => "sound_slice_suffix_guarded",
    validptr_sound_04: "verify_units/validptr_sound_04" => "sound_scc_each_slice_element",
    validptr_sound_05: "verify_units/validptr_sound_05" => "sound_signed_suffix_guarded",
    validptr_sound_06: "verify_units/validptr_sound_06" => "sound_signed_division_selects_in_bounds_read",
    validptr_sound_08: "verify_units/validptr_sound_08" => "sound_array_chunks",
    validptr_sound_09_halves: "verify_units/validptr_sound_09" => "sound_halves_after_constant_division",
    validptr_sound_09_inline_const: "verify_units/validptr_sound_09" => "sound_inline_const_divisor",
}

#[test]
fn validptr_sound_07() {
    let output = run_with_args("verify_units/validptr_sound_07", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "sound_unsigned_not_selects_in_bounds_read", "SOUND");
}

unsound_tests! {
    validptr_unsound_01: "verify_units/validptr_unsound_01" => "unsound_non_zst_dangling_not_allocated" => "ValidPtr",
    validptr_unsound_02: "verify_units/validptr_unsound_02" => "unsound_one_past_requires_one_element" => "ValidPtr",
    validptr_unsound_03: "verify_units/validptr_unsound_03" => "unsound_stack_array_len_too_large" => "ValidPtr",
    validptr_unsound_04: "verify_units/validptr_unsound_04" => "unsound_scc_branch_uses_one_past" => "ValidPtr",
    validptr_unsound_05: "verify_units/validptr_unsound_05" => "unsound_signed_suffix_missing_lower_bound" => "ValidPtr",
}

// A division by a constant must not hide the path after its zero check.
unsound_tests_multi! {
    validptr_unsound_12: "verify_units/validptr_unsound_12" => [
        "unsound_halves_after_constant_division" => "ValidPtr",
        "unsound_remainder_by_constant" => "ValidPtr",
        "unsound_inline_const_divisor" => "ValidPtr",
        "unsound_early_return_before_division" => "ValidPtr",
    ],
}

// Regression for #337: narrowing 256u16 to u8 must keep the zero branch reachable.
#[test]
fn validptr_unsound_06() {
    let output = run_with_args("verify_units/validptr_unsound_06", CMD_VERIFY_TARGETED);
    assert_unproved(&output, "unsound_narrow_cast_selects_out_of_bounds_read", "ValidPtr");
}

unsound_weak_tests! {
    validptr_unsound_07: "verify_units/validptr_unsound_07" => "unsound_vec_one_past_read" => "ValidPtr",
}

#[test]
fn validptr_unsound_08() {
    let output = run_with_args("verify_units/validptr_unsound_08", CMD_VERIFY_TARGETED);
    assert_unproved(&output, "unsound_signed_division_selects_out_of_bounds_read", "ValidPtr");
}

#[test]
fn validptr_unsound_09() {
    let output = run_with_args("verify_units/validptr_unsound_09", CMD_VERIFY_TARGETED);
    assert_unproved(&output, "unsound_unsigned_not_selects_out_of_bounds_read", "ValidPtr");
}

#[test]
#[ignore = "TODO: an unresolved callback preserves a stale pointer value"]
fn validptr_unsound_10() {
    let output = run_with_args("verify_units/validptr_unsound_10", CMD_VERIFY_TARGETED);
    assert_unproved(&output, "unsound_callback_write_invalidates_pointer", "ValidPtr");
}

// Deref
#[test]
fn deref_sound_cases() {
    let output = run_with_args("verify_units/deref_sound_01", CMD_VERIFY_TARGETED);
    assert_contain(&output, "function: sound_deref_slice_prefix");
    assert_contain(&output, "Deref | Proved");
    assert_contain(&output, "result: SOUND");
}

unsound_tests! {
    deref_unsound_01: "verify_units/deref_unsound_01" => "unsound_deref_one_past" => "Deref",
}

// InBound
sound_tests! {
    inbound_sound_01: "verify_units/inbound_sound_01" => "sound_ptr_add_guarded",
    inbound_sound_02: "verify_units/inbound_sound_02" => "sound_from_raw_parts_prefix_two",
    inbound_sound_03: "verify_units/inbound_sound_03" => "sound_get_unchecked_generic",
    inbound_sound_04: "verify_units/inbound_sound_04" => "sound_copy_nonoverlapping_one",
    inbound_sound_05: "verify_units/inbound_sound_05" => "sound_intra_slice_add_guarded",
    inbound_sound_06: "verify_units/inbound_sound_06" => "sound_scc_loop_index_guard",
    inbound_std_sound_01: "verify_units/inbound_std_sound_01" => "sound_std_get_unchecked",
    inbound_std_sound_02: "verify_units/inbound_std_sound_02" => "sound_std_copy_nonoverlapping",
    inbound_sound_07: "verify_units/inbound_sound_07"  => "sound_scalar_index_guard",
    inbound_sound_08: "verify_units/inbound_sound_08"  => "sound_range_index_guard",
    inbound_sound_09: "verify_units/inbound_sound_09"  => "sound_std_get_unchecked_sliceindex",
    inbound_sound_10: "verify_units/inbound_sound_10" => "sound_std_range_get_unchecked",
    inbound_sound_11: "verify_units/inbound_sound_11" => "sound_vec_from_raw_parts_inbound",
    // `index - 1` is in bounds when `index >= 1` and `InBound(data, index)`
    // records the numeric `index < len` bound.
    inbound_sound_12: "verify_units/inbound_derived_index_01" => "derived_index_minus_one",
}

sound_tests_multi! {
    inbound_sound_13: "verify_units/inbound_sound_13" => [
        "sound_pushed_vec_one_past_capacity",
        "sound_reserved_vec_one_past_capacity",
        "sound_pushed_zst_vec_one_past_capacity"
    ],
    inbound_sound_zst: "verify_units/inbound_sound_zst" => [
        "sound_zst_slice_len",
        "sound_zst_index_in_bounds",
    ],
    // Raw slice pointer indexing, and index arrays such as the ones of
    // `get_disjoint_unchecked_mut`, with every index type it takes.
    inbound_sound_14: "verify_units/inbound_sound_14" => [
        "sound_raw_slice_at",
        "sound_index_array_elements",
        "sound_range_array_clone",
        "sound_disjoint_indices",
        "sound_raw_slice_range",
        "sound_disjoint_ranges",
        "sound_inclusive_range_array",
        "sound_copy_range_array",
        "sound_copy_inclusive_range_array",
    ],
    // `assume_init` keeps the elements written into a `MaybeUninit` array.
    inbound_sound_15: "verify_units/inbound_sound_15" => [
        "sound_written_pointer_array",
        "sound_pointer_array_cast_in_callee",
    ],
    // A subslice has its own length, also after a reborrow in a generic callee.
    inbound_sound_16: "verify_units/inbound_sound_16" => [
        "sound_first_of_subslice",
        "sound_checked_subslice",
    ],
}

unsound_tests! {
    inbound_unsound_01: "verify_units/inbound_unsound_01" => "unsound_ptr_add_without_guard" => "InBound",
    inbound_unsound_02: "verify_units/inbound_unsound_02" => "unsound_from_raw_parts_two_only_nonempty" => "InBound",
    inbound_unsound_03: "verify_units/inbound_unsound_03" => "unsound_get_unchecked_wrong_guard" => "InBound",
    inbound_unsound_04: "verify_units/inbound_unsound_04" => "unsound_copy_nonoverlapping_dst_unguarded" => "InBound",
    inbound_unsound_05: "verify_units/inbound_unsound_05" => "unsound_branch_selects_unguarded_index" => "InBound",
    inbound_unsound_06: "verify_units/inbound_unsound_06" => "unsound_scc_off_by_one" => "InBound",
    inbound_unsound_07: "verify_units/inbound_unsound_07" => "unsound_len_guard_off_by_one" => "InBound",
    inbound_unsound_08: "verify_units/inbound_unsound_08" => "unsound_inclusive_range_off_by_one" => "InBound",
    inbound_unsound_09: "verify_units/inbound_unsound_09" => "unsound_ptr_add_off_by_one" => "InBound",
    inbound_std_unsound_01: "verify_units/inbound_std_unsound_01" => "unsound_std_get_unchecked_wrong_guard" => "InBound",
    inbound_unsound_10: "verify_units/inbound_unsound_10" => "unsound_scalar_index_wrong_guard" => "InBound",
    inbound_unsound_11: "verify_units/inbound_unsound_11" => "unsound_range_index_missing_end_guard" => "InBound",
    inbound_unsound_12: "verify_units/inbound_unsound_12" => "unsound_std_range_missing_end_guard" => "InBound",
    inbound_unsound_inverted_range: "verify_units/inbound_unsound_12" => "unsound_std_range_inverted" => "InBound",
}

#[test]
#[ignore = "TODO: path-limit truncation currently reports Proved instead of Unknown"]
fn inbound_unsound_13() {
    let output = run_with_args("verify_units/inbound_unsound_13", CMD_VERIFY_TARGETED);
    assert_unproved_exclusive(&output, "unsound_index_past_path_limit", &["InBound"]);
}

unsound_weak_tests! {
    inbound_std_unsound_02: "verify_units/inbound_std_unsound_02" => "unsound_std_copy_nonoverlapping_dst_unguarded" => "ValidPtr",
}

#[test]
fn inbound_unsound_14() {
    let output = run_with_args("verify_units/inbound_unsound_14", CMD_VERIFY_TARGETED);
    for function in [
        "unsound_pushed_vec_far_add",
        "unsound_reserved_vec_far_add",
        "unsound_pushed_vec_past_capacity",
    ] {
        assert_contain(&output, &format!("function: {function}"));
        let block = extract_block_after(&output, &format!("function: {function}"));
        assert_property_failed(block, "InBound", function);
        assert!(
            block.contains("result: UNSOUND") || block.contains("result: UNKNOWN"),
            "Expected the out-of-bounds offset to remain unproved\n{block}"
        );
    }
}

unsound_tests_multi! {
    inbound_unsound_15: "verify_units/inbound_unsound_15" => [
        "unsound_index_into_shorter_view" => "InBound",
        "unsound_range_into_shorter_view" => "InBound",
    ],
    // `get_unchecked(_mut)` on a raw slice pointer checks its index.
    inbound_unsound_17: "verify_units/inbound_unsound_17" => [
        "unsound_raw_slice_next" => "InBound",
        "unsound_const_raw_slice_next" => "InBound",
        "unsound_disjoint_next" => "InBound",
        "unsound_first_with_empty_ranges" => "InBound",
        "unsound_raw_slice_range_longer" => "InBound",
        "unsound_inclusive_start_past_end" => "InBound",
    ],
    inbound_unsound_18: "verify_units/inbound_unsound_18" => [
        "unsound_written_pointer_array" => "InBound",
        "unsound_pointer_array_cast_in_callee" => "InBound",
    ],
    inbound_unsound_19: "verify_units/inbound_unsound_19" => [
        "unsound_first_of_subslice" => "InBound",
    ],
}

// The InBound check at `&*` of a slice pointer must cover the slice length,
// not only the first element. Reuses the mixed-span fixture of #339.
#[test]
fn inbound_unsound_16() {
    let output = run_with_args(
        "verify_units/allocated_unsound_12",
        &["verify", "--mode", "targeted", "--trait-impl-limit", "64"],
    );
    let block = extract_block_after(&output, "function: unsound_mixed_span");
    assert_property_failed(block, "InBound", "unsound_mixed_span");
    assert_function_result(&output, "sound_same_span", "SOUND");
}

// Init
sound_tests! {
    init_std_sound_01: "verify_units/init_std_sound_01" => "sound_assume_init_read_after_write",
    init_std_sound_02: "verify_units/init_std_sound_02" => "sound_assume_init_after_write",
    init_std_sound_03: "verify_units/init_std_sound_03" => "sound_branch_local_init",
    init_std_sound_04: "verify_units/init_std_sound_04" => "sound_intra_helper_initializes",
    init_std_sound_05: "verify_units/init_std_sound_05" => "sound_loop_initializes_slice",
    init_std_sound_06: "verify_units/init_std_sound_06" => "sound_len_bound_loop_initializes_slice",
}

sound_tests_multi! {
    init_ctx_sound_01: "verify_units/init_ctx_sound_01" => [
        "sound_context_sensitive_conditional_init",
        "maybe_init_slot",
    ],
    init_std_sound_08: "verify_units/init_std_sound_08" => [
        "sound_write_uninit_into_maybe_uninit_slice",
        "sound_write_init_maybe_uninit_into_slice",
        "sound_write_uninit_into_maybe_uninit_field",
    ],
}

#[test]
fn init_std_sound_07() {
    let output = run_with_args("verify_units/init_std_sound_07", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "sound_raw_odd_three", "SOUND");
}

unsound_tests! {
    init_std_unsound_01: "verify_units/init_std_unsound_01" => "unsound_assume_init_read_without_write" => "Init",
    init_std_unsound_02: "verify_units/init_std_unsound_02" => "unsound_assume_init_without_write" => "Init",
    init_std_unsound_03: "verify_units/init_std_unsound_03" => "unsound_conditional_write_then_assume" => "Init",
    init_std_unsound_04: "verify_units/init_std_unsound_04" => "unsound_write_different_slot" => "Init",
    init_std_unsound_05: "verify_units/init_std_unsound_05" => "unsound_intra_helper_maybe_initializes" => "Init",
    init_std_unsound_06: "verify_units/init_std_unsound_06" => "unsound_from_raw_parts_uninitialized" => "Init",
    init_std_unsound_08: "verify_units/init_std_unsound_08" => "unsound_len_bound_loop_skips_even_indices" => "Init",
    init_std_unsound_09: "verify_units/init_std_unsound_09" => "unsound_write_past_path_limit" => "Init",
}

unsound_tests_multi! {
    init_std_unsound_19: "verify_units/init_std_unsound_19" => [
        "unsound_write_uninit_into_slice" => "Init",
        "unsound_assign_uninit_into_slice" => "Init",
    ],
    init_std_unsound_20: "verify_units/init_std_unsound_20" => [
        "unsound_uninit_array_chunks" => "Init",
    ],
}

// Regression for #335: aggregate validity does not initialize every byte.
#[test]
fn init_std_unsound_11() {
    let output = run_with_args("verify_units/init_std_unsound_11", CMD_VERIFY_TARGETED);
    assert_unproved(&output, "unsound_initialized_prefix_with_one_byte_hole", "Init");
    assert_unproved(&output, "unsound_nested_initialized_prefix_with_one_byte_hole", "Init");
    assert_function_result(&output, "sound_initialized_prefix_before_hole", "SOUND");
    assert_function_result(&output, "sound_fully_initialized_large_array", "SOUND");
}

#[test]
fn init_ctx_cases() {
    let output = run_with_args("verify_units/init_ctx_unsound_01", CMD_VERIFY_TARGETED);
    assert_result_counts(&output, [2, 3, 0]);
    assert_contain(&output, "Init | Failed");
}

// Pin Init while allowing other properties to fail at the same checkpoint.
unsound_weak_tests! {
    init_std_unsound_07: "verify_units/init_std_unsound_07" => "unsound_from_raw_parts_wrong_element_type" => "Init",
    init_std_unsound_10: "verify_units/init_std_unsound_10" => "unsound_partial_write_then_read_two" => "Init",
    init_std_unsound_12: "verify_units/init_std_unsound_12" => "unsound_raw_write_leaves_second_element_uninitialized" => "Init",
    init_std_unsound_13: "verify_units/init_std_unsound_13" => "unsound_symbolic_write_leaves_other_element_uninitialized" => "Init",
    init_std_unsound_15: "verify_units/init_std_unsound_15" => "unsound_raw_even_two" => "Init",
    init_std_unsound_16: "verify_units/init_std_unsound_16" => "unsound_projected_even_zero" => "Init",
}

#[test]
fn init_std_unsound_14() {
    let output = run_with_args("verify_units/init_std_unsound_14", CMD_VERIFY_TARGETED);
    assert_unproved(&output, "unsound_raw_even_zero", "Init");
}

#[test]
fn init_std_unsound_17() {
    let output = run_with_args("verify_units/init_std_unsound_17", CMD_VERIFY_TARGETED);
    assert_unproved(&output, "unsound_symbolic_odd_even_zero", "Init");
}

#[test]
fn init_std_unsound_18() {
    let output = run_with_args("verify_units/init_std_unsound_18", CMD_VERIFY_TARGETED);
    assert_unproved(&output, "unsound_loop_odd_even_zero", "Init");
}

// ValidNum
sound_tests! {
    validnum_sound_01: "verify_units/validnum_sound_01" => "sound_guarded_less_than",
    validnum_sound_02: "verify_units/validnum_sound_02" => "sound_guarded_nonzero",
    validnum_sound_03: "verify_units/validnum_sound_03" => "sound_constant_sum_below_cap",
    validnum_sound_05: "verify_units/validnum_sound_05" => "sound_scc_validnum_index_guard",
    validnum_sound_06: "verify_units/validnum_sound_06" => "sound_guarded_variable_sum",
    validnum_sound_07: "verify_units/validnum_sound_07" => "sound_interval_guard",
    validnum_sound_08: "verify_units/validnum_sound_08" => "sound_trait_bound_align_order",
    validnum_std_sound_01: "verify_units/validnum_std_sound_01" => "sound_std_from_raw_parts_validnum",
    validnum_std_sound_02: "verify_units/validnum_std_sound_02" => "sound_std_copy_nonoverlapping_validnum",
    nonzero_type_invariant: "verify_units/nonzero_type_invariant" => "sound_nonzero_type_invariant",
    validnum_ifelse_sound_01: "verify_units/validnum_ifelse_sound_01" => "sound_zst_ifelse",
}

unsound_tests! {
    validnum_unsound_01: "verify_units/validnum_unsound_01" => "unsound_missing_less_than_guard" => "ValidNum",
    validnum_unsound_02: "verify_units/validnum_unsound_02" => "unsound_missing_nonzero_guard" => "ValidNum",
    validnum_unsound_03: "verify_units/validnum_unsound_03" => "unsound_partial_sum_guard" => "ValidNum",
    validnum_unsound_04: "verify_units/validnum_unsound_04" => "unsound_trait_bound_missing_size_limit" => "ValidNum",
    validnum_unsound_07: "verify_units/validnum_unsound_07" => "unsound_trait_bound_size_limit" => "ValidNum",
    validnum_unsound_05: "verify_units/validnum_unsound_05" => "unsound_interval_inclusive_guard" => "ValidNum",
    validnum_ifelse_unsound_01: "verify_units/validnum_ifelse_unsound_01" => "unsound_sized_ifelse" => "ValidNum",
}

#[test]
fn validnum_invalid_divisor_unknown() {
    let output = run_with_args("verify_units/validnum_unsound_07", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "invalid_division_unknown", "UNKNOWN");
    assert_function_result(&output, "invalid_remainder_unknown", "UNKNOWN");
}

// Element sizes and slice lengths in contracts (#363).
sound_tests_multi! {
    validnum_sound_09: "verify_units/validnum_sound_09" => [
        "sound_u8_len_plus_one",
        "sound_sized_generic_len_plus_one",
        "sound_raw_slice_len",
        "sound_field_raw_slice_len",
    ],
}

unsound_tests_multi! {
    validnum_unsound_06: "verify_units/validnum_unsound_06" => [
        "unsound_generic_len_plus_one" => "ValidNum",
        "unsound_zst_len_plus_one" => "ValidNum",
        "unsound_bounded_len_times_4" => "ValidNum",
    ],
}

// Unchecked integer intrinsics that rustc lowers to MIR binary operations.
sound_tests_multi! {
    validnum_sound_10: "verify_units/validnum_sound_10" => [
        "split",
        "sub_signed",
        "shl_in_range",
        "shr_in_range",
    ],
}

unsound_tests_multi! {
    validnum_unsound_08: "verify_units/validnum_unsound_08" => [
        "sub_unbounded" => "ValidNum",
        "add_unbounded" => "ValidNum",
        "mul_unbounded" => "ValidNum",
        "sub_signed_unbounded" => "ValidNum",
        "shl_unbounded" => "ValidNum",
        "shr_unbounded" => "ValidNum",
    ],
}

#[test]
fn call_summary_cases() {
    let output = run_with_args("verify_units/call_summary_unsound", CMD_VERIFY_TARGETED);
    assert_result_counts(&output, [2, 11, 0]);
}

// ValidNum Manual
unsound_weak_tests! {
    validnum_std_unsound_01: "verify_units/validnum_std_unsound_01" => "unsound_std_from_raw_parts_validnum_overflow" => "ValidNum",
    validnum_std_unsound_02: "verify_units/validnum_std_unsound_02" => "unsound_std_copy_nonoverlapping_validnum" => "ValidNum",
}

// Typed Cases
#[test]
fn typed_cases() {
    let output = run_with_args("verify_units/typed_cases", CMD_VERIFY_TARGETED);
    assert_result_counts(&output, [9, 8, 0]);
    assert_function_result(&output, "sound_maybeuninit_new_as_ptr", "SOUND");
    assert_function_result(&output, "unsound_uninit_memory_as_u32", "UNSOUND");
    assert_contain(&output, "Typed | Failed");
}

// Alive
#[test]
fn alive_sound_01() {
    let output = run_with_args("verify_units/alive_sound_01", CMD_VERIFY_TARGETED);
    assert_contain(&output, "function: SliceHost::<'a, T>::get");
    assert_contain(&output, "Alive | Proved");
}

#[test]
fn alive_sound_02() {
    let output = run_with_args("verify_units/alive_sound_02", CMD_VERIFY_TARGETED);
    assert_contain(&output, "function: MutSliceHost::<'a, T>::get_mut");
    assert_contain(&output, "Alive | Proved");
}

#[test]
fn alive_sound_03() {
    let output = run_with_args("verify_units/alive_sound_03", CMD_VERIFY_TARGETED);
    assert_contain(&output, "function: slice_from_host");
    assert_contain(&output, "Alive | Proved");
}

// A caller holding `Alive(ptr, 'a)` that calls a callee requiring
// `Alive(ptr, 'b)` with `'a: 'b` is a lifetime narrowing: the longer `'a`
// assumption covers the shorter `'b` demand, so `Alive` is proved.
#[test]
fn alive_sound_04() {
    let output = run_with_args("verify_units/alive_sound_04", CMD_VERIFY_TARGETED);
    assert_contain(&output, "function: narrow");
    assert_contain(&output, "Alive | Proved");
}

unsound_weak_tests! {
    alive_unsound_01: "verify_units/alive_unsound_01" => "DangerousAliaser::<'a, T>::get_mut" => "Alive",
    alive_unsound_02: "verify_units/alive_unsound_02" => "slice_tied_to_unrelated_host" => "ValidNum",
    alive_unsound_03: "verify_units/alive_unsound_03" => "static_slice_from_local_vec" => "Alive",
}

// A safe method exposing a raw-pointer field without an `Alive` invariant:
// `Alive(h.ptr)` (and the `Alias`/`ValidPtr`/`Align` parts that also lack
// invariants) cannot be proved.
unsound_weak_tests! {
    alive_unsound_04: "verify_units/alive_unsound_04" => "use_after_free" => "Alive",
}

// A caller with `Alive(ptr, 'a)` calling a callee that requires
// `Alive(ptr, 'static)` is a lifetime widening — the returned reference claims
// a longer region than the source guarantees. `Alive` fails with no
// use-after-free (the memory is never freed).
unsound_weak_tests! {
    alive_unsound_05: "verify_units/alive_unsound_05" => "widen" => "Alive",
    alive_unsound_06: "verify_units/alive_unsound_06" => "widen" => "Alive",
}

#[test]
fn alive_unsound_07() {
    let output = run_with_args("verify_units/alive_unsound_07", CMD_VERIFY_TARGETED);
    let name = "Slot::<'a>::replace_unbounded";
    assert_contain(
        extract_block_after(&output, &format!("function: {name}")),
        "Alive | Failed",
    );
    assert_function_result(&output, name, "UNSOUND");
}

// A returned reference must still be live when the function returns.
sound_tests_multi! {
    alive_sound_05: "verify_units/alive_sound_05" => [
        "sound_ref_to_param",
        "sound_ref_to_constant",
        "sound_local_ref_not_returned",
    ],
    // Each element of a returned array is checked.
    alive_sound_06: "verify_units/alive_sound_06" => [
        "sound_refs_in_array",
        "sound_written_refs",
        "sound_slices_in_array",
    ],
    // A reference that the function received is valid by its type.
    alive_sound_07: "verify_units/alive_sound_07" => [
        "sound_received_slices",
        "sound_received_element",
        "sound_received_vec_element",
    ],
    // Each reference in a returned enum or struct is checked.
    alive_sound_08: "verify_units/alive_sound_08" => [
        "sound_first_chunk_mut",
        "sound_first_or_len",
        "sound_option_param",
        "sound_option_from_get",
        "sound_split_view",
        "sound_received_slices",
        "sound_ends",
    ],
}

unsound_tests_multi! {
    alive_unsound_08: "verify_units/alive_unsound_08" => [
        "unsound_ref_to_local" => "Alive",
        "unsound_shared_ref_to_local" => "Alive",
        "unsound_ref_to_local_in_tuple" => "Alive",
    ],
    alive_unsound_09: "verify_units/alive_unsound_09" => [
        "unsound_refs_to_local_in_array" => "Alive",
        "unsound_written_refs_to_local" => "Alive",
    ],
    alive_unsound_11: "verify_units/alive_unsound_11" => [
        "unsound_first_chunk_of_local" => "Alive",
        "unsound_split_first_of_local" => "Alive",
        "unsound_err_of_local" => "Alive",
        "unsound_view_of_local" => "Alive",
        "unsound_ends_of_local" => "Alive",
    ],
}

// A slice in a returned array has the `[T]` invariants of a returned slice.
unsound_weak_tests! {
    alive_unsound_09_slices: "verify_units/alive_unsound_09" => "unsound_slices_of_local_in_array" => "Allocated",
}

// A reference that the VM loses track of is not taken for a received one.
#[test]
fn alive_unsound_10() {
    let output = run_with_args("verify_units/alive_unsound_10", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "unsound_selected_ref", "UNKNOWN");
    assert_function_result(&output, "unsound_stored_ref", "UNKNOWN");
}

// Alias
sound_tests! {
    alias_sound_01: "verify_units/alias_sound_01" => "sound_shared_slice_no_raw_mutation",
    alias_sound_02: "verify_units/alias_sound_02" => "sound_raw_use_after_slice_scope",
    alias_sound_03: "verify_units/alias_sound_03" => "sound_box_from_raw_consumes_pointer",
    alias_sound_04: "verify_units/alias_sound_04" => "sound_struct_slice_only",
    alias_sound_05: "verify_units/alias_sound_05" => "sound_helper_shared_slice",
    alias_sound_06: "verify_units/alias_sound_06" => "sound_cstr_from_ptr_read_only",
    alias_sound_07: "verify_units/alias_sound_07" => "PrivateSlot::<'a>::as_slice_mut",
    alias_sound_08: "verify_units/alias_sound_08" => "ReadOnlySlot::<'a>::as_slice",
    alias_sound_09: "verify_units/alias_sound_09" => "sound_box_from_raw_then_into_raw",
    alias_sound_10: "verify_units/alias_sound_10" => "sound_cstring_from_raw_no_reuse",
    alias_sound_11: "verify_units/alias_sound_11" => "sound_copy_nonoverlapping_disjoint",
    alias_sound_12: "verify_units/alias_sound_12" => "sound_vec_reserve_before_raw_slice",
    alias_sound_13: "verify_units/alias_sound_13" => "as_bytes_mut_sound",
    alias_sound_14: "verify_units/alias_sound_14" => "as_bytes_sound",
    alias_sound_15: "verify_units/alias_sound_15" => "sound_split_shared_dead_then_mut",
    alias_sound_16: "verify_units/alias_sound_16" => "sound_two_independent_fields",
    // `split_at_mut_unchecked` keeps two disjoint `&mut` views live; zero-sized
    // elements never overlap; a view derived from `s` does not conflict with
    // `s` itself.
    alias_sound_17_split: "verify_units/alias_sound_17" => "sound_split_mut_disjoint",
    alias_sound_17_split_reversed: "verify_units/alias_sound_17" => "sound_split_mut_disjoint_reversed",
    alias_sound_17_zst_overlap: "verify_units/alias_sound_17" => "sound_split_mut_zst_overlap",
    alias_sound_17_view_then_parent: "verify_units/alias_sound_17" => "sound_mut_view_then_parent",
    alias_sound_23_mut_write: "verify_units/alias_unsound_23" => "sound_write_through_mut",
    alias_sound_23_unsafe_cell_write: "verify_units/alias_unsound_23" => "sound_write_through_unsafe_cell",
    alias_sound_23_cell_write: "verify_units/alias_unsound_23" => "sound_write_through_cell",
    alias_sound_23_zst_write: "verify_units/alias_unsound_23" => "sound_zero_sized_write_through_shared",
    alias_sound_23_zero_count_copy: "verify_units/alias_unsound_23" => "sound_zero_count_copy_through_shared",
    alias_sound_23_swap_mut_slices: "verify_units/alias_unsound_23" => "sound_swap_two_mut_slices",
    alias_sound_23_cell_slice_mut_view: "verify_units/alias_unsound_23" => "sound_mut_view_through_cell_slice",
    alias_sound_23_zst_mut_view: "verify_units/alias_unsound_23" => "sound_zero_sized_mut_view_through_shared",
    // A shared view re-borrowed from `x: &'a str` and returned as `&'a str`
    // keeps the same region, so the escape is lifetime-safe.
    lifetime_escape_sound_01: "verify_units/lifetime_escape_sound_01" => "return_longer",
    // The same for a `&mut` view re-borrowed from `s: &'a mut [T]`.
    lifetime_escape_sound_02: "verify_units/lifetime_escape_sound_02" => "same_region_mut",
    // Views returned in a tuple: each field keeps the region of its source.
    lifetime_escape_sound_03: "verify_units/lifetime_escape_sound_03" => "split_bounded",
    lifetime_escape_sound_03_two_sources: "verify_units/lifetime_escape_sound_03" => "two_sources",
    // A view re-borrowed from a local sub-slice keeps its parameter's region.
    lifetime_escape_sound_04: "verify_units/lifetime_escape_sound_04" => "subslice_bounded",
    lifetime_escape_sound_04_mut: "verify_units/lifetime_escape_sound_04" => "subslice_mut_bounded",
    // Views returned in `Some`, also in a tuple inside it, and a view in an
    // element that is not returned.
    lifetime_escape_sound_06: "verify_units/lifetime_escape_sound_06" => "first_chunk_bounded",
    lifetime_escape_sound_06_tuple: "verify_units/lifetime_escape_sound_06" => "split_first_bounded",
    lifetime_escape_sound_06_other: "verify_units/lifetime_escape_sound_06" => "returns_the_other_element",
}

#[test]
fn alias_sound_22() {
    let output = run_with_args("verify_units/alias_sound_22", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "reborrow_nonnull", "SOUND");
    let block = extract_block_after(&output, "function: reborrow_nonnull");
    assert_eq!(block.matches("unsafe checkpoint: ").count(), 1);
    assert_contain(block, "[hazard] Ptr2Ref | Proved");
}

#[test]
fn lifetime_escape_sound_05() {
    let output = run_with_args("verify_units/lifetime_escape_sound_05", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "choose_slice", "SOUND");
    let block = extract_block_after(&output, "function: choose_slice");
    assert_eq!(block.matches("unsafe checkpoint: ").count(), 1);
    assert_contain(block, "Alive | Proved");
    assert_contain(block, "[hazard] Alias | Proved");
}

// CString's unknown extent no longer proves the later raw write's bounds.
// Keep the ownership/aliasing violation as this fixture's primary signal.
unsound_weak_tests! {
    alias_unsound_09: "verify_units/alias_unsound_09" => "unsound_cstring_from_raw_then_raw_write" => "Alias",
}

unsound_hazard_tests! {
    alias_unsound_03: "verify_units/alias_unsound_03" => "unsound_vec_push_while_raw_slice_live" => "Alias",
    alias_unsound_04: "verify_units/alias_unsound_04" => "unsound_box_from_raw_then_raw_write" => "Alias",
    alias_unsound_10: "verify_units/alias_unsound_10" => "unsound_cstr_from_ptr_then_raw_mutation" => "Alias",
    alias_unsound_15: "verify_units/alias_unsound_15" => "unsound_vec_from_raw_parts_then_raw_write" => "Alias",
    alias_unsound_16: "verify_units/alias_unsound_16" => "unsound_vec_reserve_while_raw_slice_live" => "Alias",
    alias_unsound_18: "verify_units/alias_unsound_18" => "as_bytes_mut_unsound" => "Alias",
    alias_unsound_19: "verify_units/alias_unsound_19" => "as_bytes_mut_ptr_missing_alias" => "Alias",
    alias_unsound_23: "verify_units/alias_unsound_23" => "unsound_const_slice_then_cast_write" => "Alias",
    alias_unsound_23_shared_swap: "verify_units/alias_unsound_23" => "unsound_swap_through_shared" => "WriteAccess",
    alias_unsound_23_shared_write: "verify_units/alias_unsound_23" => "unsound_write_through_shared" => "WriteAccess",
    alias_unsound_23_shared_direct_write: "verify_units/alias_unsound_23" => "unsound_direct_write_through_shared" => "WriteAccess",
    alias_unsound_23_local_shared_write: "verify_units/alias_unsound_23" => "unsound_local_shared_write" => "WriteAccess",
    alias_unsound_23_nonzero_copy: "verify_units/alias_unsound_23" => "unsound_nonzero_copy_through_shared" => "WriteAccess",
    alias_unsound_23_shared_mut_view: "verify_units/alias_unsound_23" => "unsound_mut_view_through_shared_borrow" => "WriteAccess",
    alias_unsound_29: "verify_units/alias_unsound_29" => "unsound_split_shared_then_mut" => "Alias",
    // Re-borrowing `y: &'b str` and returning it as `&'a str` (`'a: 'b`)
    // claims a region longer than the source's: the returned region outlives
    // the source reference's region, so the escape is a lifetime violation.
    lifetime_escape_unsound_01: "verify_units/lifetime_escape_unsound_01" => "return_shorter_as_longer" => "Alias",
    // The same escape when the raw pointer is the return value of a call.
    lifetime_escape_unsound_02: "verify_units/lifetime_escape_unsound_02" => "extend_via_call" => "Alias",
    // The same escapes for a `&mut` view: through a raw-pointer deref, and
    // through `from_raw_parts_mut`.
    lifetime_escape_unsound_03: "verify_units/lifetime_escape_unsound_03" => "extend_mut_via_call" => "Alias",
    lifetime_escape_unsound_04: "verify_units/lifetime_escape_unsound_04" => "extend_mut_view" => "Alias",
    // The same escape when the views are returned in a tuple, as in
    // `split_at_unchecked`: both fields, and only the second field.
    lifetime_escape_unsound_05: "verify_units/lifetime_escape_unsound_05" => "split_unbounded" => "Alias",
    lifetime_escape_unsound_05_second: "verify_units/lifetime_escape_unsound_05" => "split_second_unbounded" => "Alias",
    // The same escape when the view is re-borrowed from a local sub-slice
    // (`rest`) of the parameter, as in `align_to`.
    lifetime_escape_unsound_06: "verify_units/lifetime_escape_unsound_06" => "subslice_unbounded" => "Alias",
    lifetime_escape_unsound_06_mut: "verify_units/lifetime_escape_unsound_06" => "subslice_mut_unbounded" => "Alias",
    // The same escape when the view is returned in `Some`, as in
    // `first_chunk`, also in a tuple inside it.
    lifetime_escape_unsound_07: "verify_units/lifetime_escape_unsound_07" => "first_chunk_unbounded" => "Alias",
    lifetime_escape_unsound_07_tuple: "verify_units/lifetime_escape_unsound_07" => "split_first_unbounded" => "Alias",
}

// A property proved without the conditional `ensures` of `get_unchecked_mut`
// stays proved when they are added for `Alias`.
unsound_hazard_tests! {
    alias_unsound_32: "verify_units/alias_unsound_32" => "unsound_shared_element" => "Alias",
}

// A `&mut` may only be made from a pointer that may write, whatever the type of
// the parameter it points into.
sound_tests_multi! {
    alias_sound_24: "verify_units/alias_sound_24" => [
        "sound_first",
        "sound_shared_ref",
        "sound_cell",
        "sound_zero_sized",
        "sound_nonnull_as_mut",
    ],
}

unsound_tests_multi! {
    alias_unsound_33: "verify_units/alias_unsound_33" => [
        "unsound_first" => "Alias",
        "unsound_whole_slice" => "Alias",
        "unsound_element" => "Alias",
        "unsound_nonnull_as_mut" => "Ptr2Ref",
    ],
}

// An *independent* `*mut T` must be assumed to alias the shared `&[T]`
// (raw pointers carry no borrow information): Ptr2Ref from it is an Alias
// hazard, not discharged by the presence of a shared reference.  The raw
// pointer is also not known non-null (the `Init` requires does not imply
// `NonNull` in the current model), so both properties are unproved.
unsound_weak_tests! {
    alias_unsound_21: "verify_units/alias_unsound_21" => "unsound_independent_mut_ptr_aliases_shared" => "Alias",
    alias_unsound_24: "verify_units/alias_unsound_24" => "unsound_shared_slice_cast_write" => "Alias",
    alias_unsound_28: "verify_units/alias_unsound_28" => "shared_then_mut" => "Alias",
}

// A raw slice/view produced from a shared `&[T]` or `&mut [T]` is later mutated
// or read through a raw pointer while the view is live — an undeclared Alias
// hazard (and, for `as_bytes_mut_ptr_len_missing_alias`, the length/validity
// parts fail too).
unsound_weak_tests! {
    alias_unsound_01: "verify_units/alias_unsound_01" => "unsound_shared_slice_then_raw_write" => "Alias",
    alias_unsound_02: "verify_units/alias_unsound_02" => "unsound_mut_slice_then_raw_read" => "Alias",
    alias_unsound_20: "verify_units/alias_unsound_20" => "as_bytes_mut_ptr_len_missing_alias" => "Alias",
}

// The raw-pointer deref has a `Ptr2Ref` obligation; its memory-shape parts
// (`NonNull`/`Allocated`/`InBound`/`Align`/`Init`) are discharged by the
// struct's explicit `#[rapx::invariant]`s, leaving only the `Alias` hazard
// unproved.
unsound_hazard_tests! {
    alias_unsound_25: "verify_units/alias_unsound_25" => "Node::next_mut" => "Alias",
    alias_unsound_26: "verify_units/alias_unsound_26" => "Node::get_next" => "Alias",
}

// An unannotated raw-pointer field cannot discharge any of its `Ptr2Ref`
// memory-shape obligations: `NonNull`/`Allocated`/`InBound`/`Align`/`Init` all
// fail, alongside the `Alias` hazard.
unsound_weak_tests! {
    alias_unsound_30: "verify_units/alias_unsound_30" => "Node::next_ref" => "NonNull",
}

// A safe method exposing a raw field (`as_slice_mut`) while the view may live:
// the produced mutable view aliases the field's target, an undeclared hazard.
unsound_weak_tests! {
    alias_unsound_05: "verify_units/alias_unsound_05" => "unsound_box_from_raw_drop_then_raw_read" => "Alias",
    alias_unsound_06: "verify_units/alias_unsound_06" => "RawSlot::as_slice_mut" => "Alias",
    alias_unsound_11: "verify_units/alias_unsound_11" => "PublicRawSlot::as_slice_mut" => "Alias",
    alias_unsound_12: "verify_units/alias_unsound_12" => "GetterSlot::as_slice_mut" => "Alias",
    alias_unsound_13: "verify_units/alias_unsound_13" => "WriterSlot::as_slice_mut" => "Alias",
    alias_unsound_14: "verify_units/alias_unsound_14" => "SplitSlot::as_slice_mut" => "Alias",
    alias_unsound_17: "verify_units/alias_unsound_17" => "TraitSlot::as_slice_mut" => "Alias",
}

// Two live `&mut` views that overlap: a split with one element too many. The
// returned views overlap too.
#[test]
fn alias_unsound_31() {
    let output = run_with_args("verify_units/alias_unsound_31", CMD_VERIFY_TARGETED);
    for name in ["unsound_split_mut_overlap", "unsound_split_mut_overlap_reversed"] {
        assert_function_result(&output, name, "UNSOUND");
        let block = extract_block_after(&output, &format!("function: {name}"));
        assert_contain(block, "[hazard] Alias | Failed");
        assert_contain(block, "NonOverlap | Failed");
    }
}

#[test]
fn alias_unsound_07() {
    let output = run_with_args("verify_units/alias_unsound_07", &["verify"]);
    assert_unproved(&output, "make_mut_slice", "Alias");
}

// `&*p` on a one-past-end pointer: the raw-ptr-deref checkpoint checks
// `NonNull + Allocated + InBound`, so the out-of-bounds deref is rejected via
// `InBound | Failed` (the pointer has provenance, so `Allocated` holds, but the
// one-past-end access exceeds the allocation).
unsound_tests! {
    alias_unsound_22: "verify_units/alias_unsound_22" => "unsound_oob_deref_missing_validptr" => "InBound",
}

// NonOverlap
sound_tests! {
    nonoverlap_sound_01: "verify_units/nonoverlap_sound_01" => "sound_copy_nonoverlapping_adjacent",
}

sound_tests_multi! {
    nonoverlap_sound_02: "verify_units/nonoverlap_sound_02" => [
        "sound_copy_nonoverlapping_disjoint",
        "sound_zero_copy_same_pointer",
        "sound_symbolic_disjoint_copy",
    ],
    // `NonOverlap(indices)` is a fact inside the function that requires it.
    nonoverlap_sound_03: "verify_units/nonoverlap_sound_03" => [
        "sound_forward_indices",
        "sound_forward_ranges",
        "sound_forward_inclusive_ranges",
        "sound_forward_some",
        "sound_live_slices",
    ],
    // Returned references must not overlap when one of them is `&mut`.
    nonoverlap_sound_04: "verify_units/nonoverlap_sound_04" => [
        "sound_two_elements",
        "sound_two_elements_written",
        "sound_adjacent",
        "sound_shared_twice",
        "sound_zero_sized",
        "sound_two_indices",
        "sound_index_array",
        "sound_range_array",
    ],
    // The same for references in a returned struct or enum.
    nonoverlap_sound_05: "verify_units/nonoverlap_sound_05" => [
        "sound_split_first_chunk_mut",
        "sound_pair",
        "sound_either_variant",
        "sound_one_of_two_options",
        "sound_received_references",
        "sound_reborrow_through_references",
    ],
}

unsound_tests_multi! {
    nonoverlap_unsound_02: "verify_units/nonoverlap_unsound_02" => [
        "unsound_forward_indices" => "NonOverlap",
        "unsound_forward_another" => "NonOverlap",
        "unsound_ranges_from_zero" => "NonOverlap",
        "unsound_live_slices" => "Alias",
    ],
    nonoverlap_unsound_03: "verify_units/nonoverlap_unsound_03" => [
        "unsound_first_twice" => "NonOverlap",
        "unsound_first_twice_in_array" => "NonOverlap",
        "unsound_first_twice_written" => "NonOverlap",
        "unsound_partial_overlap" => "NonOverlap",
        "unsound_two_indices" => "NonOverlap",
        "unsound_index_array" => "NonOverlap",
    ],
    nonoverlap_unsound_04: "verify_units/nonoverlap_unsound_04" => [
        "unsound_split_first_chunk_mut" => "NonOverlap",
        "unsound_pair" => "NonOverlap",
        "unsound_two_options" => "NonOverlap",
    ],
}

// The VM does not know where the `&mut` points, so it cannot compare the two
// references, or tell that they are alive.
#[test]
fn nonoverlap_unsound_05() {
    let output = run_with_args("verify_units/nonoverlap_unsound_05", CMD_VERIFY_TARGETED);
    assert_unproved_exclusive_with_result(
        &output,
        "unsound_reborrow_twice",
        &["NonOverlap", "Alive"],
        "UNKNOWN",
    );
}

#[test]
fn manually_drop_reinit_cases() {
    let output = run_with_args("verify_units/manually_drop_reinit", CMD_VERIFY_TARGETED);
    assert_result_counts(&output, [2, 2, 0]);
    assert_function_result(&output, "unsound_branch_drop_then_use", "UNSOUND");
}

#[test]
fn nonoverlap_unsound_01() {
    let output = run_with_args("verify_units/nonoverlap_unsound_01", CMD_VERIFY_TARGETED);
    assert_unproved_exclusive(
        &output,
        "unsound_copy_nonoverlapping_overlap",
        &["NonOverlap"],
    );
    assert_function_result(&output, "unsound_symbolic_overlapping_copy", "UNSOUND");
    let block = extract_block_after(&output, "function: unsound_symbolic_overlapping_copy");
    assert_contain(&block, "NonOverlap | Failed");
}

// NoPadding (intrinsics::raw_eq) Cases
sound_tests! {
    raw_eq_sound_01: "verify_units/raw_eq_sound_01" => "sound_raw_eq_no_padding",
}

unsound_tests! {
    raw_eq_unsound_01: "verify_units/raw_eq_unsound_01" => "unsound_raw_eq_padded" => "NoPadding",
}

// SplitTransmute
sound_tests! {
    split_transmute_sound_contract: "verify_units/split_transmute_sound" => "align_to_u8_sound",
}

#[test]
fn split_transmute_layout_cases() {
    let output = run_with_args("verify_units/split_transmute_unsound", CMD_VERIFY_TARGETED);
    assert_result_counts(&output, [3, 2, 0]);
    assert_contain(&output, "SplitTransmute | Failed");
    // The three views it returns are otherwise valid at exit.
    assert_unproved_exclusive(&output, "align_without_contract_generic", &["SplitTransmute"]);
}

unsound_tests_multi! {
    split_transmute_unsound_nonzero: "verify_units/split_transmute_nonzero" => [
        "align_to_nonzero_u16" => "SplitTransmute",
        "align_to_nonzero_u32" => "SplitTransmute",
        "align_to_nonzero_u8" => "SplitTransmute",
    ],
}

// ValidCStr
#[test]
fn validcstring_std_sound_05() {
    let output = run_with_args("verify_units/validcstring_std_sound_05", CMD_VERIFY_TARGETED);
    assert_result_counts(&output, [1, 1, 0]);
    assert_function_result(&output, "sound_input_slice_exact_match", "SOUND");
    assert_function_result(&output, "unsound_input_slice_mismatch", "UNSOUND");
}

sound_tests! {
    validcstring_std_sound_01: "verify_units/validcstring_std_sound_01" => "sound_literal_bytes_with_nul",
    validcstring_std_sound_02: "verify_units/validcstring_std_sound_02" => "sound_variable_bytes_with_guard",
    validcstring_std_sound_03: "verify_units/validcstring_std_sound_03" => "sound_static_from_ptr",
    validcstring_std_sound_04: "verify_units/validcstring_std_sound_04" => "sound_branch_selects_valid_source",
    validcstring_std_sound_06: "verify_units/validcstring_std_sound_06" => "sound_vec_with_nul_from_variables",
    validcstring_std_sound_07: "verify_units/validcstring_std_sound_07" => "sound_loop_builds_valid_c_string",
    validcstring_std_sound_08: "verify_units/validcstring_std_sound_08" => "sound_from_ptr_suffix_after_add",
    validcstring_std_sound_09: "verify_units/validcstring_std_sound_subslice" => "sound_subslice_cstr",
}

unsound_tests! {
    validcstring_std_unsound_01: "verify_units/validcstring_std_unsound_01" => "unsound_bytes_without_nul" => "ValidCStr",
    validcstring_std_unsound_02: "verify_units/validcstring_std_unsound_02" => "unsound_bytes_with_interior_nul" => "ValidCStr",
    validcstring_std_unsound_03: "verify_units/validcstring_std_unsound_03" => "unsound_static_from_ptr_without_nul" => "ValidCStr",
    validcstring_std_unsound_04: "verify_units/validcstring_std_unsound_04" => "unsound_branch_mixes_valid_and_invalid" => "ValidCStr",
    validcstring_std_unsound_05: "verify_units/validcstring_std_unsound_05" => "unsound_input_slice_only_checks_last_nul" => "ValidCStr",
    validcstring_std_unsound_06: "verify_units/validcstring_std_unsound_06" => "unsound_vec_with_variable_interior_nul" => "ValidCStr",
    validcstring_std_unsound_07: "verify_units/validcstring_std_unsound_07" => "unsound_loop_writes_interior_nul" => "ValidCStr",
    validcstring_std_unsound_08: "verify_units/validcstring_std_unsound_08" => "unsound_nested_scc_switches_to_invalid" => "ValidCStr",
    validcstring_std_unsound_10: "verify_units/validcstring_std_unsound_subslice" => "unsound_subslice_cstr" => "ValidCStr",
}

unsound_weak_tests! {
    validcstring_std_unsound_09: "verify_units/validcstring_std_unsound_09" => "unsound_from_ptr_suffix_without_nul" => "ValidCStr",
}

// ValidString
sound_tests! {
    validstring_std_sound_01: "verify_units/validstring_std_sound_01" => "sound_valid_utf8_literal",
    validstring_std_sound_02: "verify_units/validstring_std_sound_01" => "sound_utf8_suffix",
    validstring_std_sound_03: "verify_units/validstring_std_sound_01" => "sound_utf8_iter",
    validstring_std_sound_04: "verify_units/validstring_std_sound_01" => "sound_path_constrained_utf8_len",
    string_as_ptr_sound_01: "verify_units/string_as_ptr_sound_01" => "sound_string_as_ptr",
}

unsound_tests! {
    validstring_std_unsound_01: "verify_units/validstring_std_unsound_01" => "unsound_invalid_utf8_literal" => "ValidString",
    validstring_std_unsound_02: "verify_units/validstring_std_unsound_01" => "unsound_truncated_utf8" => "ValidString",
    validstring_std_unsound_03: "verify_units/validstring_std_unsound_01" => "unsound_truncated_utf8_iter" => "ValidString",
    validstring_std_unsound_04: "verify_units/validstring_std_unsound_01" => "unsound_path_constrained_utf8_len" => "ValidString",
}

#[test]
fn validstring_contract_range() {
    let output = run_with_args("verify_units/validstring_std_unsound_01", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "unproved_utf8_extension", "UNKNOWN");
    assert_property_failed(extract_block_after(&output, "function: unproved_utf8_extension"), "ValidString", "unproved_utf8_extension");
    assert_function_result(&output, "ambiguous_utf8_len", "UNKNOWN");
}

// Unannotated Callee (Unknown) Cases
// A non-std unsafe callee with no `#[rapx::requires]`, no std JSON entry, and no
// `#[rapx::verify]` attribute cannot be discharged: the call site is reported as
// `Unknown`.  With no *confirmed* violation (`Failed`), the function's verdict is
// `UNKNOWN` (rather than `UNSOUND`), which is the "unannotated ⇒ unknown" rule.
#[test]
fn unknown_unsound_01() {
    let output = run_with_args("verify_units/unknown_unsound_01", CMD_VERIFY_TARGETED);
    assert_contain(&output, "function: unsound_callsite_without_contract");
    assert_contain(&output, "Unknown (missing safety contract:");
    assert_contain(&output, "result: UNKNOWN");
}

#[test]
fn invariant_unknown_01() {
    let output = run_with_args("verify_units/invariant_unknown_01", CMD_VERIFY_TARGETED);
    assert_contain(&output, "Pinned | Unknown (unsupported property)");
    assert_contain(&output, "result: UNKNOWN (1 unproved)");
}

#[test]
fn unsupported_mir_01() {
    let output = run_with_args("verify_units/unsupported_mir_01", CMD_VERIFY_TARGETED);
    assert_result_counts(&output, [0, 4, 2]);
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
    assert_contain(block, "result: UNSOUND");
    assert_contain(block, "ValidNum | Failed");
}

#[test]
fn closure_calls_01() {
    let output = run_with_args("verify_units/closure_calls_01", CMD_VERIFY_TARGETED);
    assert_result_counts(&output, [10, 7, 0]);
    for function in ["direct_closure", "direct_once_closure", "array_map_closure", "generic_bool_callback", "generic_callback_checked", "generic_readonly_callback", "generic_numeric_checked", "generic_field_callback_keeps_other"] {
        assert_function_result(&output, function, "SOUND");
    }
    assert_function_result(&output, "array_map_generic", "SOUND");
    assert_contain(extract_block_after(&output, "function: array_map_generic"), "with array length limit");
    assert_function_result(&output, "array_simple_generic", "SOUND");
    assert_contain(extract_block_after(&output, "function: array_simple_generic"), "with array length limit");
    assert_function_result(&output, "array_map_generic_bad", "UNSOUND");
    assert_function_result(&output, "array_map_generic_first_bad", "UNSOUND");
    assert_function_result(&output, "array_simple_generic_bad", "UNSOUND");
    assert_function_result(&output, "generic_field_callback", "UNSOUND");
    assert_function_result(&output, "generic_callback", "UNSOUND");
    let callback = extract_block_after(&output, "function: generic_callback");
    assert_contain(callback, "ValidNum | Failed");
    for function in ["generic_numeric_callback", "generic_once_callback"] {
        assert_function_result(&output, function, "UNSOUND");
    }
}

#[test]
fn array_length_limit_zero() {
    let output = run_with_args("verify_units/closure_calls_01", &["verify", "--mode", "targeted", "--array-length-limit", "0"]);
    assert_function_result(&output, "array_map_generic_bad", "SOUND");
    assert_function_result(&output, "array_map_generic_first_bad", "SOUND");
    assert_function_result(&output, "array_simple_generic_bad", "SOUND");
    assert_contain(extract_block_after(&output, "function: array_simple_generic_bad"), "with array length limit");
}

#[test]
fn array_length_limit_two() {
    let output = run_with_args("verify_units/closure_calls_01", &["verify", "--mode", "targeted", "--array-length-limit", "2"]);
    assert_function_result(&output, "array_map_generic", "SOUND");
    assert_function_result(&output, "array_map_generic_bad", "UNSOUND");
    assert_function_result(&output, "array_map_generic_first_bad", "UNSOUND");
}

#[test]
fn copy_uninit_unknown_01() {
    let output = run_with_args("verify_units/copy_uninit_unknown_01", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "copy_uninit_into_slice", "UNKNOWN");
    assert_contain(&output, "Init | Unknown (unsupported call effect)");
    assert_contain(&output, "unsupported_effect:");
}

#[test]
fn copy_multi_unsound_01() {
    let output = run_with_args("verify_units/copy_multi_unsound_01", CMD_VERIFY_TARGETED);
    assert_unproved_exclusive(&output, "copy_changes_second_element", &["ValidNum"]);
}

#[test]
fn copy_scratch_prefix_01() {
    let output = run_with_args("verify_units/copy_scratch_prefix_01", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "copy_symbolic_prefix", "SOUND");
    assert_unproved_exclusive(&output, "copy_past_prefix", &["Init"]);
}

#[test]
fn intrinsic_coverage_01() {
    let output = run_with_args(
        "verify_units/intrinsic_coverage_01",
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
    assert_contain(invalid_mask, "ValidNum | Failed");
    assert_contain(invalid_mask, "result: UNSOUND");
    let reduction_flow = extract_block_after(&output, "function: simd::simd_reduce_add_flow");
    assert_contain(reduction_flow, "result: SOUND");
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
            assert_not_contain(block, "missing safety contract");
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
    let output = run_with_args("verify_units/intrinsic_effects_01", CMD_VERIFY_TARGETED);
    assert_result_counts(&output, [8, 3, 1]);
    assert_not_contain(&output, "Numeric expression in \"pest\" could not be resolved");
    assert_function_result(&output, "sound_after_array_fill", "SOUND");
    assert_function_result(&output, "unsound_after_array_fill", "UNSOUND");
    let block = extract_block_after(&output, "function: unknown_after_symbolic_write_bytes");
    assert_contain(block, "Unknown (unsupported call effect)");
    assert_contain(block, "unsupported_effect: 1");
    let block = extract_block_after(&output, "function: unsound_after_write_bytes");
    assert_contain(block, "bb1 -> need_nonzero");
    assert_contain(block, "ValidNum | Failed");
    assert_function_result(&output, "sound_after_float_to_int", "SOUND");
}

#[test]
fn intrinsic_flow_01() {
    let output = run_with_args("verify_units/intrinsic_flow_01", CMD_VERIFY_TARGETED);
    assert_result_counts(&output, [19, 12, 1]);
    assert_function_result(&output, "sound_thread_local_mut_write", "SOUND");
    assert_function_result(&output, "unsound_thread_local_mut_write", "UNSOUND");
    assert_function_result(&output, "unsound_thread_local_mut_initial", "UNSOUND");
    assert_function_result(&output, "sound_thread_local_mut_inlined_write", "SOUND");
    assert_function_result(&output, "unsound_thread_local_mut_inlined_write", "UNSOUND");
    assert_function_result(&output, "sound_thread_local_wide_value", "SOUND");
    let block = extract_block_after(&output, "function: unknown_volatile_store_wrapper");
    assert_contain(block, "  unsupported operations:");
    assert_contain(block, "volatile_store");
    assert_contain(block, " | UNKNOWN:");
}

#[test]
fn tail_call_unsafe_checkpoint() {
    let output = run_with_args("verify_units/tail_call_01", CMD_VERIFY_TARGETED);
    assert_result_counts(&output, [3, 4, 2]);
    for name in ["sound_tail_call", "sound_tail_call_guarded", "sound_after_tail_helper"] {
        assert_function_result(&output, name, "SOUND");
    }
    for name in ["unsound_tail_call", "unsound_tail_call_input", "unsound_after_tail_helper", "unsound_after_tail_write"] {
        assert_function_result(&output, name, "UNSOUND");
    }
    for name in ["unknown_tail_fnptr", "unknown_indirect_call"] {
        assert_function_result(&output, name, "UNKNOWN");
    }
}

#[test]
fn rvalue_rare_sound_01() {
    let output = run_with_args("verify_units/rvalue_rare_sound_01", CMD_VERIFY_TARGETED);
    assert_result_counts(&output, [2, 2, 0]);
    assert_not_contain(&output, "verifier crashed");
}

#[test]
fn contract_method_call_01() {
    let output = run_with_args("verify_units/contract_method_call_01", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "Capacity::sound_len", "SOUND");
    assert_function_result(&output, "Capacity::sound_nonzero", "SOUND");
    assert_function_result(&output, "Capacity::unsound_zero", "UNSOUND");
}

// AsChunks
sound_tests_multi! {
    as_chunks_sound: "verify_units/as_chunks_sound_01" => [
        "sound_as_chunks_unchecked_exact_div",
        "sound_exact_div_guard",
        "sound_generic_exact_div",
        "sound_generic_as_chunks",
        "sound_generic_exact_div_requires",
        "sound_non_zst_flat_len",
        "sound_non_zst_flatten",
    ],
}

unsound_tests_multi! {
    as_chunks_unsound: "verify_units/as_chunks_unsound_01" => [
        "unsound_as_chunks_unchecked_missing_exact_div" => "ValidNum",
        "unsound_exact_div_missing_guard" => "ValidNum",
        "unsound_generic_exact_div" => "ValidNum",
        "unsound_zst_flat_len" => "ValidNum",
        "unsound_flat_len_wrong_count" => "ValidNum",
    ],
}

// Align Repeat Threshold Cases
#[test]
fn align_repeat_threshold_repeat0() {
    let output = run_with_args("verify_units/align_repeat_threshold", CMD_VERIFY_REPEAT_0);
    assert_function_result(&output, "repeat2_reveals_delayed_unaligned", "SOUND");
}

#[test]
fn align_repeat_threshold_repeat1() {
    let output = run_with_args("verify_units/align_repeat_threshold", CMD_VERIFY_REPEAT_1);
    assert_function_result(&output, "repeat2_reveals_delayed_unaligned", "SOUND");
}

#[test]
fn align_repeat_threshold_repeat2() {
    let output = run_with_args("verify_units/align_repeat_threshold", CMD_VERIFY_REPEAT_2);
    assert_unproved_exclusive(&output, "repeat2_reveals_delayed_unaligned", &["Align"]);
}

// Loop Repeat Threshold Cases
#[test]
fn loop_repeat_threshold_repeat1_all() {
    let output = run_with_args("verify_units/loop_repeat_threshold", CMD_VERIFY_REPEAT_1);
    for func in [
        "repeat1_sound_repeat2_unsound_align",
        "repeat1_sound_repeat2_unsound_nonnull",
        "repeat1_sound_repeat2_unsound_allocated",
        "repeat1_sound_repeat2_unsound_validptr",
        "repeat1_sound_repeat2_unsound_deref",
        "repeat1_sound_repeat2_unsound_init",
        "repeat1_sound_repeat2_unsound_typed",
        "repeat1_sound_repeat2_unsound_inbound_counter",
        "repeat1_sound_repeat2_unsound_validnum_counter",
        "repeat1_sound_repeat2_unsound_validnum_parity_oscillation",
    ] {
        assert_function_result(&output, func, "SOUND (with loop bound)");
    }
}

#[test]
fn loop_repeat_threshold_repeat2_all() {
    let output = run_with_args("verify_units/loop_repeat_threshold", CMD_VERIFY_REPEAT_2);
    assert_unproved_exclusive(&output, "repeat1_sound_repeat2_unsound_align", &["Align"]);
    assert_unproved_exclusive(
        &output,
        "repeat1_sound_repeat2_unsound_nonnull",
        &["NonNull"],
    );
    assert_unproved_exclusive(
        &output,
        "repeat1_sound_repeat2_unsound_allocated",
        &["Allocated"],
    );
    assert_unproved_exclusive(
        &output,
        "repeat1_sound_repeat2_unsound_validptr",
        &["ValidPtr"],
    );
    assert_unproved_exclusive(&output, "repeat1_sound_repeat2_unsound_deref", &["Deref"]);
    assert_unproved_exclusive(&output, "repeat1_sound_repeat2_unsound_init", &["Init"]);
    assert_unproved_exclusive(&output, "repeat1_sound_repeat2_unsound_typed", &["Typed"]);
    assert_unproved_exclusive(
        &output,
        "repeat1_sound_repeat2_unsound_inbound_counter",
        &["InBound"],
    );
    assert_unproved_exclusive(
        &output,
        "repeat1_sound_repeat2_unsound_validnum_counter",
        &["ValidNum"],
    );
    assert_unproved_exclusive(
        &output,
        "repeat1_sound_repeat2_unsound_validnum_parity_oscillation",
        &["ValidNum"],
    );
}

#[test]
fn loop_repeat_threshold_auto_cases() {
    let output = run_with_args("verify_units/loop_repeat_threshold", CMD_VERIFY_TARGETED);
    assert_unproved_exclusive(&output, "repeat1_sound_repeat2_unsound_align", &["Align"]);
    assert_unproved_exclusive(
        &output,
        "repeat1_sound_repeat2_unsound_nonnull",
        &["NonNull"],
    );
    assert_unproved_exclusive(
        &output,
        "repeat1_sound_repeat2_unsound_allocated",
        &["Allocated"],
    );
    assert_unproved_exclusive(
        &output,
        "repeat1_sound_repeat2_unsound_validptr",
        &["ValidPtr"],
    );
    assert_unproved_exclusive(&output, "repeat1_sound_repeat2_unsound_deref", &["Deref"]);
    assert_unproved_exclusive(&output, "repeat1_sound_repeat2_unsound_init", &["Init"]);
    assert_unproved_exclusive(&output, "repeat1_sound_repeat2_unsound_typed", &["Typed"]);
    assert_unproved_exclusive(
        &output,
        "repeat1_sound_repeat2_unsound_inbound_counter",
        &["InBound"],
    );
    assert_unproved_exclusive(
        &output,
        "repeat1_sound_repeat2_unsound_validnum_counter",
        &["ValidNum"],
    );
    assert_unproved_exclusive(
        &output,
        "repeat1_sound_repeat2_unsound_validnum_parity_oscillation",
        &["ValidNum"],
    );
}

// User-Defined DSL Contract (pred!) Case
sound_tests! {
    dsl_custom_def: "verify_units/dsl_custom_def" => "sound_read",
}

// Struct Invariant
#[test]
fn struct_invariant() {
    let output = run_with_args("verify_units/struct_invariant_01", CMD_VERIFY_TARGETED);
    assert_contain(&output, "function: Wrapper::<T>::new");
    assert_contain(&output, "Align | Proved");
    assert_contain(&output, "InBound | Proved");
    assert_contain(&output, "Init | Proved");
    assert_contain(&output, "function: Wrapper::<T>::set_len");
    assert_contain(&output, "function: Wrapper::<T>::read");
    assert_contain(&output, "function: Wrapper::<T>::read_unchecked");
}

// Box Deref
#[test]
fn box_deref() {
    let output = run_with_args("verify_units/box_deref", CMD_VERIFY_SCAN);
    assert_not_contain(&output, "function: f");
    // `*box` is a safe deref (skipped), but `transmute::<Box<T>, *mut T>` is a
    // real raw pointer, so its deref must be flagged as an unsafe raw-ptr-deref.
    assert_contain(&output, "raw-ptr-deref");
}

// Self-recursive Callee
// A self-recursive callee is truncated by the inline-depth bound. Its return
// value feeds `ptr.add`; the base case (no recursion) keeps the offset bounded
// (`InBound | Proved`), while the truncated recursion makes the offset
// unprovable (`Unknown (incomplete inline)`). The call summary must stay
// cycle-detected (no overflow).
#[test]
fn self_recursive_callee() {
    let output = run_with_args("verify_units/self_recursive_callee", CMD_VERIFY_TARGETED);
    assert_not_contain(&output, "overflowed");
    assert_function_result(&output, "target", "UNSOUND");
    assert_contain(&output, "Unknown (incomplete inline)");
    assert_contain(&output, "InBound | Proved");
    assert_contain(&output, "InBound | Failed");
}

// Call Chain Depth
// Formatting a safe call chain must not make it a scan target.
#[test]
fn call_chain_depth() {
    let output = run_with_args("verify_units/call_chain_depth", CMD_VERIFY_SCAN);
    assert_not_contain(&output, "function: target");
}

// Unsafe Callee = Interprocedural Checkpoint
// An unsafe callee is *both* a checkpoint for callers (its `requires` is
// discharged at the call site) *and* a separate `#[rapx::verify]` target whose
// own body is analyzed.  Inlining the unsafe callee must not drop the
// `requires` checkpoint, while propagating its branch-dependent return value to
// downstream `InBound` checks in the caller.
#[test]
fn interproc_unsafe_callee() {
    let output = run_with_args("verify_units/interproc_unsafe_callee", CMD_VERIFY_TARGETED);
    // The callee's own body (`*ptr`) is analyzed as a raw-ptr-deref checkpoint.
    assert_function_result(&output, "read_ptr", "SOUND");
    // A null check alone supplies no evidence about the allocation extent.
    assert_function_result(&output, "nonnull_caller", "UNKNOWN");
    // A pointer to a live local satisfies the callee's range requirement.
    assert_function_result(&output, "sound_caller", "SOUND");
    // The unsound caller fails to discharge the callee's `requires` — the
    // checkpoint is still enforced even though the callee is now inlined.
    assert_unproved(&output, "unsound_caller", "ValidPtr");
    // A branch-dependent return value (`is_within == 1` ⟹ `idx < len`) must
    // propagate through the inlined unsafe callee so the caller's `InBound`
    // access is proved.
    assert_function_result(&output, "caller_uses_pred", "SOUND");
}

// Trait
#[test]
fn trait_unsound_prepare() {
    let output = run_with_args(
        "verify_units/trait_unsound_01",
        &["verify", "--prepare-targets"],
    );
    assert_contain(&output, "prepare targets for unsafe trait: Buffer");
    assert_contain(&output, "impl for: VecBuf");
    assert_contain(&output, "ensures");
    assert_contain(&output, "[postcond] NonNull(return)");
}

#[test]
fn trait_unsound_verify() {
    let output = run_with_args("verify_units/trait_unsound_01", CMD_VERIFY_TARGETED);
    assert_contain(&output, "unsafe trait impl: Buffer");
    assert_contain(&output, "impl for: VecBuf");
    assert_contain(&output, "ensures");
    assert_contain(&output, "NonNull");
    assert_contain(&output, "result: SOUND");
}

#[test]
fn trait_method_postcond_verify() {
    let output = run_with_args("verify_units/trait_method_postcond_01", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "call_bad_index", "SOUND");
    assert_function_result(&output, "call_generic_index", "SOUND");
    assert_function_result(&output, "call_constant_offset", "SOUND");
    let good = output
        .split("impl for: GoodIndex")
        .nth(1)
        .expect("missing GoodIndex impl target")
        .split("[rapx::verify] unsafe trait impl")
        .next()
        .unwrap();
    let bad = output
        .split("impl for: BadIndex")
        .nth(1)
        .expect("missing BadIndex impl target");
    assert_contain(good, "NonNull | Proved");
    assert_contain(good, "result: SOUND");
    assert_contain(bad, "NonNull | Failed");
    assert_contain(bad, "result: UNSOUND");
    let good_offset = output
        .split("impl for: GoodOffset")
        .nth(1)
        .expect("missing GoodOffset impl target")
        .split("[rapx::verify] unsafe trait impl")
        .next()
        .unwrap();
    let bad_offset = output
        .split("impl for: BadOffset")
        .nth(1)
        .expect("missing BadOffset impl target");
    assert_contain(good_offset, "SliceOffset | Proved");
    assert_contain(good_offset, "result: SOUND");
    assert_contain(bad_offset, "SliceOffset | Failed");
    assert_contain(bad_offset, "result: UNSOUND");
    let bad_range_length = output
        .split("impl for: BadRangeLength")
        .nth(1)
        .expect("missing BadRangeLength impl target");
    assert_contain(bad_range_length, "SliceOffset | Unknown");
    assert_contain(bad_range_length, "result: UNKNOWN");
}

// Conditional Ensures
#[test]
fn conditional_ensures_verify() {
    let output = run_with_args("verify_units/conditional_ensures_01", CMD_VERIFY_TARGETED);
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
    let output = run_with_args("verify_units/slice_postcond_01", CMD_VERIFY_TARGETED);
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
    let output = run_with_args("verify_units/slice_index_generic_01", CMD_VERIFY_TARGETED);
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
    let output = run_with_args("verify_units/trait_obj_inline_01", CMD_VERIFY_TARGETED);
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
        "verify_units/trait_obj_inline_01",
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
        "verify_units/generic_mono_01",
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

// Module/Crate Filter Tests
#[test]
fn filter_by_module() {
    let output = run_with_args(
        "verify_units/module_filter",
        &["verify", "--mode", "targeted", "--module", "a"],
    );
    assert_contain(&output, "function: a::f");
    assert_not_contain(&output, "function: b::g");
    assert_not_contain(&output, "function: c::h");

    let output = run_with_args(
        "verify_units/module_filter",
        &["verify", "--mode", "scan", "--module", "b"],
    );
    assert_contain(&output, "function: b::g");
    assert_not_contain(&output, "function: a::f");
    assert_not_contain(&output, "function: c::h");
}

#[test]
fn filter_by_crate() {
    let output = run_with_args(
        "verify_units/module_filter_crate",
        &[
            "verify",
            "--mode",
            "targeted",
            "--crate",
            "module_filter_crate",
        ],
    );
    assert_contain(&output, "function: a::f");
    assert_contain(&output, "function: b::g");
    assert_contain(&output, "function: c::h");

    let output = run_with_args(
        "verify_units/module_filter_crate",
        &[
            "verify",
            "--mode",
            "targeted",
            "--crate",
            "module_filter_crate",
            "--module",
            "a",
        ],
    );
    assert_contain(&output, "function: a::f");
    assert_not_contain(&output, "function: b::g");
    assert_not_contain(&output, "function: c::h");

    let output = run_with_args(
        "verify_units/module_filter_crate",
        &[
            "verify",
            "--mode",
            "targeted",
            "--crate",
            "nonexistent_crate",
        ],
    );
    assert_contain(&output, "--crate \"nonexistent_crate\" matched no targets");
}

// Thread-Safety (Send/Sync) Auto-Trait Cases
#[test]
fn thread_safe_sound_cases() {
    let output = run_with_args("verify_units/thread_safe_sound_01", CMD_VERIFY_TARGETED);
    assert_contain(&output, "unsafe impl Send for ReadOnlyPtr");
    let recursive = extract_block_after(&output, "unsafe impl Send for Recursive");
    assert_contain(recursive.split("unsafe impl ").next().unwrap(), "verdict: SAFE");
    assert_contain(&output, "unsafe impl Send for MyRc");
    assert_contain(&output, "unsafe impl Send for MyCell");
    assert_contain(&output, "unsafe impl Sync for MyCell");
    assert_contain(&output, "RefSend(MyCell) => FAILED");
    assert_contain(&output, "unsafe impl Sync for MutexCell");
    assert_contain(&output, "RefSend(MutexCell) => PROVED");
    assert_contain(&output, "verdict: SAFE");
}

#[test]
fn thread_safe_atomic_update_cases() {
    let output = run_with_args(
        "verify_units/thread_safe_atomic_update_01",
        CMD_VERIFY_TARGETED,
    );
    assert_contain(&output, "unsafe impl Send for MyArc");
    assert_contain(&output, "verdict: SAFE");
}

#[test]
fn thread_safe_unsound_cases() {
    let output = run_with_args("verify_units/thread_safe_unsound_01", CMD_VERIFY_TARGETED);
    assert_contain(&output, "unsafe impl Send for RcHolder");
    assert_contain(&output, "Or => FAILED");
    assert_contain(&output, "unsafe impl Send for MyRc");
    assert_contain(&output, "Or => FAILED");
    assert_contain(&output, "verdict: UNSAFE");
}

#[test]
fn thread_safe_generic_sound_cases() {
    let output = run_with_args(
        "verify_units/thread_safe_generic_sound_01",
        CMD_VERIFY_TARGETED,
    );
    assert_contain(&output, "unsafe impl Send for MyRcGeneric");
    assert_contain(&output, "ContainNoType(MyRcGeneric<T>");
    assert_contain(&output, "=> PROVED");
    assert_contain(&output, "unsafe impl Sync for MyRcGeneric");
    assert_contain(&output, "RefSend(MyRcGeneric<T>) => FAILED");
}

#[test]
fn thread_safe_generic_unsound_cases() {
    let output = run_with_args(
        "verify_units/thread_safe_generic_unsound_01",
        CMD_VERIFY_TARGETED,
    );
    assert_contain(&output, "unsafe impl Send for MyRcGeneric");
    assert_contain(&output, "ContainNoType(MyRcGeneric<T>");
    assert_contain(&output, "=> UNKNOWN");
    assert_contain(&output, "unsafe impl Sync for MyRcGeneric");
    assert_contain(&output, "RefSend(MyRcGeneric<T>) => FAILED");
}

#[test]
fn cast_reinterpret_sound() {
    let output = run_with_args(
        "verify_units/cast_reinterpret_sound_01",
        CMD_VERIFY_TARGETED,
    );
    assert_function_result(&output, "roundtrip", "SOUND");
    assert_function_result(&output, "field_to_byte", "SOUND");
}
