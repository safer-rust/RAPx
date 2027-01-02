fn loop_fixture(case: &str) -> String {
    format!("verify_units/loop_annotations/{case}")
}

fn run_loop_case(case: &str, args: &[&str]) -> String {
    run_with_args(&loop_fixture(case), args)
}

// Share reports only within this test process and the same verification mode.
static INITIALIZE: LazyLock<String> =
    LazyLock::new(|| run_loop_case("initialize", CMD_VERIFY_STANDARD));
static FULL_SLICE: LazyLock<String> =
    LazyLock::new(|| run_loop_case("full_slice", CMD_VERIFY_STANDARD));
// Path diagnostics include the normal report used by the verdict assertions.
static EXACT_LOOP_EXIT: LazyLock<String> = LazyLock::new(|| {
    run_with_log(
        &loop_fixture("exact_loop_exit"),
        CMD_VERIFY_STANDARD,
        Some("verify::path:DEBUG"),
    )
});

#[test]
fn loop_inferred_scalar_bounds() {
    let output = run_loop_case("inferred_bounds", CMD_VERIFY_TARGETED);
    for (name, bound) in [
        ("implicit", "limit"),
        ("empty", "limit"),
        ("stable_field", "pair.0"),
        ("nested", "bound.1.0"),
    ] {
        assert_function_result(&output, name, "SOUND");
        let block = extract_block_after(&output, &format!("function: {name}"));
        for phase in ["first entry", "backedge"] {
            assert_contain(block, &format!("inferred {phase}) ValidNum(i <= {bound})"));
        }
        assert_not_contain(block, &format!("i >= {bound}"));
        assert_contain(block, "proved invariant at");
    }
    assert_function_result(&output, "overshoot", "UNSOUND");
    let overshoot = extract_block_after(&output, "function: overshoot");
    assert_not_contain(overshoot, "inferred backedge");
    assert_contain(overshoot, "ValidNum | Failed");
    assert_function_result(&output, "repeated_read", "SOUND");
    assert_function_result(&output, "distinct_fields", "UNSOUND");
    assert_function_result(&output, "wrong_field", "UNSOUND");
    let wrong = extract_block_after(&output, "function: wrong_field");
    assert_contain(wrong, "inferred backedge) ValidNum(i <= pair.0)");
    assert_not_contain(wrong, "i <= pair.1");
    for name in ["dependent", "direct_copy", "projected_copy", "changed_field"] {
        assert_function_result(&output, name, "UNSOUND");
        let block = extract_block_after(&output, &format!("function: {name}"));
        assert_contain(block, "ValidNum | Failed");
        assert_not_contain(block, "inferred backedge");
    }
    assert_function_result(&output, "declared", "UNSOUND");
    let declared = extract_block_after(&output, "function: declared");
    assert_contain(declared, "first entry) ValidNum(i >= limit)");
    assert_contain(declared, "| Failed");
}

#[test]
fn loop_borrowed_tuple_fields() {
    let output = run_loop_case("field_borrows", CMD_VERIFY_TARGETED);
    for (name, field) in [
        ("via_other", "pair.0"),
        ("sibling_store", "pair.0"),
        ("nested_other", "pair.1.0"),
    ] {
        assert_function_result(&output, name, "SOUND");
        let block = extract_block_after(&output, &format!("function: {name}"));
        assert_contain(block, &format!("inferred backedge) ValidNum(i <= {field})"));
        assert_contain(block, "proved invariant at");
    }
    for name in [
        "via_ref", "via_raw", "via_direct", "same_store", "entire", "choose", "nested_parent",
    ] {
        assert_function_result(&output, name, "UNSOUND");
        let block = extract_block_after(&output, &format!("function: {name}"));
        assert_not_contain(block, "inferred backedge");
        assert_contain(block, "ValidNum | Failed");
    }
}

#[test]
fn loop_invariant_alternatives() {
    let output = run_loop_case("loop_any", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "switch_branch", "SOUND");
    let report = extract_block_after(&output, "function: switch_branch");
    assert_contain(report, "backedge) any(i == 0, (i >= 1, i <= 3))");
    assert_function_result(&output, "neither_branch", "UNSOUND");
    let drop_fn = "<Chain<T> as std::ops::Drop>::drop";
    assert_function_result(&output, drop_fn, "SOUND");
    let report = extract_block_after(&output, &format!("function: {drop_fn}"));
    assert_contain(report, "loop induction at");
    for method in ["changed_cursor", "excessive_extent"] {
        let report = extract_block_after(&output, &format!("function: Chain::<T: Copy>::{method}"));
        assert_contain(report, "any(Null(current)");
        assert_not_contain(report, "loop induction at");
        assert_not_contain(report, "loop contract proof: SOUND");
    }
    assert_contain(&output, "ValidPtr::<_>(current, 2)");
}

#[test]
fn loop_reference_array_return() {
    let output = run_loop_case("reference_array_return", CMD_VERIFY_STANDARD);
    assert_contain(
        &output,
        "Targets: 9, SOUND: 6, LIKELY SOUND: 0, UNSOUND: 3, UNKNOWN: 0",
    );
    assert_function_result(&output, "shared_references", "SOUND");
    let proof = extract_block_after(&output, "function: shared_references");
    assert_contain(proof, "symbolic reference array");
    assert_contain(proof, "Alive | Proved");
    assert_function_result(&output, "escaping_references", "UNSOUND");
    assert_function_result(&output, "duplicate_references", "UNSOUND");
    assert_function_result(&output, "unique_references", "SOUND");
    let unique = extract_block_after(&output, "function: unique_references");
    assert_contain(unique, "symbolic reference array");
    assert_contain(unique, "Alias | Proved");
    assert_contain(unique, "NonOverlap | Proved");
    assert_function_result(&output, "wrapped_unique_references", "SOUND");
    let wrapped = extract_block_after(&output, "function: wrapped_unique_references");
    assert_contain(wrapped, "symbolic reference array");
    assert_contain(wrapped, "NonOverlap | Proved");
    assert_function_result(&output, "repeated_index", "UNSOUND");
    let repeated = extract_block_after(&output, "function: repeated_index");
    assert_contain(repeated, "NonOverlap | Failed");
    assert_not_contain(repeated, "symbolic reference array");
    for name in [
        "indexed_references",
        "wrapped_indexed_references",
        "projected_references",
    ] {
        assert_function_result(&output, name, "SOUND");
        let proof = extract_block_after(&output, &format!("function: {name}"));
        assert_contain(proof, "symbolic reference array");
        assert_contain(proof, "NonOverlap | Proved");
        assert_not_contain(proof, "mono limit");
    }
}

#[test]
fn annotated_loop_operations() {
    for case in [
        "clear_backwards",
        "first_valid_mask",
        "first_batch_skips",
        "class_after_word",
    ] {
        let fixture = project_path(&loop_fixture(case));
        let _lock = LockGuard::new(fixture.join(".rapx-test.lock"));
        let result = Command::new("cargo")
            .args(["test", "--lib", "--quiet"])
            .current_dir(fixture)
            .output()
            .expect("run annotated loop case");
        assert!(
            result.status.success(),
            "{case}\n{}\n{}",
            String::from_utf8_lossy(&result.stdout),
            String::from_utf8_lossy(&result.stderr),
        );
    }
}

#[test]
fn loop_annotation_diagnostics() {
    // Scan includes annotated loops outside explicitly targeted functions.
    let args = ["verify", "--mode", "scan"];
    let output = run_loop_case("count_up_and_down", &args);
    for phase in ["first entry", "backedge"] {
        let headers: std::collections::HashSet<_> = output
            .lines()
            .filter_map(|line| line.split_once("loop contracts(bb"))
            .filter_map(|(_, clause)| clause.split_once(&format!(", {phase}) ValidNum(")))
            .map(|(header, _)| header)
            .collect();
        assert_eq!(headers.len(), 2, "{output}");
    }

    for (case, source, clause) in [
        (
            "invalid_operand",
            include_str!("../verify_units/loop_annotations/invalid_operand/src/lib.rs"),
            "invariant(i * 2 <= 4)",
        ),
        (
            "misplaced_annotation",
            include_str!("../verify_units/loop_annotations/misplaced_annotation/src/lib.rs"),
            "invariant(i == 0)",
        ),
    ] {
        let output = run_loop_case(case, &args);
        if case == "invalid_operand" {
            assert_contain(&output, "expected @loop_entry");
            assert_contain(&output, "mem equality requires matching ranges");
            let old = source.find("ensures(Swapped").unwrap();
            let line = source[..old].lines().count();
            assert_contain(&output, &format!("path src/lib.rs:{line}:"));
        }
        let line = source[..source.find(clause).unwrap()].lines().count();
        assert_contain(&output, &format!("path src/lib.rs:{line}:"));
    }
}

#[test]
fn loop_invariant_init_operands() {
    let output = INITIALIZE.as_str();
    assert_not_contain(output, "could not bind loop");
    assert_contain(output, "Assumed or unproved loop contracts: none");
    for function in [
        "initialize_while_then_use",
        "initialize_range_then_use",
        "initialize_range_then_use_auto",
        "initialize_range_manual",
        "initialize_while_assign",
        "initialize_range_manual_assign",
        "initialize_iter_mut_assign",
        "initialize_iter_mut_write_then_use",
        "initialize_branch_iterator_then_use",
        "initialize_nested_iterator_then_use",
    ] {
        assert_function_result(output, function, "SOUND");
        let proof = extract_block_after(output, &format!("function: {function}"));
        assert_contain(proof, "proved loop exit");
        assert_contain(proof, "loop contract proof: SOUND");
        if function == "initialize_while_then_use" {
            assert_contain(proof, "symbolic loop induction");
        }
        if matches!(
            function,
            "initialize_range_manual"
                | "initialize_range_manual_assign"
                | "initialize_range_then_use_auto"
        ) {
            assert_contain(proof, "symbolic iterator induction");
        }
        if function == "initialize_iter_mut_write_then_use" {
            assert_contain(proof, "induction) Init::<u32>(buf,");
        }
        if matches!(function, "initialize_while_then_use" | "initialize_range_then_use") {
            assert_contain(proof, "normal exit) Init::<u32>(buf,");
        }
        assert_contain(proof, "Init | Proved");
        assert_not_contain(proof, "Init | Unknown");
        assert_not_contain(proof, "Init | Failed");
    }
    let raw_write = extract_block_after(output, "function: initialize_ptr_write");
    assert_contain(raw_write, "loop contract proof: SOUND");
    assert_contain(raw_write, "Init | Proved");
    assert_not_contain(raw_write, "Init | Unknown");
    let wrapped_write = extract_block_after(output, "function: initialize_ptr_wrapper");
    assert_function_result(output, "initialize_ptr_wrapper", "SOUND");
    assert_contain(wrapped_write, "Init | Proved");
    assert_not_contain(wrapped_write, "Init | Unknown");
}

#[test]
fn loop_induction_survives_unrecognized_neighbor() {
    let output = run_loop_case("multi_loop_fallback", CMD_VERIFY_STANDARD);
    let proof = extract_block_after(&output, "function: initialize_then_count");
    assert_contain(proof, "loop contract proof: UNKNOWN");
    assert_contain(proof, "symbolic iterator induction");
    assert_contain(proof, "Init | Proved");
}

#[test]
fn loop_invariant_init_iter_mut_requires_the_correct_write() {
    let output = run_loop_case(
        "initialize_negative",
        &["verify", "--mode", "targeted", "--array-length-limit", "2"],
    );
    assert_function_result(&output, "early_break_while_then_use", "UNSOUND");
    let broken_exit = extract_block_after(&output, "function: early_break_while_then_use");
    assert_contain(broken_exit, "normal exit) Init::<u32>(buf,");
    assert_contain(broken_exit, "Init | Failed");
    assert_function_result(&output, "early_break_range", "UNKNOWN");
    let broken_range = extract_block_after(&output, "function: early_break_range");
    assert_contain(broken_range, "normal exit) Init::<u32>(buf,");
    assert_contain(broken_range, "Init | Unknown");
    assert_function_result(&output, "early_break_range_manual", "UNKNOWN");
    let manual_break = extract_block_after(&output, "function: early_break_range_manual");
    assert_contain(manual_break, "normal exit) Init::<u32>(buf,");
    assert_contain(manual_break, "Init | Unknown");
    assert_function_result(&output, "shorten_range_manual", "UNKNOWN");
    let shortened = extract_block_after(&output, "function: shorten_range_manual");
    assert_contain(shortened, "normal exit) Init::<u32>(buf,");
    assert_contain(shortened, "Init | Unknown");
    let skipped_iter = extract_block_after(&output, "function: skip_iter_mut_assign_then_use");
    assert_contain(skipped_iter, "loop contract proof: UNKNOWN");
    assert_contain(skipped_iter, "Init | Unknown");
    let skipped_call = extract_block_after(&output, "function: skip_iter_mut_write_then_use");
    assert_contain(skipped_call, "loop contract proof: UNKNOWN");
    let clobbered = extract_block_after(&output, "function: clobber_other_iter_mut_assign");
    assert_not_contain(clobbered, "result: SOUND");
    let cross_loop =
        extract_block_after(&output, "function: another_loop_tracks_the_written_buffer");
    assert_not_contain(cross_loop, "result: SOUND");
    assert_contain(cross_loop, "Init | Unknown");
    let skipped_other = extract_block_after(&output, "function: two_buffers_skip_second_write");
    assert_not_contain(skipped_other, "result: SOUND");
    let unknown_value = extract_block_after(&output, "function: unknown_iter_mut_assign_then_use");
    assert_contain(unknown_value, "loop contract proof: UNKNOWN");
    for function in [
        "skip_while",
        "write_other_while",
        "first_only_while",
        "memory_gate_while",
        "skip_range",
        "skip_range_manual",
        "uninit_range_manual",
        "uninit_iter_mut_assign",
        "unknown_value_range_manual",
        "first_only_range",
        "memory_gate_range",
    ] {
        assert_function_result(&output, function, "UNKNOWN");
        assert_contain(
            &output,
            &format!("{function} (proof: UNKNOWN, assumed: no)"),
        );
    }
    for function in [
        "skip_first",
        "write_other",
        "write_other_wrapper",
        "clear_earlier_slot",
        "corrupt_prefix",
        "overwrite_with_uninit",
        "custom_iterator_changes_config",
    ] {
        assert_function_result(&output, function, "UNKNOWN");
        let proof = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(proof, "Init | Unknown");
        assert_contain(&output, &format!("{function} (proof: UNKNOWN, assumed: no)"));
    }
    // A later use of the buffer has its own verdict, separate from the loop proof.
    for function in [
        "write_other_ptr",
        "custom_iterator_skips_slots_then_use",
        "custom_iterator_skips_forwarded_slot",
        "custom_iterator_stops_early_then_use",
    ] {
        let proof = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(proof, "Init | Unknown");
        assert_contain(proof, "loop contract proof: UNKNOWN");
        assert_contain(&output, &format!("{function} (proof: UNKNOWN, assumed: no)"));
        assert_not_contain(proof, "result: SOUND");
    }
    let stopped = "custom_iterator_stops_early_then_use";
    assert_function_result(&output, stopped, "UNSOUND");
    let proof = extract_block_after(&output, &format!("function: {stopped}"));
    assert_contain(proof, "Init | Failed");
}

fn assert_proved_init_summary(output: &str, function: &str, verdict: &str) {
    assert_function_result(output, function, verdict);
    let proof = extract_block_after(output, &format!("function: {function}"));
    assert_contain(proof, "proved loop exit");
    assert_contain(proof, "Init | Proved");
    assert_contain(proof, "loop contract proof: SOUND");
    assert_not_contain(proof, "with assumed loop contract");
}

#[test]
fn loop_inferred_init_summary() {
    let buffer = run_loop_case("full_buffer", CMD_VERIFY_STANDARD);
    assert_proved_init_summary(&buffer, "full_buffer", "SOUND");

    let function = "overwritten_after_summary";
    let output = run_loop_case(function, CMD_VERIFY_STANDARD);
    let partial = extract_block_after(&output, &format!("function: {function}"));
    assert_contain(partial, "proved loop exit");
    assert_contain(partial, "Init | Unknown");
}

#[test]
fn loop_dynamic_slice_iter_mut_init() {
    assert_proved_init_summary(
        FULL_SLICE.as_str(),
        "full_slice_iter_mut",
        "LIKELY SOUND (with loop bound)",
    );
}

#[test]
fn loop_deep_slice_metadata_forwarding() {
    // The call uses a summary, while the function-exit invariant still unrolls the loop.
    assert_proved_init_summary(
        FULL_SLICE.as_str(),
        "full_slice_deep_metadata",
        "LIKELY SOUND (with loop bound)",
    );
}

#[test]
fn loop_invariant_initializes_two_buffers() {
    let output = INITIALIZE.as_str();
    assert_function_result(output, "initialize_two_buffers", "SOUND");
    let proof = extract_block_after(output, "function: initialize_two_buffers");
    assert_contain(proof, "proved loop exit");
    assert_contain(proof, "loop contract proof: SOUND");
    assert_not_contain(proof, "Init | Unknown");
}

#[test]
fn loop_invariant_iterator_forwarding() {
    let output = INITIALIZE.as_str();
    for function in [
        "initialize_nested_wrappers_then_use",
        "initialize_deep_calls_then_use",
    ] {
        assert_function_result(output, function, "SOUND");
        let proof = extract_block_after(output, &format!("function: {function}"));
        assert_contain(proof, "proved loop exit");
        assert_contain(proof, "loop contract proof: SOUND");
        assert_contain(proof, "Init | Proved");
        assert_not_contain(proof, "Init | Unknown");
        assert_not_contain(proof, "Init | Failed");
    }
}

#[test]
fn loop_invariant_init_summary() {
    let overwrite = "read_after_previous_overwrite";
    let output = run_loop_case(overwrite, CMD_VERIFY_STANDARD);
    assert_function_result(&output, overwrite, "UNSOUND");
    assert_contain(&output, "Init | Failed");
    let proof = extract_block_after(&output, &format!("function: {overwrite}"));
    assert_not_contain(proof, "assumed invariant");
    assert_contain(proof, "Init | Unknown");
    assert_contain(
        &output,
        "read_after_previous_overwrite (proof: UNKNOWN, assumed: no)",
    );
    assert_contain(&output, "Init::<u32>(buf, 3): Unknown");

    let output = run_loop_case("rebound_buffer", CMD_VERIFY_STANDARD);
    let rebound = extract_block_after(&output, "function: rebound_buffer");
    assert_not_contain(rebound, "assumed invariant");
    assert_contain(rebound, "Init |");
}

#[test]
fn loop_inferred_facts_on_break_exits() {
    for (case, function) in [
        ("multi_exit_condition_or_break", "condition_or_break"),
        ("two_breaks", "two_breaks"),
    ] {
        let output = run_loop_case(case, CMD_VERIFY_STANDARD);
        assert_function_result(&output, function, "SOUND");
        let proof = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(proof, "proved loop exit");
        assert_not_contain(proof, "with assumed loop contract");
        assert_contain(proof, "ValidNum | Proved");
    }
}

#[test]
fn verify_independent_loop_contracts() {
    let correct = "condition_or_break";
    let output = run_loop_case("induction_condition_or_break", &["verify"]);
    assert_function_result(&output, correct, "SOUND");
    let proof = extract_block_after(&output, &format!("function: {correct}"));
    for phase in ["first entry", "backedge", "normal exit"] {
        assert_contain(proof, phase);
    }
    assert_not_contain(proof, "assumed loop contract");

    let bad_entry = "false_on_entry";
    let output = run_loop_case(bad_entry, &["verify"]);
    assert_function_result(&output, bad_entry, "UNSOUND");
    assert_contain(&output, "false_on_entry (proof: UNSOUND, assumed: no)");
    let proof = extract_block_after(&output, &format!("function: {bad_entry}"));
    assert_contain(proof, "first entry");
    assert_contain(proof, "ValidNum | Failed");

    for (function, phase) in [
        ("false_on_backedge", "backedge"),
        ("false_on_continue", "backedge"),
    ] {
        let output = run_loop_case(function, &["verify"]);
        assert_function_result(&output, function, "UNKNOWN");
        let proof = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(proof, phase);
        assert_contain(proof, "obligation does not follow from the loop invariant");
    }
    let output = run_loop_case("false_on_break", &["verify"]);
    assert_function_result(&output, "break_without_ensures", "SOUND");
    assert_function_result(&output, "false_on_break", "UNKNOWN");
    let proof = extract_block_after(&output, "function: false_on_break");
    assert_contain(proof, "normal exit) ValidNum(i == 3)");
    assert_contain(proof, "could not prove the loop exit condition");
    let output = run_loop_case("malformed_contract", &["verify"]);
    assert_function_result(&output, "malformed_contract", "UNKNOWN");
    assert_contain(&output, "malformed_contract (proof: UNKNOWN, assumed: no)");

    let limited = run_loop_case(
        "induction_condition_or_break",
        &["verify", "--path-limit", "1"],
    );
    assert_function_result(&limited, correct, "SOUND");
    assert_not_contain(&limited, "normal exit");

    let refuted = "refuted_assumption";
    let output = run_loop_case(refuted, &["verify"]);
    assert_function_result(&output, refuted, "UNSOUND");
    let proof = extract_block_after(&output, &format!("function: {refuted}"));
    assert_contain(proof, "unsafe checkpoint:");
    assert_not_contain(proof, "assumed invariant");
}

#[test]
fn verify_loop_init_contracts() {
    for function in ["extend_caller_prefix", "read_then_append"] {
        let output = run_loop_case(function, CMD_VERIFY_STANDARD);
        assert_function_result(&output, function, "SOUND");
        let proof = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(proof, "loop contract proof: SOUND");
        assert_contain(proof, "proved loop exit");
        assert_not_contain(proof, "with assumed loop contract");
        if function == "read_then_append" {
            assert_not_contain(proof, "loop bound");
            for (callee, reason) in [
                ("assume_init_ref", "proved invariant"),
                ("require_array", "proved loop exit"),
            ] {
                let checkpoint = proof
                    .split("unsafe checkpoint:")
                    .skip(1)
                    .find(|block| block.lines().next().is_some_and(|line| line.contains(callee)))
                    .unwrap_or_else(|| panic!("missing checkpoint for {callee}\n{proof}"));
                assert_contain(checkpoint, reason);
                assert_contain(checkpoint, "Init | Proved");
            }
        }
    }

    for function in ["skip_write", "overwrite_prefix"] {
        let output = run_loop_case(function, CMD_VERIFY_STANDARD);
        assert_function_result(&output, function, "UNKNOWN");
        assert_contain(&output, "loop contract proof: UNKNOWN");
        assert_contain(
            &output,
            "the initialized prefix does not cover the loop obligation",
        );
    }

    let reading = "read_at_prefix_end";
    let output = run_loop_case(reading, CMD_VERIFY_STANDARD);
    assert_function_result(&output, reading, "UNKNOWN");
    let proof = extract_block_after(&output, &format!("function: {reading}"));
    assert_contain(proof, "loop read is not covered by the initialized prefix");
    assert_contain(proof, "Init | Proved");
    assert_not_contain(proof, "Init | Failed");
    assert_not_contain(proof, "assumed invariant");
    assert_not_contain(proof, "proved invariant");
}

#[test]
fn loop_disjoint_indices_symbolic_return() {
    let output = run_loop_case("get_disjoint_unchecked_mut", CMD_VERIFY_STANDARD);
    assert_contain(&output, "Collected 1 function targets");
    assert_contain(&output, "[1/1] Verifying get_disjoint_unchecked_mut");
    assert_function_result(&output, "get_disjoint_unchecked_mut", "SOUND");
    assert_contain(&output, "symbolic reference array");
    assert_contain(&output, "initialized array prefix");
    assert_contain(&output, "NonOverlap | Proved");
    assert_contain(&output, "Assumed or unproved loop contracts: none");
    let lines: Vec<_> = output
        .lines()
        .filter(|line| {
            line.contains("[rapx::verify] [") && line.contains("get_disjoint_unchecked_mut")
        })
        .collect();
    assert_eq!(lines.len(), 1, "{output}");
    let (_, duration) = lines[0]
        .split_once("Verifying get_disjoint_unchecked_mut (")
        .unwrap();
    let (seconds, _) = duration.split_once("s)").unwrap();
    assert!(seconds.parse::<f64>().unwrap() >= 0.0);
    assert_not_contain(&output, "Still working on");
}

#[test]
fn loop_invariant_symbolic_range() {
    let output = run_loop_case(
        "get_disjoint_unchecked_mut",
        &["verify", "--mode", "targeted", "--array-length-limit", "2"],
    );
    assert_contain(&output, "Collected 1 function targets");
    assert_contain(&output, "[1/1] Verifying get_disjoint_unchecked_mut");
    assert_function_result(
        &output,
        "get_disjoint_unchecked_mut",
        "LIKELY SOUND (with loop bound, array length limit)",
    );
    for n in 0..=2 {
        assert_contain(
            &output,
            &format!("Verifying get_disjoint_unchecked_mut (N = {n})"),
        );
    }
    // All concrete lengths contribute a single verdict. The invariant is proved.
    let (_, summary) = output.split_once(VERIFY_SUMMARY).unwrap();
    assert_contain(
        summary,
        "Targets: 1, SOUND: 0, LIKELY SOUND: 1, UNSOUND: 0, UNKNOWN: 0",
    );
    assert_contain(
        summary,
        "get_disjoint_unchecked_mut (loop bound, array length limit)",
    );
    assert_contain(summary, "Assumed or unproved loop contracts: none");
    assert_not_contain(summary, "result: ");
    let checkpoint = |name: &str| {
        output
            .split("unsafe checkpoint:")
            .skip(1)
            .find(|block| block.lines().next().is_some_and(|line| line.contains(name)))
            .unwrap_or_else(|| panic!("missing {name}\n{output}"))
    };
    let proved = "symbolic index, proved invariant";
    for name in ["::get_unchecked (", "::add ("] {
        let block = checkpoint(name);
        assert_contain(block, proved);
        assert_contain(block, "InBound | Proved");
    }
    // A numeric bound alone cannot establish initialization on loop exit.
    let exit = checkpoint("::assume_init (");
    assert_not_contain(exit, proved);
    assert_contain(exit, "Init | Proved");
}

#[test]
fn loop_exit_effect_with_deeper_repeat() {
    let output = run_loop_case(
        "delayed_loop_write",
        &["verify", "--mode", "targeted", "--postfix-repeat", "13", "--path-limit", "128"],
    );
    let checkpoints = output.split("--- loop contracts ---").next().unwrap();
    assert!(checkpoints.matches("path [").count() <= 128);
    assert_unproved_exclusive(&output, "delayed_loop_write", &["ValidNum"]);
}

#[test]
fn callee_loop_exit_is_summarized() {
    let output = EXACT_LOOP_EXIT.as_str();
    for function in [
        "callee_loop_exit",
        "callee_loop_initializes_buffer",
        "callee_tail_count",
    ] {
        assert_function_result(output, function, "SOUND");
        let proof = extract_block_after(output, &format!("function: {function}"));
        assert_contain(proof, "proved loop exit");
        assert_not_contain(proof, "loop bound");
    }
    let early = extract_block_after(output, "function: callee_early_return");
    assert_contain(early, "with loop bound");
    assert_not_contain(early, "proved loop exit");
}

#[test]
fn loop_invariant_runtime_range_bound() {
    let output = EXACT_LOOP_EXIT.as_str();
    assert_function_result(output, "range_runtime_bound", "SOUND");
    assert_function_result(output, "nonzero_preserves_chunk_count", "SOUND");
    let stable = extract_block_after(output, "function: range_runtime_bound");
    assert_contain(stable, "range initialization");
    assert_contain(stable, "range iterator step");

    let changed = extract_block_after(output, "function: range_bound_changes");
    assert_contain(changed, "loop contracts");
    assert_not_contain(changed, "range iterator step");
}

#[test]
fn loop_proves_requested_chunk_exchange_from_mir() {
    let output = EXACT_LOOP_EXIT.as_str();
    let copied = extract_block_after(output, "function: copied_chunks");
    assert_contain(copied, "mem equality | Proved");
    let false_entry = extract_block_after(output, "function: false_entry");
    assert_contain(false_entry, "mem equality is not established at loop entry");
    assert_not_contain(false_entry, "mem equality | Proved");
    let exchanged = extract_block_after(output, "function: exchanged_chunks");
    assert_contain(exchanged, "mem equality | Proved");
    let incomplete = extract_block_after(output, "function: incomplete_exchange");
    assert_contain(incomplete, "mem equality is not preserved on the backedge");
    assert_not_contain(incomplete, "mem equality | Proved");
    let overwritten = extract_block_after(output, "function: overwritten_chunks");
    assert_contain(overwritten, "mem equality is not preserved on the backedge");
    assert_not_contain(overwritten, "mem equality | Proved");
    let overlap = extract_block_after(output, "function: potentially_overlapping_chunks");
    assert_contain(overlap, "mem needs disjoint chunk ranges");
    assert_not_contain(overlap, "mem equality | Proved");
    let caller = extract_block_after(output, "function: caller_exchanges_bytes");
    assert_function_result(output, "caller_exchanges_bytes", "SOUND");
    assert_contain(caller, "proved loop exit");
    assert_not_contain(caller, "with loop bound");
    assert_function_result(output, "caller_exchanges_prefix_and_last", "SOUND");
    let in_parts = extract_block_after(output, "function: caller_exchanges_prefix_and_last");
    assert_contain(in_parts, "proved loop exit");
    assert_not_contain(in_parts, "with loop bound");
    let overwrite = extract_block_after(output, "function: caller_overwrites_between_exchanges");
    assert_contain(overwrite, "with loop bound");
    assert_not_contain(overwrite, "proved loop exit");
}

#[test]
fn loop_checks_marked_break_exits_separately() {
    let output = EXACT_LOOP_EXIT.as_str();
    let correct = extract_block_after(output, "function: distinct_loop_exits");
    assert_contain(correct, "break exit) ValidNum(i == 0)");
    assert_contain(correct, "break exit) ValidNum(i == 1)");
    assert_contain(correct, "default exit) ValidNum(i == rounds)");
    assert_contain(correct, "loop contract proof: SOUND");
    let incorrect = extract_block_after(output, "function: incorrect_break_exit");
    assert_contain(incorrect, "break exit) ValidNum(i == 1)");
    assert_not_contain(incorrect, "loop contract proof: SOUND");
    assert_function_result(output, "use_distinct_loop_exits", "SOUND");
    let after = extract_block_after(output, "function: use_distinct_loop_exits");
    assert_contain(after, "proved loop exit");
    let iterator = extract_block_after(output, "function: iterator_break_or_exhaustion");
    assert_function_result(output, "iterator_break_or_exhaustion", "SOUND");
    assert_contain(iterator, "break exit) ValidNum(value == 1)");
    assert_contain(iterator, "default exit) ValidNum(value == 0)");
    assert_function_result(output, "break_returns_option", "SOUND");
    let option = extract_block_after(output, "function: break_returns_option");
    for callee in ["require_before", "require_equal"] {
        let checkpoint = option
            .split("unsafe checkpoint:")
            .find(|block| {
                block
                    .lines()
                    .next()
                    .is_some_and(|line| line.contains(callee))
            })
            .unwrap_or_else(|| panic!("missing {callee}\n{option}"));
        assert_contain(checkpoint, "proved loop exit");
    }
    assert_not_contain(option, "with loop bound");
    assert_function_result(output, "break_returns_scalar", "SOUND");
    let scalar = extract_block_after(output, "function: break_returns_scalar");
    assert_contain(scalar, "proved loop exit");
}

#[test]
fn loop_exit_effect_with_auto_repeat() {
    let output = run_loop_case("delayed_loop_write", CMD_VERIFY_STANDARD);
    assert_function_result(&output, "delayed_loop_write", "UNKNOWN");
    let delayed = extract_block_after(&output, "function: delayed_loop_write");
    assert_contain(delayed, "proved loop exit");
    assert_not_contain(delayed, "ValidNum | Failed");

    let exact = "exact_loop_exit";
    let output = EXACT_LOOP_EXIT.as_str();
    assert_function_result(output, exact, "SOUND");
    let exact_proof = extract_block_after(output, &format!("function: {exact}"));
    assert_contain(exact_proof, "proved loop exit");
    assert_not_contain(exact_proof, "with assumed loop contract");
    assert_contain(exact_proof, "normal exit) ValidNum(i >= rounds)");
    assert_function_result(output, "unproved_loop_exit", "UNKNOWN");
    let unproved = extract_block_after(output, "function: unproved_loop_exit");
    assert_contain(unproved, "could not prove the loop exit condition");

    for (name, verdict) in [
        ("check_inside_loop", "LIKELY SOUND (with loop bound)"),
        ("check_before_loop_effect", "SOUND"),
    ] {
        let output = run_loop_case(name, CMD_VERIFY_STANDARD);
        assert_function_result(&output, name, verdict);
        let block = extract_block_after(&output, &format!("function: {name}"));
        assert_contain(block, "proved invariant");
        assert_contain(block, "ValidNum | Proved");
    }

    let output = run_loop_case("loop_effect_before_check", CMD_VERIFY_STANDARD);
    let effect_before_check = extract_block_after(&output, "function: loop_effect_before_check");
    assert_not_contain(effect_before_check, "assumed invariant");
    assert_contain(effect_before_check, "ValidNum | Failed");
}

#[test]
fn loop_slice_permutation_preserves_initialization_only() {
    let output = EXACT_LOOP_EXIT.as_str();
    for name in ["permute_prefixes", "permute_three"] {
        assert_function_result(output, name, "SOUND");
        let proof = extract_block_after(output, &format!("function: {name}"));
        assert_contain(proof, "proved loop exit");
        assert_contain(proof, "Init::<u32>(a, a.len()) | Proved");
        assert_contain(proof, "Init::<u32>(b, b.len()) | Proved");
    }
    let extra = extract_block_after(output, "function: permutation_extra_store");
    assert_contain(extra, "with loop bound");
    assert_not_contain(extra, "proved loop exit");
    for name in ["permutation_invalidates_values", "third_input_changes"] {
        let changed = extract_block_after(output, &format!("function: {name}"));
        assert_not_contain(changed, "result: SOUND");
        assert_contain(changed, "ValidNum | Failed");
    }
}

#[test]
fn loop_cursor_copy_and_enclosing_block() {
    let output = EXACT_LOOP_EXIT.as_str();
    // The cursors start equal. The checkpoint becomes reachable only after
    // a backedge, when the old temporary must no longer constrain read.
    let cursor = extract_block_after(output, "function: cursor_after_backedge");
    assert_contain(cursor, "require_at_most");
    assert_contain(cursor, "ValidNum | Proved");
    let enclosed = extract_block_after(output, "function: enclosed_loop_exit");
    assert_contain(enclosed, "loop contract proof: SOUND");
    assert_contain(enclosed, "proved loop exit");
    assert_function_result(output, "enclosed_loop_exit", "SOUND");
}

#[test]
fn mutable_slice_iteration_checks_all_borrows() {
    let output = EXACT_LOOP_EXIT.as_str();
    assert_function_result(output, "compact_by", "SOUND");
    let proof = extract_block_after(output, "function: compact_by");
    assert_eq!(proof.matches("unsafe checkpoint:").count(), 7, "{proof}");
    assert_eq!(proof.matches("proved invariant at").count(), 7, "{proof}");
    assert_contain(proof, "loop contract proof: SOUND");
    assert_contain(proof, "[hazard] Alias | Proved");
    for (name, count) in [("visit_if", 2), ("swap_matching", 4)] {
        assert_function_result(output, name, "SOUND");
        let block = extract_block_after(output, &format!("function: {name}"));
        assert_eq!(
            block.matches("unsafe checkpoint:").count(),
            count,
            "{block}"
        );
        assert_eq!(
            block.matches("proved invariant at").count(),
            count,
            "{block}"
        );
    }
    for name in [
        "cursor_with_element_store",
        "carried_pointer",
        "mixed_callback_origins",
    ] {
        let block = extract_block_after(output, &format!("function: {name}"));
        assert_not_contain(block, "proved invariant at");
        assert_contain(block, "with loop bound");
    }
}

#[test]
fn loop_nested_scalar_induction() {
    let output = EXACT_LOOP_EXIT.as_str();
    let valid = extract_block_after(output, "function: nested_scalar_bounds");
    assert_contain(valid, "scalar induction");
    assert_function_result(output, "nested_scalar_bounds", "SOUND");
    let changed = extract_block_after(output, "function: nested_scalar_changed");
    assert_function_result(output, "nested_scalar_changed", "UNKNOWN");
    assert_not_contain(changed, "scalar induction");
}

#[test]
fn loop_callee_bounds_require_all_call_paths() {
    let output = EXACT_LOOP_EXIT.as_str();
    assert_contain(output, "split_at_checked_sum -> split_cursors (entry ");
    assert_not_contain(output, "split_at_unknown_sum -> split_cursors (entry ");
    assert_function_result(output, "split_at_unknown_sum", "UNSOUND");
    // One caller, two distinct calls to the same forwarding function.
    assert_eq!(
        output
            .matches("split_at_distinct_sites -> split_cursors (entry ")
            .count(),
        1
    );
    assert_function_result(output, "split_at_distinct_sites", "UNSOUND");
}

#[test]
fn loop_caller_context_preserves_only_stable_relations() {
    let output = EXACT_LOOP_EXIT.as_str();
    assert_contain(output, " ordered_arguments -> advance_between (entry ");
    assert_not_contain(output, "unordered_arguments -> advance_between (entry ");
    assert_contain(output, "bounded_count -> countdown (entry ");
    assert_not_contain(output, "invalidated_bound -> growing_count (entry ");
}

#[test]
fn loop_range_permutation_checks_disjointness_and_restoration() {
    let output = EXACT_LOOP_EXIT.as_str();
    // The helpers deliberately lack safety contracts. Verify the effect
    // at the following checkpoint independently of the unsafe call itself.
    for name in ["blocks", "whole_words"] {
        let valid = extract_block_after(output, &format!("function: check_{name}"));
        assert_contain(valid, "proved loop exit");
        assert_contain(valid, "Init | Proved");
        assert_contain(valid, "missing safety contract: exchange_blocks");
    }
    for name in ["check_cycle_restore", "check_cycle_nested"] {
        assert_function_result(output, name, "SOUND");
        let proof = extract_block_after(output, &format!("function: {name}"));
        assert_contain(proof, "proved loop exit");
        assert_contain(proof, "Init | Proved");
    }
    for name in [
        "overlap",
        "expanding",
        "partial_words",
        "cycle_empty_replace",
        "cycle_wrong_slot",
        "cycle_unfilled",
    ] {
        let invalid = extract_block_after(output, &format!("function: check_{name}"));
        assert!(
            invalid.contains("result: UNKNOWN") || invalid.contains("result: UNSOUND"),
            "{invalid}"
        );
        assert_contain(invalid, "require_at_most");
        assert_not_contain(invalid, "proved loop exit");
        let caller = format!("check_{name} -> ");
        assert!(
            !output.lines().any(|line| {
                line.contains(&caller) && line.contains("proved range permutation")
            })
        );
    }
}

#[test]
fn loop_unreachable_entry_requires_every_prefix_to_be_refuted() {
    let output = EXACT_LOOP_EXIT.as_str();
    assert_contain(
        output,
        "excluded_countdown refuted every incoming path to countdown",
    );
    assert_function_result(output, "excluded_countdown", "SOUND");
    assert_not_contain(output, "mixed_countdown refuted every incoming path");
    assert_function_result(output, "mixed_countdown", "UNSOUND");
}

#[test]
fn loop_word_copy_requires_whole_elements() {
    let output = EXACT_LOOP_EXIT.as_str();
    assert_function_result(output, "copy_whole_words", "SOUND");
    assert_function_result(output, "copy_generic_words", "SOUND");
    assert_function_result(output, "copy_words_via_scratch", "SOUND");
    for name in ["copy_shifted_words", "copy_partial_words"] {
        let block = extract_block_after(output, &format!("function: {name}"));
        assert_contain(block, "CopyMemory target unavailable");
        assert_function_result(output, name, "UNKNOWN");
    }
}
