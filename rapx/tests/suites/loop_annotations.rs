const LOOP_VERIFY_TARGETED: &[&str] = &["verify", "--mode", "targeted"];

fn loop_fixture(case: &str) -> String {
    format!("verify_units/loop_annotations/{case}")
}

fn run_loop_case(case: &str, args: &[&str]) -> String {
    run_with_args(&loop_fixture(case), args)
}

#[test]
fn loop_reference_array_return() {
    let output = run_loop_case(
        "reference_array_return",
        &["verify", "--mode", "targeted", "--", "--release"],
    );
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
fn loop_annotations_by_header() {
    let args = [
        "verify",
        "--mode",
        "targeted",
        "--debug-contracts",
        "--array-length-limit",
        "2",
    ];
    let output = run_loop_case("count_up_and_down", &args);
    // The first loop has two invariant predicates, the second has one.
    assert_contain(&output, "method: count_up_and_down");
    assert_eq!(output.matches("[Loop Annotations]").count(), 1, "{output}");
    assert_contain(&output, "|- Loop ");
    assert_contain(&output, "`- Loop ");
    let heads: Vec<_> = output.split("- Loop ").skip(1).collect();
    assert_eq!(heads.len(), 2, "{output}");
    let mut seen = std::collections::HashSet::new();
    for head in &heads {
        let shape = head.lines().next().unwrap();
        let (header, nodes) = shape.strip_suffix(')').unwrap().split_once(" (").unwrap();
        let header = header.parse::<usize>().unwrap();
        let blocks: Vec<_> = nodes
            .split(',')
            .map(|n| n.parse::<usize>().unwrap())
            .collect();
        assert!(blocks.contains(&header), "{head}");
        assert!(blocks.windows(2).all(|pair| pair[0] < pair[1]), "{head}");
        // These two sequential loops have disjoint sets of basic blocks.
        assert!(blocks.into_iter().all(|bb| seen.insert(bb)), "{output}");
    }
    assert_contain(
        heads[0],
        "rapx::loops::invariant(0 <= i, ValidNum(i <= limit))",
    );
    assert_contain(heads[1], "rapx::loops::invariant(i >= 0)");

    let exchange = run_loop_case("exact_loop_exit", &args);
    assert_contain(&exchange, "mem(x, 0..i) == mem(y, 0..i)@loop_entry");
    assert_contain(&exchange, "rapx::loops::exit()");

    // Point to the rejected attribute, including on a function without a verify target.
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
            assert_contain(
                &output,
                &format!("invalid loop annotation at src/lib.rs:{line}:"),
            );
        }
        let line = source[..source.find(clause).unwrap()].lines().count();
        assert_contain(
            &output,
            &format!("invalid loop annotation at src/lib.rs:{line}:"),
        );
    }
}

#[test]
fn loop_invariant_init_operands() {
    let output = run_loop_case(
        "initialize",
        &[
            "verify",
            "--mode",
            "targeted",
            "--debug-contracts",
            "--array-length-limit",
            "2",
        ],
    );
    assert_not_contain(&output, "invalid loop annotation");
    assert_contain(&output, "method: initialize");
    assert_contain(&output, "[Loop Annotations]");
    assert_contain(&output, "Init(buf, u32, _i)");
    assert_not_contain(&output, "MIR bindings:");
}

#[test]
fn loop_inferred_init_summary() {
    for (function, verdict) in [
        ("full_buffer", "SOUND"),
        // The call uses a summary, while the function-exit invariant still unrolls the loop.
        ("full_slice", "LIKELY SOUND (with loop bound)"),
    ] {
        let output = run_loop_case(function, LOOP_VERIFY_TARGETED);
        assert_function_result(&output, function, verdict);
        let full = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(full, "proved loop exit");
        assert_contain(full, "Init | Proved");
        assert_contain(full, "loop contract proof: SOUND");
        assert_not_contain(full, "with assumed loop contract");
    }

    let function = "overwritten_after_summary";
    let output = run_loop_case(function, LOOP_VERIFY_TARGETED);
    let partial = extract_block_after(&output, &format!("function: {function}"));
    assert_contain(partial, "proved loop exit");
    assert_contain(partial, "Init | Unknown");
}

#[test]
fn loop_invariant_init_summary() {
    let previous = "read_previous_iteration";
    let output = run_loop_case(previous, LOOP_VERIFY_TARGETED);
    assert_function_result(&output, previous, "SOUND");
    let proof = extract_block_after(&output, &format!("function: {previous}"));
    assert_contain(proof, "proved invariant");
    assert_not_contain(proof, "with assumed loop contract");
    assert_not_contain(proof, "loop bound");
    assert_contain(proof, "Init | Proved");

    let overwrite = "read_after_previous_overwrite";
    let output = run_loop_case(overwrite, LOOP_VERIFY_TARGETED);
    assert_function_result(&output, overwrite, "UNKNOWN");
    let proof = extract_block_after(&output, &format!("function: {overwrite}"));
    assert_contain(proof, "assumed invariant");
    assert_contain(proof, "Init | Unknown");
    assert_contain(
        &output,
        "read_after_previous_overwrite (proof: UNKNOWN, assumed: yes)",
    );
    assert_contain(&output, "Init(buf, u32, 3): Unknown");

    let output = run_loop_case("rebound_buffer", LOOP_VERIFY_TARGETED);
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
        let output = run_loop_case(case, LOOP_VERIFY_TARGETED);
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
    assert_contain(proof, "normal exit) ValidNum(mut i == 3)");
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
    for function in [
        "certified_array",
        "extend_caller_prefix",
        "read_then_append",
    ] {
        let output = run_loop_case(function, LOOP_VERIFY_TARGETED);
        assert_successful_verdict(&output, function);
        let proof = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(proof, "loop contract proof: SOUND");
        assert_contain(proof, "proved loop exit");
        assert_not_contain(proof, "with assumed loop contract");
    }

    for function in ["skip_write", "overwrite_prefix"] {
        let output = run_loop_case(function, LOOP_VERIFY_TARGETED);
        assert_function_result(&output, function, "UNKNOWN");
        assert_contain(
            &output,
            "the initialized prefix does not cover the loop obligation",
        );
    }

    let reading = "read_at_prefix_end";
    let output = run_loop_case(reading, LOOP_VERIFY_TARGETED);
    assert_function_result(&output, reading, "UNKNOWN");
    let proof = extract_block_after(&output, &format!("function: {reading}"));
    assert_contain(proof, "loop read is not covered by the initialized prefix");
    assert_contain(proof, "assumed invariant");
    assert_not_contain(proof, "proved invariant");
}

#[test]
fn loop_invariant_disjoint_indices() {
    let output = run_loop_case(
        "get_disjoint_unchecked_mut",
        &[
            "verify",
            "--mode",
            "targeted",
            "--debug-contracts",
            "--array-length-limit",
            "2",
        ],
    );
    assert_not_contain(&output, "invalid loop annotation");
    assert_not_contain(&output, VERIFY_SUMMARY);
    assert_contain(&output, "rapx::loops::invariant(i <= N)");
    assert_not_contain(&output, "operands:");

    let default = run_loop_case(
        "get_disjoint_unchecked_mut",
        &["verify", "--mode", "targeted", "--debug-contracts"],
    );
    for report in [&default, &output] {
        for line in [
            "method: get_disjoint_unchecked_mut",
            "Alive(return[i]) for i in 0..N",
            "forall i in 0..N: outlives(return[i], return)",
            "pairwise_disjoint(return)",
            "NonOverlap(return)",
            "[Unsafe Callees]",
            "[Loop Annotations]",
            "`- Loop ",
        ] {
            assert_eq!(report.matches(line).count(), 1, "{report}");
        }
        let (_, after_callees) = report.split_once("[Unsafe Callees]").unwrap();
        assert_contain(after_callees, "[Loop Annotations]");
        assert_not_contain(after_callees, "MIR blocks:");
        assert_not_contain(after_callees, "header bb");
        assert_not_contain(report, "loop annotations in ");
        assert_not_contain(report, "loop index at header:");
        assert_not_contain(report, "array length N:");
        assert_not_contain(report, "fallback values");
        assert_not_contain(report, "Alive(0)");
    }
}

#[test]
fn loop_disjoint_indices_symbolic_return() {
    let output = run_loop_case("get_disjoint_unchecked_mut", LOOP_VERIFY_TARGETED);
    assert_function_result(&output, "get_disjoint_unchecked_mut", "SOUND");
    assert_contain(&output, "symbolic reference array");
    assert_contain(&output, "initialized array prefix");
    assert_contain(&output, "NonOverlap | Proved");
    assert_contain(&output, "Assumed or unproved loop contracts: none");
    assert_eq!(
        output
            .matches("Verifying get_disjoint_unchecked_mut")
            .count(),
        1,
        "{output}"
    );
}

#[test]
fn loop_invariant_symbolic_range() {
    let output = run_loop_case(
        "get_disjoint_unchecked_mut",
        &["verify", "--mode", "targeted", "--array-length-limit", "2"],
    );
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
        &["verify", "--mode", "targeted", "--postfix-repeat", "13"],
    );
    assert_unproved_exclusive(&output, "delayed_loop_write", &["ValidNum"]);
}

#[test]
fn callee_loop_exit_is_summarized() {
    let output = run_loop_case("exact_loop_exit", LOOP_VERIFY_TARGETED);
    for function in ["callee_loop_exit", "callee_loop_initializes_buffer"] {
        assert_function_result(&output, function, "SOUND");
        let proof = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(proof, "proved loop exit");
        assert_not_contain(proof, "loop bound");
    }
}

#[test]
fn loop_invariant_runtime_range_bound() {
    let output = run_loop_case("exact_loop_exit", LOOP_VERIFY_TARGETED);
    assert_function_result(&output, "range_runtime_bound", "SOUND");
    assert_function_result(&output, "nonzero_preserves_chunk_count", "SOUND");
    let stable = extract_block_after(&output, "function: range_runtime_bound");
    assert_contain(stable, "range initialization");
    assert_contain(stable, "range iterator step");

    let changed = extract_block_after(&output, "function: range_bound_changes");
    assert_contain(changed, "loop contracts");
    assert_not_contain(changed, "range iterator step");
}

#[test]
fn loop_proves_requested_chunk_exchange_from_mir() {
    let output = run_loop_case(
        "exact_loop_exit",
        &["verify", "--mode", "targeted", "--", "--release"],
    );
    let copied = extract_block_after(&output, "function: copied_chunks");
    assert_contain(copied, "mem equality | Proved");
    let false_entry = extract_block_after(&output, "function: false_entry");
    assert_contain(false_entry, "mem equality is not established at loop entry");
    assert_not_contain(false_entry, "mem equality | Proved");
    let exchanged = extract_block_after(&output, "function: exchanged_chunks");
    assert_contain(exchanged, "mem equality | Proved");
    let incomplete = extract_block_after(&output, "function: incomplete_exchange");
    assert_contain(incomplete, "mem equality is not preserved on the backedge");
    assert_not_contain(incomplete, "mem equality | Proved");
    let overwritten = extract_block_after(&output, "function: overwritten_chunks");
    assert_contain(overwritten, "mem equality is not preserved on the backedge");
    assert_not_contain(overwritten, "mem equality | Proved");
    let overlap = extract_block_after(&output, "function: potentially_overlapping_chunks");
    assert_contain(overlap, "mem needs disjoint chunk ranges");
    assert_not_contain(overlap, "mem equality | Proved");
    let caller = extract_block_after(&output, "function: caller_exchanges_bytes");
    assert_function_result(&output, "caller_exchanges_bytes", "SOUND");
    assert_contain(caller, "proved loop exit");
    assert_not_contain(caller, "with loop bound");
    assert_function_result(&output, "caller_exchanges_prefix_and_last", "SOUND");
    let in_parts = extract_block_after(&output, "function: caller_exchanges_prefix_and_last");
    assert_contain(in_parts, "proved loop exit");
    assert_not_contain(in_parts, "with loop bound");
    let overwrite = extract_block_after(&output, "function: caller_overwrites_between_exchanges");
    assert_contain(overwrite, "with loop bound");
    assert_not_contain(overwrite, "proved loop exit");
}

#[test]
fn loop_checks_marked_break_exits_separately() {
    let output = run_loop_case("exact_loop_exit", LOOP_VERIFY_TARGETED);
    let correct = extract_block_after(&output, "function: distinct_loop_exits");
    assert_contain(correct, "break exit) ValidNum(mut i == 0)");
    assert_contain(correct, "break exit) ValidNum(mut i == 1)");
    assert_contain(correct, "default exit) ValidNum(mut i == rounds)");
    assert_contain(correct, "loop contract proof: SOUND");
    let incorrect = extract_block_after(&output, "function: incorrect_break_exit");
    assert_contain(incorrect, "break exit) ValidNum(mut i == 1)");
    assert_not_contain(incorrect, "loop contract proof: SOUND");
    assert_function_result(&output, "use_distinct_loop_exits", "SOUND");
    let after = extract_block_after(&output, "function: use_distinct_loop_exits");
    assert_contain(after, "proved loop exit");
    let iterator = extract_block_after(&output, "function: iterator_break_or_exhaustion");
    assert_function_result(&output, "iterator_break_or_exhaustion", "SOUND");
    assert_contain(iterator, "break exit) ValidNum(mut value == 1)");
    assert_contain(iterator, "default exit) ValidNum(mut value == 0)");
    assert_function_result(&output, "break_returns_option", "SOUND");
    let option = extract_block_after(&output, "function: break_returns_option");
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
    assert_function_result(&output, "break_returns_scalar", "SOUND");
    let scalar = extract_block_after(&output, "function: break_returns_scalar");
    assert_contain(scalar, "proved loop exit");
}

#[test]
fn loop_exit_effect_with_auto_repeat() {
    let output = run_loop_case("delayed_loop_write", LOOP_VERIFY_TARGETED);
    assert_function_result(&output, "delayed_loop_write", "UNKNOWN");
    let delayed = extract_block_after(&output, "function: delayed_loop_write");
    assert_contain(delayed, "proved loop exit");
    assert_not_contain(delayed, "ValidNum | Failed");

    let exact = "exact_loop_exit";
    let output = run_loop_case(exact, LOOP_VERIFY_TARGETED);
    assert_function_result(&output, exact, "SOUND");
    let exact_proof = extract_block_after(&output, &format!("function: {exact}"));
    assert_contain(exact_proof, "proved loop exit");
    assert_not_contain(exact_proof, "with assumed loop contract");
    assert_contain(exact_proof, "normal exit) ValidNum(mut i >= rounds)");
    let unproved = extract_block_after(&output, "function: unproved_loop_exit");
    assert_contain(unproved, "could not prove the loop exit condition");

    for (name, verdict) in [
        ("check_inside_loop", "LIKELY SOUND (with loop bound)"),
        ("check_before_loop_effect", "SOUND"),
    ] {
        let output = run_loop_case(name, LOOP_VERIFY_TARGETED);
        assert_function_result(&output, name, verdict);
        let block = extract_block_after(&output, &format!("function: {name}"));
        assert_contain(block, "proved invariant");
        assert_contain(block, "ValidNum | Proved");
    }

    let output = run_loop_case("loop_effect_before_check", LOOP_VERIFY_TARGETED);
    let effect_before_check = extract_block_after(&output, "function: loop_effect_before_check");
    assert_not_contain(effect_before_check, "assumed invariant");
    assert_contain(effect_before_check, "ValidNum | Failed");
}
