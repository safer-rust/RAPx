const LOOP_VERIFY_TARGETED: &[&str] = &["verify", "--mode", "targeted"];

fn loop_fixture(case: &str) -> String {
    format!("verify_units/loop_annotations/{case}")
}

fn run_loop_case(case: &str, args: &[&str]) -> String {
    run_with_args(&loop_fixture(case), args)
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
    // The first loop has two attributes and three properties. The second has two of each.
    let heads: Vec<_> = output
        .split("loop annotations in ")
        .filter(|s| s.starts_with("count_up_and_down at "))
        .collect();
    assert_eq!(heads.len(), 2, "{output}");
    assert_contain(heads[0], "rapx::loops::invariant: 0 <= i, i <= limit");
    assert_contain(heads[0], "rapx::loops::ensures: i == limit");
    assert_eq!(heads[0].matches("operands:").count(), 3, "{output}");
    assert_contain(heads[1], "rapx::loops::invariant: i >= 0");
    assert_contain(heads[1], "rapx::loops::ensures: i == 0");
    assert_eq!(heads[1].matches("operands:").count(), 2, "{output}");

    // Point to the rejected attribute, including on a function without a verify target.
    for (case, source, clause) in [
        (
            "invalid_operand",
            include_str!("../verify_units/loop_annotations/invalid_operand/src/lib.rs"),
            "entry(i + 1 <= 4)",
        ),
        (
            "misplaced_annotation",
            include_str!("../verify_units/loop_annotations/misplaced_annotation/src/lib.rs"),
            "exits(i == 0)",
        ),
    ] {
        let output = run_loop_case(case, &args);
        let line = source[..source.find(clause).unwrap()].lines().count();
        assert_contain(
            &output,
            &format!("invalid loop annotation at src/lib.rs:{line}:"),
        );
    }
}

#[test]
fn loop_ensures_init() {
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
    assert_contain(&output, "loop annotations in initialize at ");
    assert_contain(&output, "rapx::loops::ensures: Init(buf, u32, N)");
    // buf is the first argument. Check all three bound operands, including N = 0.
    assert_contain(&output, "operands: [_1], [u32], [0, 1, 2]");
}

#[test]
fn loop_ensures_init_summary() {
    for (function, verdict) in [
        ("full_buffer", "SOUND (with assumed loop contract)"),
        // The call uses a summary, while the function-exit invariant still unrolls the loop.
        (
            "full_slice",
            "LIKELY SOUND (with loop bound, assumed loop contract)",
        ),
    ] {
        let output = run_loop_case(function, LOOP_VERIFY_TARGETED);
        assert_function_result(&output, function, verdict);
        let full = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(full, "assumed ensures");
        assert_contain(full, "Init | Proved");
    }

    for function in ["overwritten_tail", "overwritten_after_summary"] {
        let output = run_loop_case(function, LOOP_VERIFY_TARGETED);
        assert_function_result(&output, function, "UNKNOWN");
        let partial = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(partial, "assumed ensures");
        assert_contain(partial, "Init | Unknown");
    }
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

    let output = run_loop_case("rebound_buffer", LOOP_VERIFY_TARGETED);
    let rebound = extract_block_after(&output, "function: rebound_buffer");
    assert_not_contain(rebound, "assumed invariant");
    assert_contain(rebound, "Init |");
}

#[test]
fn loop_ensures_normal_break_exits() {
    for (case, function) in [
        ("multi_exit_condition_or_break", "condition_or_break"),
        ("two_breaks", "two_breaks"),
    ] {
        let output = run_loop_case(case, LOOP_VERIFY_TARGETED);
        assert_function_result(&output, function, "SOUND");
        let proof = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(proof, "proved ensures");
        assert_not_contain(proof, "with assumed loop contract");
        assert_contain(proof, "ValidNum | Proved");
    }

    for (function, property) in [
        ("break_changes_value", "ValidNum"),
        ("break_overwrites_tail", "Init"),
    ] {
        let output = run_loop_case(function, LOOP_VERIFY_TARGETED);
        assert_function_result(&output, function, "UNKNOWN");
        let proof = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(proof, "assumed ensures");
        assert_contain(proof, &format!("{property} | Unknown"));
    }

    for function in [
        "return_before_loop_exit",
        "break_to_outer",
        "checkpoint_before_break",
    ] {
        let output = run_loop_case(function, LOOP_VERIFY_TARGETED);
        assert_function_result(&output, function, "UNSOUND");
        let proof = extract_block_after(&output, &format!("function: {function}"));
        assert_not_contain(proof, "assumed ensures");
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
    let proof = extract_block_after(&output, &format!("function: {bad_entry}"));
    assert_contain(proof, "first entry");
    assert_contain(proof, "ValidNum | Failed");

    for (function, phase) in [
        ("false_on_backedge", "backedge"),
        ("false_on_continue", "backedge"),
        ("false_on_break", "normal exit"),
    ] {
        let output = run_loop_case(function, &["verify"]);
        assert_function_result(&output, function, "UNKNOWN");
        let proof = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(proof, phase);
        assert_contain(proof, "obligation does not follow from the loop invariant");
    }
    let output = run_loop_case("malformed_contract", &["verify"]);
    assert_function_result(&output, "malformed_contract", "UNKNOWN");

    let limited = run_loop_case(
        "induction_condition_or_break",
        &["verify", "--path-limit", "1"],
    );
    assert_function_result(&limited, correct, "UNKNOWN");
    assert_contain(&limited, "coverage incomplete");

    let unsupported = run_loop_case("full_buffer", &["verify"]);
    assert_function_result(
        &unsupported,
        "full_buffer",
        "SOUND (with assumed loop contract)",
    );
    assert_contain(&unsupported, "loop contract proof: UNKNOWN");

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
        "certified_slice",
        "extend_caller_prefix",
        "read_then_append",
    ] {
        let output = run_loop_case(function, LOOP_VERIFY_TARGETED);
        assert_successful_verdict(&output, function);
        let proof = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(proof, "loop contract proof: SOUND");
        assert_contain(proof, "proved ensures");
        assert_not_contain(proof, "with assumed loop contract");
    }

    for function in ["skip_write", "overwrite_prefix"] {
        let output = run_loop_case(function, LOOP_VERIFY_TARGETED);
        assert_function_result(&output, function, "SOUND (with assumed loop contract)");
        let proof = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(proof, "loop contract proof: UNKNOWN");
        assert_contain(
            proof,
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
    assert_contain(&output, "loop annotations in get_disjoint_unchecked_mut");
    assert_contain(&output, "(header bb");
    assert_eq!(output.matches("operands:").count(), 1, "{output}");

    // MIR local numbers vary by compiler. The predicate must read the iterator's
    // start at the head, where the body item is not yet available.
    let iterator = output
        .lines()
        .find_map(|line| line.split_once("i: ")?.1.strip_suffix(".start at head"))
        .unwrap_or_else(|| panic!("missing range binding\n{output}"));
    assert_contain(&output, &format!("operands: [{iterator}.start], [0, 1, 2]"));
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
        "LIKELY SOUND (with loop bound, array length limit, assumed loop contract)",
    );
    let checkpoint = |name: &str| {
        output
            .split("unsafe checkpoint:")
            .skip(1)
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
    let output = run_loop_case(
        "delayed_loop_write",
        &["verify", "--mode", "targeted", "--postfix-repeat", "13"],
    );
    assert_unproved_exclusive(&output, "delayed_loop_write", &["ValidNum"]);
}

#[test]
fn loop_exit_effect_with_auto_repeat() {
    let output = run_loop_case("delayed_loop_write", LOOP_VERIFY_TARGETED);
    assert_function_result(&output, "delayed_loop_write", "UNKNOWN");
    let delayed = extract_block_after(&output, "function: delayed_loop_write");
    assert_contain(delayed, "assumed ensures");
    assert_not_contain(delayed, "ValidNum | Failed");

    let output = run_loop_case("inconsistent_loop_exit", LOOP_VERIFY_TARGETED);
    assert_function_result(&output, "inconsistent_loop_exit", "UNKNOWN");
    assert_contain(&output, "inconsistent loop contract");

    let exact = "exact_loop_exit";
    let output = run_loop_case(exact, LOOP_VERIFY_TARGETED);
    assert_function_result(&output, exact, "SOUND");
    let exact_proof = extract_block_after(&output, &format!("function: {exact}"));
    assert_contain(exact_proof, "proved ensures");
    assert_not_contain(exact_proof, "with assumed loop contract");

    for (name, assumptions) in [
        (
            "check_inside_loop",
            &["assumed invariant", "assumed ensures"][..],
        ),
        ("check_before_loop_effect", &["assumed invariant"][..]),
    ] {
        let output = run_loop_case(name, LOOP_VERIFY_TARGETED);
        assert_function_result(&output, name, "SOUND (with assumed loop contract)");
        let block = extract_block_after(&output, &format!("function: {name}"));
        for assumption in assumptions {
            assert_contain(block, assumption);
        }
        assert_contain(block, "ValidNum | Proved");
    }

    let output = run_loop_case("loop_effect_before_check", LOOP_VERIFY_TARGETED);
    let effect_before_check = extract_block_after(&output, "function: loop_effect_before_check");
    assert_not_contain(effect_before_check, "assumed invariant");
    assert_contain(effect_before_check, "ValidNum | Failed");
}
