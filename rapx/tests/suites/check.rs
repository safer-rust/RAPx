
// Dangling pointer detection
#[test]
fn check_uaf_02() {
    let output = run_with_args("check/uaf/uaf_2", CMD_CHECK_UAF);
    assert_contain(&output, "warning: Double free detected.");
    assert_contain(&output, "warning: Double free detected during unwinding.");
}
check_contain_test!(check_uaf_03, "check/uaf/uaf_3", CMD_CHECK_UAF, "warning: Double free detected during unwinding.");
check_contain_test!(check_uaf_05, "check/uaf/uaf_5",  CMD_CHECK_UAF, "Use-after-free detected in function \"main\"");
#[test]
fn check_uaf_06() {
    let output = run_with_args("check/uaf/uaf_6", CMD_CHECK_UAF);
    assert_contain(&output, "Use-after-free detected in function \"main\"");
    assert_contain(&output, "Use-after-free detected in function \"irrefutable_let_else_uaf\"");
    assert_contain(&output, "Use-after-free detected in function \"moved_reference_uaf\"");
    assert_contain(&output, "Use-after-free detected in function \"closure_wrapper_uaf\"");
}
check_contain_test!(check_uaf_07, "check/uaf/uaf_7",  CMD_CHECK_UAF, "Double free detected in function \"main\"");
check_contain_test!(check_uaf_08, "check/uaf/uaf_8",  CMD_CHECK_UAF, "Use-after-free detected in function \"main\"");
check_contain_test!(check_uaf_09, "check/uaf/uaf_9",  CMD_CHECK_UAF, "Use-after-free detected in function \"main\"");
check_contain_test!(check_uaf_10, "check/uaf/uaf_10", CMD_CHECK_UAF, "Double free detected in function \"evil_test\"");
check_contain_test!(check_uaf_11, "check/uaf/uaf_11", CMD_CHECK_UAF, "Use-after-free detected in function \"use_old_pointer_after_realloc\"");

static IN_PLACE_DROP_STORAGE: LazyLock<String> =
    LazyLock::new(|| run_with_args("check/uaf/in_place_drop_storage", CMD_CHECK_UAF));

#[test]
fn check_in_place_drop_storage() {
    let output = IN_PLACE_DROP_STORAGE.as_str();
    for function in [
        "drop_member_then_read_sibling",
        "drop_stack_member_then_read_sibling",
        "drop_then_deallocate",
    ] {
        assert_contain(output, &format!("Finished {function}"));
        assert_not_contain(output, &format!("detected in function \"{function}\""));
    }
    for function in [
        "deallocate_then_read",
        "deallocate_then_drop",
        "drop_then_deallocate_then_read",
    ] {
        assert_contain(output, &format!("Use-after-free detected in function \"{function}\""));
    }
}

#[test]
fn check_use_after_drop() {
    let output = IN_PLACE_DROP_STORAGE.as_str();
    for function in [
        "borrow_dropped_member",
        "read_dropped_member",
        "write_sibling_then_borrow_dropped_member",
        "drop_same_member_twice",
        "reinitialize_first_and_borrow_dropped_second",
    ] {
        assert_contain(output, &format!("Use-after-free detected in function \"{function}\""));
    }
    for function in [
        "read_sibling_of_same_type",
        "reinitialize_dropped_member",
    ] {
        assert_contain(output, &format!("Finished {function}"));
        assert_not_contain(output, &format!("detected in function \"{function}\""));
    }
}

#[test]
fn check_use_after_drop_reported_once() {
    let output = run_with_args(
        "check/uaf/in_place_drop_storage",
        &["check", "-f", "--module", "read_dropped_member"],
    );
    assert_eq!(output.matches("Use-after-drop: Location").count(), 1, "{output}");
}

#[test]
fn check_option_box_lifetime() {
    let output = run_with_args("check/uaf/option_box_lifetime", CMD_CHECK_UAF);
    assert_contain(&output, "Use-after-free detected in function \"run\"");
}

check_contain_test!(check_box_lifetime, "check/uaf/box_lifetime", CMD_CHECK_UAF, "Use-after-free detected in function \"run\"");

// SafeDrop deliberately skips functions without explicit unsafe operations.
#[test]
fn safedrop_filters_safe_functions() {
    let output = run_with_args("check/uaf/uaf_1", CMD_CHECK_UAF);
    assert_contain(&output, "[rapx::check] SafeDrop targets: 0");
    assert_not_contain(&output, "detected");
}

fn assert_safedrop_clean(case: &str, functions: &[&str]) {
    let output = run_with_args(case, CMD_CHECK_UAF);
    for function in functions {
        assert_contain(&output, &format!("] Finished {function} ("));
    }
    assert_not_contain(&output, "detected");
}

#[test]
fn check_uaf_04() {
    assert_safedrop_clean("check/uaf/uaf_4", &["main"]);
}

#[test]
fn check_uaf_false_02() {
    assert_safedrop_clean("check/uaf/uaf_false_2", &["evil_test"]);
}

#[test]
#[ignore = "SafeDrop reports use-after-free when collecting borrowed Vec elements"]
fn check_uaf_false_03() {
    assert_safedrop_clean("check/uaf/uaf_false_3", &["no_alias_here"]);
}

#[test]
fn check_uaf_false_19() {
    assert_safedrop_clean("check/uaf/uaf_false_19", &["List::clear"]);
}

#[test]
fn check_uaf_false_20() {
    assert_safedrop_clean("check/uaf/uaf_false_20", &[
        "take_borrowed",
        "take_known_borrow",
        "BorrowedVec::<'a, T>::into_slice",
    ]);
}

#[test]
fn check_uaf_false_21() {
    assert_safedrop_clean("check/uaf/uaf_false_21", &["reallocate_and_free"]);
}

#[test]
fn safedrop_safe_patterns() {
    assert_safedrop_clean("check/uaf/safe_drop_patterns", &[
        "Wrapper::replace_with",
        "tuple_transitive",
        "clone_then_replace",
        "reassign_field",
        "borrow_then_drop",
        "drop_then_reinitialize",
        "drop_taken_vec",
        "drop_borrowed",
        "loop_local",
        "collect",
        "param_or_local",
        "two_locals",
        "partial_move",
        "walk",
        "pick",
        "total",
    ]);
}

// Memory leak detection
check_contain_test!(check_memleak_01, "check/memleak/memleak_1", CMD_CHECK_MEMLEAK, "Memory Leak detected in function main");
check_contain_test!(check_memleak_02, "check/memleak/memleak_2", CMD_CHECK_MEMLEAK, "Memory Leak detected in function main");
check_contain_test!(check_memleak_03, "check/memleak/memleak_3", CMD_CHECK_MEMLEAK, "Memory Leak detected in function main");
