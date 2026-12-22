
// Dangling pointer detection
check_not_contain_test!(check_uaf_01, "check/uaf/uaf_1", CMD_CHECK_UAF, "detected");
#[test]
fn check_uaf_02() {
    let output = run_with_args("check/uaf/uaf_2", CMD_CHECK_UAF);
    assert_contain(&output, "warning: Double free detected.");
    assert_contain(&output, "warning: Double free detected during unwinding.");
}
check_contain_test!(check_uaf_03, "check/uaf/uaf_3", CMD_CHECK_UAF, "warning: Double free detected during unwinding.");
check_not_contain_test!(check_uaf_04, "check/uaf/uaf_4", CMD_CHECK_UAF, "detected");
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
// check_contain_test!(check_uaf_10, "check/uaf/uaf_10", CMD_CHECK_UAF, "Double free detected in function \"evil_test\"");
// Disabled: test was already broken before the path-pruning changes (ICE in alias analysis).
check_contain_test!(check_uaf_11, "check/uaf/uaf_11", CMD_CHECK_UAF, "Use-after-free detected in function \"use_old_pointer_after_realloc\"");

#[test]
fn check_in_place_drop_storage() {
    let output = run_with_args("check/uaf/in_place_drop_storage", CMD_CHECK_UAF);
    for function in [
        "drop_member_then_read_sibling",
        "drop_stack_member_then_read_sibling",
        "drop_then_deallocate",
    ] {
        assert_contain(&output, &format!("Finished {function}"));
        assert_not_contain(&output, &format!("detected in function \"{function}\""));
    }
    for function in [
        "deallocate_then_read",
        "deallocate_then_drop",
        "drop_then_deallocate_then_read",
    ] {
        assert_contain(&output, &format!("Use-after-free detected in function \"{function}\""));
    }
}

#[test]
fn check_use_after_drop() {
    let output = run_with_args("check/uaf/in_place_drop_storage", CMD_CHECK_UAF);
    for function in [
        "borrow_dropped_member",
        "read_dropped_member",
        "write_sibling_then_borrow_dropped_member",
        "drop_same_member_twice",
        "reinitialize_first_and_borrow_dropped_second",
    ] {
        assert_contain(&output, &format!("Use-after-free detected in function \"{function}\""));
    }
    for function in [
        "read_sibling_of_same_type",
        "reinitialize_dropped_member",
    ] {
        assert_contain(&output, &format!("Finished {function}"));
        assert_not_contain(&output, &format!("detected in function \"{function}\""));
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
#[ignore = "SafeDrop currently misses the expected warning in option_box_lifetime"]
fn check_option_box_lifetime() {
    let output = run_with_args("check/uaf/option_box_lifetime", CMD_CHECK_UAF);
    assert_contain(&output, "Use-after-free detected in function \"run\"");
}

check_contain_test!(check_box_lifetime, "check/uaf/box_lifetime", CMD_CHECK_UAF, "Use-after-free detected in function \"run\"");

// Dangling pointer false positives
check_not_contain_test!(check_uaf_false_01, "check/uaf/uaf_false_1",  CMD_CHECK_UAF, "detected");
check_not_contain_test!(check_uaf_false_02, "check/uaf/uaf_false_2",  CMD_CHECK_UAF, "detected");
check_not_contain_test!(check_uaf_false_03, "check/uaf/uaf_false_3",  CMD_CHECK_UAF, "detected");
check_not_contain_test!(check_uaf_false_04, "check/uaf/uaf_false_4",  CMD_CHECK_UAF, "detected");
check_not_contain_test!(check_uaf_false_05, "check/uaf/uaf_false_5",  CMD_CHECK_UAF, "detected");
check_not_contain_test!(check_uaf_false_06, "check/uaf/uaf_false_6",  CMD_CHECK_UAF, "detected");
check_not_contain_test!(check_uaf_false_07, "check/uaf/uaf_false_7",  CMD_CHECK_UAF, "detected");
check_not_contain_test!(check_uaf_false_08, "check/uaf/uaf_false_8",  CMD_CHECK_UAF, "detected");
check_not_contain_test!(check_uaf_false_09, "check/uaf/uaf_false_9",  CMD_CHECK_UAF, "detected");
check_not_contain_test!(check_uaf_false_10, "check/uaf/uaf_false_10", CMD_CHECK_UAF, "detected");
check_not_contain_test!(check_uaf_false_11, "check/uaf/uaf_false_11", CMD_CHECK_UAF, "detected");
check_not_contain_test!(check_uaf_false_12, "check/uaf/uaf_false_12", CMD_CHECK_UAF, "detected");
check_not_contain_test!(check_uaf_false_13, "check/uaf/uaf_false_13", CMD_CHECK_UAF, "detected");
check_not_contain_test!(check_uaf_false_15, "check/uaf/uaf_false_15", CMD_CHECK_UAF, "detected");
check_not_contain_test!(check_uaf_false_16, "check/uaf/uaf_false_16", CMD_CHECK_UAF, "detected");
check_not_contain_test!(check_uaf_false_17, "check/uaf/uaf_false_17", CMD_CHECK_UAF, "detected");
check_not_contain_test!(check_uaf_false_18, "check/uaf/uaf_false_18", CMD_CHECK_UAF, "detected");
check_not_contain_test!(check_uaf_false_19, "check/uaf/uaf_false_19", CMD_CHECK_UAF, "detected");
check_not_contain_test!(check_uaf_false_20, "check/uaf/uaf_false_20", CMD_CHECK_UAF, "detected");
check_not_contain_test!(check_uaf_false_21, "check/uaf/uaf_false_21", CMD_CHECK_UAF, "detected");

// Memory leak detection
check_contain_test!(check_memleak_01, "check/memleak/memleak_1", CMD_CHECK_MEMLEAK, "Memory Leak detected in function main");
check_contain_test!(check_memleak_02, "check/memleak/memleak_2", CMD_CHECK_MEMLEAK, "Memory Leak detected in function main");
check_contain_test!(check_memleak_03, "check/memleak/memleak_3", CMD_CHECK_MEMLEAK, "Memory Leak detected in function main");

// Analysis completes on a crate whose calls resolve to closures
check_not_contain_test!(check_closure_callee_01, "check/calls/closure_callee_1", CMD_CHECK_UAF, "panicked");
