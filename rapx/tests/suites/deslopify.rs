#[test]
fn deslopify_field() {
    let output = run_with_args("deslopify/field", &["deslopify", "-field"]);
    assert_contain(&output, "[deslopify] Fields contains redundant fields:");
    assert_contain(&output, "write_only is written but never read");
    assert_contain(&output, "unused is not used");
    assert_contain(&output, "write_only: usize,");
    assert_contain(&output, "unused: usize,");
    assert_not_contain(&output, "read is not used");
    assert_not_contain(&output, "ClosureField contains redundant fields:");
    assert_contain(
        &output,
        "[deslopify] BranchFields contains redundant fields:",
    );
    assert_contain(&output, "selected is written but never read");
    assert_not_contain(&output, "kept is not used");
    assert_contain(&output, "[deslopify] Inner contains redundant fields:");
    assert_not_contain(&output, "Outer contains redundant fields:");
    assert_contain(
        &output,
        "[deslopify] BorrowedFields contains redundant fields:",
    );
    assert_not_contain(&output, "read_via_ref is written but never read");
    assert_not_contain(&output, "RefField contains redundant fields:");
    assert_not_contain(&output, "Generated contains redundant fields:");
    assert_contain(&output, "PrivatePublicField contains redundant fields:");
    assert_not_contain(&output, "LifetimeMarker contains redundant fields:");
    assert_not_contain(&output, "PinMarker contains redundant fields:");
    assert_not_contain(&output, "StableLayout contains redundant fields:");
    assert_contain(
        &output,
        "[deslopify] 6 redundant fields, 0 unused functions, 0 parameters, 0 unreachable blocks",
    );
}

#[test]
fn deslopify_struct() {
    let output = run_with_args("deslopify/structure", &["deslopify", "-struct"]);
    assert_contain(&output, "Unused is an unused struct in this build");
    assert_contain(&output, "UnusedWithImpl is an unused struct in this build");
    assert_contain(&output, "Marker is an unused struct in this build");
    assert_not_contain(&output, "SignatureUse is an unused struct");
    for name in ["Single", "TupleSingle", "Associated", "PublicSingle"] {
        assert_contain(&output, &format!("{name} has one field; review the wrapper"));
    }
    for name in ["StableLayout", "Transparent", "Marker"] {
        assert_not_contain(&output, &format!("{name} has one field"));
    }
    assert_contain(&output, "3 unused structs, 4 single-field struct candidates");
}

#[test]
fn deslopify_param() {
    let output = run_with_args("deslopify/param", &["deslopify", "-param"]);
    assert_contain(
        &output,
        "[deslopify] use_params contains redundant parameters:",
    );
    assert_contain(&output, "argument #1 is written but never read");
    assert_contain(&output, "argument #2 is not used");
    assert_contain(&output, "fn use_params(mut write_only: usize, unused: usize, read: usize)");
    assert_contain(&output, "fn inspect(&self, value: usize);");
    assert_contain(&output, "type UnusedCallback = fn(usize, usize) -> usize;");
    assert_not_contain(&output, "DerivedEq as std::cmp::Eq");
    assert_contain(&output, "UnusedParamTrait::inspect contains redundant parameters:");
    assert_contain(&output, "DefaultUnusedParamTrait::inspect contains redundant parameters:");
    assert_not_contain(&output, "MixedParamTrait::inspect contains redundant parameters:");
    assert_not_contain(&output, "FromValue as core::convert::From");
    assert_contain(&output, "UnusedCallback contains redundant callback parameters:");
    assert_not_contain(&output, "callback_a contains redundant parameters:");
    assert_not_contain(&output, "MixedCallback contains redundant callback parameters:");
    assert_not_contain(&output, "open_callback contains redundant parameters:");
    assert_not_contain(&output, "OpenCallback contains redundant callback parameters:");
    assert_not_contain(&output, "FieldCallback contains redundant callback parameters:");
    assert_not_contain(&output, "VariantCallback contains redundant callback parameters:");
    assert_not_contain(&output, "always_accept contains redundant parameters:");
    assert_contain(&output, "Receiver::inspect contains redundant parameters:");
    assert_contain(
        &output,
        "[deslopify] ignored_generic contains redundant parameters:",
    );
    assert_contain(
        &output,
        "[deslopify] write_tuple_field contains redundant parameters:",
    );
    assert_not_contain(
        &output,
        "write_through_ref_param contains redundant parameters:",
    );
    assert_not_contain(&output, "cfg_body_fallback contains redundant parameters:");
    assert_not_contain(&output, "cfg_test_seam contains redundant parameters:");
    assert_not_contain(&output, "public_callback_arg contains redundant parameters:");
    assert_contain(&output, "cfg_mixed_unused contains redundant parameters:");
    assert_contain(
        &output,
        "[deslopify] write_through_mut_borrow_param contains redundant parameters:",
    );
    assert_contain(
        &output,
        "[deslopify] 0 redundant fields, 0 unused functions, 10 parameters, 0 unreachable blocks",
    );
}

#[test]
fn deslopify_bogus() {
    let output = run_with_args("deslopify/bogus", &["deslopify", "-bogus"]);
    assert_contain(
        &output,
        "[deslopify] constant_branch contains unreachable blocks",
    );
    assert_contain(&output, "if value == 1 { 9 } else { 2 }");
    assert_contain(&output, "unreachable branch in this build");
    assert_contain(
        &output,
        "[deslopify] repeated_boolean_gate contains unreachable blocks",
    );
    assert_contain(
        &output,
        "[deslopify] nested_constant_guard contains unreachable blocks",
    );
    assert_contain(
        &output,
        "[deslopify] contradictory_bounds contains unreachable blocks",
    );
    assert_contain(&output, "return 99;");
    assert_not_contain(&output, "feasible_bounds contains unreachable blocks");
    assert_contain(&output, "generic_constant_branch contains unreachable blocks");
    assert_not_contain(&output, "generic_size_branch contains unreachable blocks");
    assert_contain(&output, "dead_branch_before_loop contains unreachable blocks");
    assert_contain(&output, "dead_branch_inside_loop contains unreachable blocks");
    assert_contain(&output, "dead_branch_after_loop contains unreachable blocks");
    assert_not_contain(&output, "branch_reached_on_later_iteration contains unreachable blocks");
    assert_not_contain(&output, "loop_branch_written_through_borrow contains unreachable blocks");
    assert_not_contain(&output, "nested_enum_variant contains unreachable blocks");
    assert_not_contain(&output, "response_status contains unreachable blocks");
    assert_not_contain(&output, "cfg_only contains unreachable blocks");
    assert_not_contain(&output, "cfg_negated contains unreachable blocks");
    assert_not_contain(&output, "cfg_combined contains unreachable blocks");
    assert_contain(&output, "cfg_and_dead contains unreachable blocks");
    assert_eq!(output.matches("contains unreachable blocks").count(), 9);
    assert!(
        output.contains("[deslopify] 0 redundant fields, 0 unused functions, 0 parameters, 10 unreachable blocks"),
        "{output}"
    );
}

#[test]
fn deslopify_function() {
    let output = run_with_args("deslopify/function", &["deslopify", "-fn"]);
    for name in ["unused_private", "unused_recursive", "unused_cycle_a", "unused_cycle_b", "helper_only_in_dead_closure", "dead_closure_owner", "unused_crate_visible", "unused_method", "unused_public_inside_private_module"] {
        assert_contain(&output, &format!("{name} is an unused function"));
    }
    assert_contain(&output, "fn unused_private() {}");
    assert_contain(&output, "fn unused_method(&self) {}");
    for name in ["public_api", "exported_function", "renamed_function", "call_local", "call_method", "used_directly", "used_as_value", "live_closure_owner", "helper_in_live_closure", "Worker::used_method", "Action::run", "macro_generated_unused"] {
        assert_not_contain(&output, &format!("{name} is an unused function"));
    }
    assert_contain(&output, "[deslopify] 0 redundant fields, 9 unused functions, 0 parameters, 0 unreachable blocks");
}

#[test]
fn deslopify_function_bin() {
    let output = run_with_args("deslopify/function_bin", &["deslopify", "--fn"]);
    assert_contain(&output, "unused_public is an unused function");
    assert_not_contain(&output, "] used_public is an unused function");
    assert_not_contain(&output, "main is an unused function");
    assert_contain(&output, "[deslopify] 0 redundant fields, 1 unused functions, 0 parameters, 0 unreachable blocks");
}
