#[test]
fn deslopify_unsafe_transmute_cast() {
    assert_safe_api_cases("deslopify/unsafe/transmute_cast", &[
        ("signed", "(::core::convert::identity::<::core::primitive::i32>(x) as ::core::primitive::u32)"),
        ("unsigned", "(::core::convert::identity::<::core::primitive::u64>(x) as ::core::primitive::i64)"),
        ("inferred", "(::core::convert::identity::<::core::primitive::u64>(1 << 40) as ::core::primitive::i64)"),
        ("pointer", "::core::convert::identity::<*const u32>(x).cast::<u8>()"),
        ("mutable", "::core::convert::identity::<*mut u32>(x).cast::<u8>()"),
        ("temporary_integer", "(::core::convert::identity::<::core::primitive::i32>(Guard(c).integer()) as ::core::primitive::u32)"),
        ("temporary_pointer", "::core::convert::identity::<*const u32>(Guard(c).pointer(x)).cast::<u8>()"),
    ], &["fat", "pointer_integer", "float_integer"]);
}

#[test]
fn deslopify_unsafe_ptr_read_unaligned() {
    assert_safe_api_cases("deslopify/unsafe/ptr_read_unaligned", &[
        ("copied", "*(x)"), ("generic", "*(x)"),
    ], &["raw", "noncopy"]);
}

#[test]
fn deslopify_unsafe_ptr_write() {
    assert_safe_api_cases("deslopify/unsafe/ptr_write", &[
        ("owned", "{ *(&mut x) = v; }"),
        ("borrowed", "{ *(x) = v; }"),
        ("unaligned", "{ *(x) = v; }"),
    ], &["noncopy", "raw", "reads_destination", "effectful"]);
}

fn assert_safe_api_cases(fixture: &str, positive: &[(&str, &str)], negative: &[&str]) {
    let output = run_with_args(fixture, &["deslopify", "--unsafe"]);
    for (function, replacement) in positive {
        assert_contain(&output, &format!("[deslopify] {function} can replace"));
        assert_contain(&output, &format!("replace with `{replacement}`"));
    }
    for function in negative {
        assert_not_contain(&output, &format!("[deslopify] {function} can replace"));
    }
    assert_contain(&output, &format!("{} safe API replacements", positive.len()));
    let path = project_path(fixture);
    let _lock = LockGuard::new(path.join(".rapx-test.lock"));
    let result = Command::new("cargo").args(["test", "--quiet", "--lib"])
        .current_dir(path).output().expect("run safe API equivalence tests");
    assert!(result.status.success(), "{}\n{}",
        String::from_utf8_lossy(&result.stdout), String::from_utf8_lossy(&result.stderr));
}

#[test]
fn deslopify_unsafe_ptr_replace() {
    assert_safe_api_cases("deslopify/unsafe/ptr_replace", &[
        ("owned", "::core::mem::replace(&mut x, v)"),
        ("borrowed", "::core::mem::replace(x, v)"),
    ], &["raw", "reads_destination", "complex_value"]);
}

#[test]
fn deslopify_unsafe_ptr_swap() {
    assert_safe_api_cases("deslopify/unsafe/ptr_swap", &[
        ("owned", "::core::mem::swap(&mut a, &mut b)"),
        ("borrowed", "::core::mem::swap(a, b)"),
    ], &["same_local", "indexed", "raw"]);
}

#[test]
fn deslopify_unsafe_ptr_read() {
    assert_safe_api_cases("deslopify/unsafe/ptr_read", &[
        ("copied", "*(x)"), ("generic", "*(x)"),
    ], &["noncopy", "raw", "cast"]);
}

#[test]
fn deslopify_unsafe_from_raw_parts() {
    assert_safe_api_cases("deslopify/unsafe/from_raw_parts", &[
        ("shared", "::core::slice::from_ref(x)"),
        ("mutable", "::core::slice::from_mut(x)"),
    ], &["raw", "empty", "cast", "effectful_len"]);
}

#[test]
fn deslopify_unsafe_zeroed() {
    assert_safe_api_cases("deslopify/unsafe/zeroed", &[
        ("integer", "0u32"), ("float", "0.0f64"), ("boolean", "false"),
        ("character", "'\\0'"), ("bytes", "[0u8; 4]"), ("nested", "[[0u16; 2]; 3]"),
    ], &["record", "pointer", "generic"]);
}

#[test]
fn deslopify_unsafe_transmute() {
    let fixture = "deslopify/unsafe/transmute";
    let output = run_with_args(fixture, &["deslopify", "--unsafe"]);
    for ty in ["u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64", "u128", "i128", "usize", "isize", "f32", "f64"] {
        for method in ["from_ne_bytes", "to_ne_bytes"] {
            assert_contain(&output, &format!("replace with `::core::primitive::{ty}::{method}(x)`"));
        }
        for direction in ["from_bytes", "to_bytes"] {
            assert_contain(&output, &format!("[deslopify] {ty}_{direction} can replace transmute"));
        }
    }
    for ty in ["f32", "f64"] {
        for method in ["from_bits", "to_bits"] {
            assert_contain(&output, &format!("replace with `::core::primitive::{ty}::{method}(x)`"));
        }
    }
    assert_contain(&output, "replace with `::core::primitive::f32::to_bits(1.0)`");
    for name in ["literal", "alias", "closure::{closure#0}", "CONST_BITS"] {
        assert_contain(&output, &format!("[deslopify] {name} can replace transmute"));
    }
    for name in ["unsupported_bool", "unsupported_lifetime", "unsupported_copy", "from_macro"] {
        assert_not_contain(&output, &format!("[deslopify] {name} can replace transmute"));
    }
    assert_eq!(output.matches("can replace transmute with a safe API").count(), 36);
    assert_contain(&output, "36 safe API replacements");

    let filtered = run_with_args(fixture, &["deslopify", "-unsafe", "--module", "u32_to_bytes"]);
    assert_contain(&filtered, "[deslopify] u32_to_bytes can replace transmute");
    assert_contain(&filtered, "1 safe API replacements");
    assert_eq!(filtered.matches("can replace transmute with a safe API").count(), 1);

    let path = project_path(fixture);
    let _lock = LockGuard::new(path.join(".rapx-test.lock"));
    let result = Command::new("cargo")
        .args(["test", "--quiet", "--test", "equivalence"])
        .current_dir(path)
        .output()
        .expect("run safe replacement equivalence tests");
    assert!(result.status.success(), "{}\n{}",
        String::from_utf8_lossy(&result.stdout), String::from_utf8_lossy(&result.stderr));
}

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
    assert_contain(&output, "Session contains redundant fields:");
    assert_contain(&output, "stale is written but never read");
    assert_not_contain(&output, "_guard is written but never read");
    assert_contain(&output, "OwnedData contains redundant fields:");
    for name in ["label", "bytes", "nested"] {
        assert_contain(&output, &format!("{name} is not used"));
    }
    assert_not_contain(&output, "Resources contains redundant fields:");
    assert_contain(
        &output,
        "[deslopify] 10 redundant fields, 0 unused functions, 0 parameters, 0 unreachable blocks",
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
    assert_contain(&output, "long_suffix contains unreachable blocks");
    assert_contain(&output, "return 97;");
    assert_contain(&output, "large_bypass contains unreachable blocks");
    assert_contain(&output, "return 98;");
    assert_contain(&output, "both_prefixes_impossible contains unreachable blocks");
    assert_contain(&output, "return 96;");
    assert_contain(&output, "pruned_before_target contains unreachable blocks");
    assert_contain(&output, "return 95;");
    assert_contain(&output, "cfg_before_target contains unreachable blocks");
    assert_contain(&output, "return 94;");
    assert_contain(&output, "repeated_gate_before_target contains unreachable blocks");
    assert_contain(&output, "return 93;");
    assert_not_contain(&output, "prefixes_disagree contains unreachable blocks");
    assert_not_contain(&output, "rewritten_input contains unreachable blocks");
    assert_not_contain(&output, "signed_prefix contains unreachable blocks");
    assert_not_contain(&output, "prefix_written_through_borrow contains unreachable blocks");
    assert_not_contain(&output, "truncated_prefixes contains unreachable blocks");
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
    assert_eq!(output.matches("contains unreachable blocks").count(), 15);
    assert!(
        output.contains("[deslopify] 0 redundant fields, 0 unused functions, 0 parameters, 16 unreachable blocks"),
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
