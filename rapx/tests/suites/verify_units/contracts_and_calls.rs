#[test]
fn rust_predicate_contracts() {
    let output = run_with_args(
        "verify_units/contracts/rust_predicates",
        CMD_VERIFY_TARGETED,
    );
    for (function, result) in [
        ("increment", "SOUND"),
        ("wrapping_increment", "UNSOUND"),
        ("valid_call", "SOUND"),
        ("invalid_call", "UNSOUND"),
        ("is_in_bounds", "SOUND"),
        ("off_by_one", "UNSOUND"),
        ("bad_signature", "UNKNOWN"),
        ("partial_precondition", "UNKNOWN"),
        ("overwritten_input", "UNSOUND"),
        ("saved_input", "SOUND"),
        ("discarded_result", "UNSOUND"),
        ("unchecked_helper", "UNKNOWN"),
        ("panicking_predicate", "UNKNOWN"),
        ("impure_predicate", "UNKNOWN"),
        ("unproved_callee", "UNSOUND"),
        ("reordered_arguments", "SOUND"),
        ("strict_equal", "UNSOUND"),
    ] {
        assert_function_result(&output, function, result);
    }
    assert_contain(&output, "small | Failed");
    assert_contain(&output, "grows | Failed");
    assert_contain(&output, "in_bounds | Failed");
    assert_contain(&output, "signature mismatch for `wrong_type`");
    assert_contain(&output, "unsupported Rust predicate `partial`");
}

#[test]
fn rust_expression_contracts() {
    let output = run_with_args(
        "verify_units/contracts/rust_expressions",
        CMD_VERIFY_TARGETED,
    );
    for (function, result) in [
        ("advance", "SOUND"),
        ("overflow", "UNSOUND"),
        ("wraps", "SOUND"),
        ("allowed", "SOUND"),
        ("forbidden", "UNSOUND"),
        ("below_range", "UNSOUND"),
        ("above_range", "UNSOUND"),
        ("is_in_bounds", "SOUND"),
        ("contradictory", "UNSOUND"),
        ("partial", "UNKNOWN"),
    ] {
        assert_function_result(&output, function, result);
    }
    assert_contain(&output, "#[requires(n < u8::MAX)] | Failed");
    assert_contain(&output, "#[ensures(|result| *result > n)] | Failed");
}

// Assuming `any(A, B)` must keep both cases, also when `B` has facts that only
// the memory model can store.
#[test]
fn any_unsound_01() {
    let output = run_with_args("verify_units/contracts/any_unsound_01", CMD_VERIFY_TARGETED);
    assert_verdicts(&output, &[
        ("UNSOUND", &[
            "Slot::unsound_read_field",
            "Slot::unsound_null_branch",
            "unsound_read_owned",
            "unsound_read_argument",
            "Pair::unsound_read_pair",
            "List::unsound_read_second",
            "unsound_read_second_from_helper",
            "unsound_read_from_large_function",
            "unsound_use_result",
        ]),
        ("UNKNOWN", &["unsound_read_for_zero_sized"]),
    ]);
}

sound_tests_multi! {
    any_sound_01: "verify_units/contracts/any_sound_01" => [
        "Slot::sound_read_field",
        "Slot::sound_keep_field",
        "sound_read_owned",
        "sound_read_argument",
        "sound_read_unless_zero_sized",
        "Pair::sound_read_pair",
        "List::sound_read_second",
        "sound_read_second_from_helper",
        "sound_read_from_large_function",
        "sound_use_result",
    ],
}

// Struct Invariant
#[test]
fn struct_invariant() {
    let output = run_with_args(
        "verify_units/contracts/struct_invariant_01",
        CMD_VERIFY_TARGETED,
    );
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
    let output = run_with_args("verify_units/deref/box_deref", CMD_VERIFY_SCAN);
    assert_not_contain(&output, "function: f");
    // `*box` is a safe deref (skipped), but `transmute::<Box<T>, *mut T>` is a
    // real raw pointer, so its deref must be flagged as an unsafe raw-ptr-deref.
    assert_contain(&output, "raw-ptr-deref");
}

// Call Chain Depth
// Formatting a safe call chain must not make it a scan target.
#[test]
fn call_chain_depth() {
    let output = run_with_args("verify_units/calls/call_chain_depth", CMD_VERIFY_SCAN);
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
    let output = run_with_args(
        "verify_units/calls/interproc_unsafe_callee",
        CMD_VERIFY_TARGETED,
    );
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
        "verify_units/trait_resolution/trait_unsound_01",
        &["verify", "--prepare-targets"],
    );
    assert_contain(&output, "prepare targets for unsafe trait: Buffer");
    assert_contain(&output, "impl for: VecBuf");
    assert_contain(&output, "ensures");
    assert_contain(&output, "[postcond] NonNull(return)");
}

#[test]
fn trait_unsound_verify() {
    let output = run_with_args(
        "verify_units/trait_resolution/trait_unsound_01",
        CMD_VERIFY_TARGETED,
    );
    assert_contain(&output, "unsafe trait impl: Buffer");
    assert_contain(&output, "impl for: VecBuf");
    assert_contain(&output, "ensures");
    assert_contain(&output, "NonNull");
    assert_contain(&output, "result: SOUND");
}

// One mark on an unsafe impl checks the postconditions of a method and the
// unsafe calls in its body.
#[test]
fn marked_impl_checks_bodies() {
    let output = run_with_args(
        "verify_units/trait_resolution/marked_impl_01",
        CMD_VERIFY_TARGETED,
    );
    assert_eq!(output.matches("NonNull | Proved").count(), 3);
    assert_function_result(&output, "<Checked<'_> as First>::first", "SOUND");
    assert_function_result(&output, "<Unchecked<'_> as First>::first", "UNSOUND");
}

// A method of a standard trait uses the trait's bundled contract, even if
// the impl is in another crate.
#[test]
fn std_trait_impl_contract() {
    let output = run_with_args(
        "verify_units/trait_resolution/std_trait_impl_01",
        &["verify", "--mode", "targeted"],
    );
    let alloc = |ty: &str| {
        let method = format!("function: <{ty} as std::alloc::GlobalAlloc>::alloc");
        extract_block_after(&output, &method)
    };
    assert_contain(alloc("Forward"), "ValidNum | Proved");
    assert_contain(alloc("Forward"), "result: SOUND");
    assert_contain(alloc("WrongLayout"), "ValidNum | Failed");
    assert_contain(alloc("WrongLayout"), "result: UNSOUND");
}

#[test]
fn contract_overloads() {
    let output = run_with_args("verify_units/contracts/overloads", CMD_VERIFY_TARGETED);
    assert_contain(&output, "Targets: 5, SOUND: 4, LIKELY SOUND: 0, UNSOUND: 0, UNKNOWN: 1");
    assert_function_result(&output, "ambiguous", "UNKNOWN");
    assert_contain(
        &output,
        "Cannot resolve InBound with 2 arguments (Ambiguous)",
    );
}

#[test]
fn variant_and_resource_contracts() {
    let output = run_with_args(
        "verify_units/contracts/variant_contracts",
        CMD_VERIFY_TARGETED,
    );
    for (name, expected) in [
        ("guarded_error", "SOUND"),
        ("guarded_some_null", "UNSOUND"),
        ("guarded_none", "UNSOUND"),
        ("guarded_ok", "SOUND"),
        ("guarded_input", "SOUND"),
        ("guarded_field", "SOUND"),
    ] {
        assert_function_result(&output, name, expected);
    }
    let nullable = extract_block_after(&output, "function: nullable_result");
    assert_contain(nullable, "any(Null(p), (Align(p), ValidPtr(p))) | Proved");
    assert_contain(nullable, "any(Null(return), (Align(return), ValidPtr(return))) | Proved");
    for (name, result, check) in [
        ("result_error", "SOUND", "NonNull | Proved"),
        ("option_none", "SOUND", "NonNull | Proved"),
        ("result_null", "UNSOUND", "NonNull | Failed"),
        ("option_null", "UNSOUND", "NonNull | Failed"),
        ("present", "SOUND", "Unwrap | Proved"),
        ("absent", "UNSOUND", "Unwrap | Failed"),
        ("reachable", "UNSOUND", "Unreachable | Failed"),
        ("invalid_fd", "UNSOUND", "Opened | Failed"),
        ("unknown_fd", "UNKNOWN", "Opened | Unknown"),
        ("missing_pointee", "UNSOUND", "Pinned | Failed"),
        ("unknown_pin", "UNKNOWN", "Pinned | Unknown"),
        ("met_option", "SOUND", "any(Size::<T>(1): Option, Unreachable()) | Proved"),
        ("unmet_option", "UNSOUND", "any(Size::<T>(1): Option, Unreachable()) | Failed"),
        ("size_suffices", "SOUND", "any(Size::<T>(0): Option, Trait::<T>(Copy): Option) | Proved"),
        ("copy_suffices", "SOUND", "any(Size::<T>(0): Option, Trait::<T>(Copy): Option) | Proved"),
        ("neither_suffices", "UNKNOWN", "any(Size::<T>(0): Option, Trait::<T>(Copy): Option) | Unknown"),
        ("mutation_hazard", "UNKNOWN", "[hazard] ValidString | Unknown"),
    ] {
        assert_function_result(&output, name, result);
        assert_contain(
            extract_block_after(&output, &format!("function: {name}")),
            check,
        );
    }
}

#[test]
fn contract_pointee_types() {
    let output = run_with_args("verify_units/contracts/pointee_types", CMD_VERIFY_TARGETED);
    for name in ["implicit_alignment", "explicit_alignment", "too_short"] {
        assert_function_result(&output, name, "UNSOUND");
    }
    assert_function_result(&output, "zst", "SOUND");
    assert_function_result(&output, "reference", "SOUND");
    assert_function_result(&output, "bad_target", "UNKNOWN");
    assert_contain(&output, "Cannot infer the pointee type for Align(x)");
    let compound = extract_block_after(&output, "function: compound_types");
    for tag in ["Ptr2Ref", "Ptr2RefUninit", "Drop"] {
        assert_contain(compound, &format!("{tag} | Proved"));
        assert_contain(compound, &format!("[hazard] {tag} |"));
    }
}

#[test]
fn rust_struct_invariants() {
    let output = run_with_args("verify_units/contracts/rust_invariants", CMD_VERIFY_TARGETED);
    for (function, result) in [
        ("Buffer::new", "SOUND"),
        ("Buffer::invalid", "UNSOUND"),
        ("Buffer::reset", "SOUND"),
        ("Buffer::break_bound", "UNSOUND"),
        ("Buffer::unchanged", "SOUND"),
        ("Count::zero", "UNSOUND"),
        ("Count::one", "SOUND"),
        ("Count::build", "SOUND"),
        ("Count::bad_step", "UNSOUND"),
        ("Count::bad_entry", "UNSOUND"),
        ("Never::new", "UNSOUND"),
        ("Missing::new", "UNKNOWN"),
        ("Bad::new", "UNKNOWN"),
        ("List::new", "SOUND"),
        ("List::singleton", "SOUND"),
        ("List::cyclic", "UNSOUND"),
        ("List::from_raw", "UNKNOWN"),
        ("List::len", "SOUND"),
        ("List::replace", "UNKNOWN"),
        ("List::close_cycle", "UNKNOWN"),
        ("List::advance", "SOUND"),
        ("Prefix::<T>::prepend", "SOUND"),
        ("Prefix::<T>::wrong_root", "UNKNOWN"),
        ("Prefix::<T>::close_cycle", "UNKNOWN"),
        ("Reset::from_raw", "UNKNOWN"),
        ("Ring::empty", "UNSOUND"),
        ("Ring::cyclic", "SOUND"),
        ("Ring::clear", "UNSOUND"),
        ("Path::singleton", "SOUND"),
        ("Path::reset", "SOUND"),
        ("Range::good", "SOUND"),
        ("Range::bad", "UNSOUND"),
        ("Range::shrink", "UNSOUND"),
        ("WrongArity::new", "UNKNOWN"),
        ("WrongType::new", "UNKNOWN"),
        ("Chain::empty", "SOUND"),
        ("Chain::bad_len", "UNSOUND"),
        ("Ends::empty", "SOUND"),
        ("Ends::bad", "UNSOUND"),
        ("MixedEnds::empty", "UNKNOWN"),
        ("UnusedType::zero", "UNKNOWN"),
        ("NonCopyNode::empty", "UNKNOWN"),
        ("Path::broken", "UNSOUND"),
        ("Path::forget_tail", "UNKNOWN"),
        ("Pair::right_is_null", "SOUND"),
        ("Pair::overwrite", "UNSOUND"),
        ("Malformed::new", "UNKNOWN"),
        ("Pair::duplicate", "UNSOUND"),
        ("Counter::zero", "UNSOUND"),
        ("Counter::one", "SOUND"),
        ("Lowercase::one", "UNKNOWN"),
    ] {
        assert_function_result(&output, function, result);
    }
    assert_contain(&output, "`Ordered`: expected fn(usize, usize) -> bool");
    assert_contain(&output, "`Ordered`: expected fn(usize, usize, bool) -> bool");
    for tag in ["BothNull", "Unbound", "NeedsCopy"] {
        assert_contain(
            &output,
            &format!("signature mismatch for Rust invariant `{tag}`"),
        );
    }
    for method in ["wrong_root", "close_cycle"] {
        let block = extract_block_after(&output, &format!("function: Prefix::<T>::{method}"));
        assert_contain(block, "NoRepeat(start) | Unknown");
    }
    let built = extract_block_after(&output, "function: Count::build");
    assert_contain(built, "exhausted, accumulator moved to return");
    let broken = extract_block_after(&output, "function: Path::broken");
    assert_contain(broken, "NoRepeats(first) | Proved");
    assert_contain(broken, "Connected(last, first) | Failed");
    let cycle = extract_block_after(&output, "function: List::close_cycle");
    assert_contain(cycle, "Acyclic(head) | Unknown");
    assert_contain(&output, "unsupported Rust invariant `ResetHistory`");
    assert_contain(&output, "Acyclic(head) | Failed");
    assert_contain(&output, "Distinct(self) | Failed");
    assert_contain(&output, "Positive(value) | Failed");
    assert_contain(&output, "must start with an uppercase letter");
    assert_contain(&output, "cannot resolve Rust invariant `missing`");
    assert_contain(&output, "signature mismatch for Rust invariant `check`");
}
