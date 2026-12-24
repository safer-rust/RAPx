// User-Defined DSL Contract (pred!) Case
sound_tests! {
    dsl_custom_def: "verify_units/contracts/dsl_custom_def" => "sound_read",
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

#[test]
fn contract_overloads() {
    let output = run_with_args(
        "verify_units/contracts/overloads",
        &["verify", "--mode", "targeted", "--debug-contracts"],
    );
    assert_contain(&output, "index_in_bounds(i, s.len())");
    assert_contain(&output, "within_allocation(p, size_of(T) * 1)");
    assert_contain(&output, "Allocated(p, u32, 1, Global)");
    assert_contain(&output, "NonNull(raw)");
    assert_contain(&output, "Align(raw, u16)");
    assert_contain(&output, "ValidNum(n <= 42)");
    assert_contain(&output, "NonNull(mem(slot))");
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
    for (name, result, check) in [
        ("present", "SOUND", "Unwrap | Proved"),
        ("absent", "UNSOUND", "Unwrap | Failed"),
        ("reachable", "UNSOUND", "Unreachable | Failed"),
        ("invalid_fd", "UNSOUND", "Opened | Failed"),
        ("unknown_fd", "UNKNOWN", "Opened | Unknown"),
        ("missing_pointee", "UNSOUND", "Pinned | Failed"),
        ("unknown_pin", "UNKNOWN", "Pinned | Unknown"),
    ] {
        assert_function_result(&output, name, result);
        assert_contain(
            extract_block_after(&output, &format!("function: {name}")),
            check,
        );
    }
}
