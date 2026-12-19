// User-Defined DSL Contract (pred!) Case
sound_tests! {
    dsl_custom_def: "verify_units/contracts/dsl_custom_def" => "sound_read",
}

// Struct Invariant
#[test]
fn struct_invariant() {
    let output = run_with_args("verify_units/contracts/struct_invariant_01", CMD_VERIFY_TARGETED);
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

// Self-recursive Callee
// A self-recursive callee is truncated by the inline-depth bound. Its return
// value feeds `ptr.add`; the base case (no recursion) keeps the offset bounded
// (`InBound | Proved`), while the truncated recursion makes the offset
// unprovable (`Unknown (incomplete inline)`). The call summary must stay
// cycle-detected (no overflow).
#[test]
fn self_recursive_callee() {
    let output = run_with_args("verify_units/calls/self_recursive_callee", CMD_VERIFY_TARGETED);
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
    let output = run_with_args("verify_units/calls/interproc_unsafe_callee", CMD_VERIFY_TARGETED);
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
    let output = run_with_args("verify_units/trait_resolution/trait_unsound_01", CMD_VERIFY_TARGETED);
    assert_contain(&output, "unsafe trait impl: Buffer");
    assert_contain(&output, "impl for: VecBuf");
    assert_contain(&output, "ensures");
    assert_contain(&output, "NonNull");
    assert_contain(&output, "result: SOUND");
}

#[test]
fn trait_method_postcond_verify() {
    let output = run_with_args("verify_units/contracts/trait_method_postcond_01", CMD_VERIFY_TARGETED);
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
