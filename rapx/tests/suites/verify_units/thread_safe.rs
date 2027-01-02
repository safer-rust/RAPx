// Thread-Safety (Send/Sync) Auto-Trait Cases
#[test]
fn thread_safe_sound_cases() {
    let output = run_with_args("verify_units/thread_safe/thread_safe_sound_01", CMD_VERIFY_TARGETED);
    assert_contain(&output, "unsafe impl Send for ReadOnlyPtr");
    let recursive = extract_block_after(&output, "unsafe impl Send for Recursive");
    assert_contain(recursive.split("unsafe impl ").next().unwrap(), "verdict: SAFE");
    assert_contain(&output, "unsafe impl Send for MyRc");
    assert_contain(&output, "unsafe impl Send for MyCell");
    assert_contain(&output, "unsafe impl Sync for MyCell");
    assert_contain(&output, "RefSend::<MyCell>() => FAILED");
    assert_contain(&output, "unsafe impl Sync for MutexCell");
    assert_contain(&output, "RefSend::<MutexCell>() => PROVED");
    assert_contain(&output, "verdict: SAFE");
}

#[test]
fn thread_safe_atomic_update_cases() {
    let output = run_with_args(
        "verify_units/thread_safe/thread_safe_atomic_update_01",
        CMD_VERIFY_TARGETED,
    );
    assert_contain(&output, "unsafe impl Send for MyArc");
    assert_contain(&output, "verdict: SAFE");
}

#[test]
fn thread_safe_unsound_cases() {
    let output = run_with_args("verify_units/thread_safe/thread_safe_unsound_01", CMD_VERIFY_TARGETED);
    assert_contain(&output, "unsafe impl Send for RcHolder");
    assert_contain(&output, "NoRawPtr::<RcHolder>() => FAILED");
    assert_contain(&output, "unsafe impl Send for MyRc");
    assert_contain(&output, "NoRawPtr::<MyRc>() => FAILED");
    assert_contain(&output, "verdict: UNSAFE");
}

#[test]
fn thread_safe_generic_sound_cases() {
    let output = run_with_args(
        "verify_units/thread_safe/thread_safe_generic_sound_01",
        CMD_VERIFY_TARGETED,
    );
    assert_contain(&output, "unsafe impl Send for MyRcGeneric");
    assert_contain(&output, "ContainNoType::<MyRcGeneric<T>>(");
    assert_contain(&output, "=> PROVED");
    assert_contain(&output, "unsafe impl Sync for MyRcGeneric");
    assert_contain(&output, "RefSend::<MyRcGeneric<T>>() => FAILED");
}

#[test]
fn thread_safe_generic_unsound_cases() {
    let output = run_with_args(
        "verify_units/thread_safe/thread_safe_generic_unsound_01",
        CMD_VERIFY_TARGETED,
    );
    assert_contain(&output, "unsafe impl Send for MyRcGeneric");
    assert_contain(&output, "ContainNoType::<MyRcGeneric<T>>(");
    assert_contain(&output, "=> UNKNOWN");
    assert_contain(&output, "unsafe impl Sync for MyRcGeneric");
    assert_contain(&output, "RefSend::<MyRcGeneric<T>>() => FAILED");
}

#[test]
fn cast_reinterpret_sound() {
    let output = run_with_args(
        "verify_units/vm/cast_reinterpret_sound_01",
        CMD_VERIFY_TARGETED,
    );
    assert_function_result(&output, "roundtrip", "SOUND");
    assert_function_result(&output, "field_to_byte", "SOUND");
}
