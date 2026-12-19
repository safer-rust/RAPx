#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

// Class codes for the 32-bit positions of a word.
static CLASS: [u8; 32] = *b"0123456789abcdefghijklmnopqrstuv";

/// # Safety
/// `slot` must be a valid index into the 32-entry table.
#[rapx::verify]
#[rapx::requires(ValidNum(slot < 32), kind = "precond")]
unsafe fn lookup(slot: usize) -> u8 {
    unsafe { *CLASS.get_unchecked(slot) }
}

// Each complete word advances the index through all 32 table entries.
#[rapx::verify]
pub fn class_after_word(n: usize) -> u8 {
    let mut seen = 0usize;
    let mut slot = 0usize;
    #[rapx::loops::invariant(slot < 32)]
    while seen < n {
        slot = if slot == 31 { 0 } else { slot + 1 };
        seen += 1;
    }
    // Only a completed word reaches the lookup, including for n = 32.
    if seen >= 32 {
        unsafe { lookup(slot) }
    } else {
        0
    }
}

#[test]
fn wraps_at_word_boundaries() {
    assert_eq!(class_after_word(31), 0);
    assert_eq!(class_after_word(32), b'0');
    assert_eq!(class_after_word(63), b'v');
    assert_eq!(class_after_word(64), b'0');
}
