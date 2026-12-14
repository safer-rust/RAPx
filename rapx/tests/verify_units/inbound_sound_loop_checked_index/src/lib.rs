#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

// The caller checks the result of this floating-point computation before saving it.
fn candidate_index(sample: u32) -> usize {
    ((sample as f64).sqrt() * 0.25) as usize
}

/// # Safety
/// The index must be below eight.
#[rapx::verify]
#[rapx::requires(ValidNum(index < 8), kind = "precond")]
unsafe fn lookup_byte(index: usize) -> u8 {
    unsafe { *b"abcdefgh".get_unchecked(index) }
}

// Synthetic regression: only the caller's check is needed to justify the lookup.
#[rapx::verify]
pub fn last_checked_lookup(mut sample: u32, end: u32) -> u8 {
    let mut index = 0usize;
    #[rapx::loop_invariant(index < 8)]
    while sample < end {
        let candidate = candidate_index(sample);
        if candidate < 8 {
            index = candidate;
        }
        sample += 1;
    }
    // SAFETY: the initial index is zero and every replacement is below eight.
    unsafe { lookup_byte(index) }
}

#[test]
fn accepts_only_in_bounds_indices() {
    assert_eq!(last_checked_lookup(0, 0), b'a');
    assert_eq!(last_checked_lookup(63, 65), b'c');
    assert_eq!(last_checked_lookup(0, 1200), b'h');
    assert_eq!(last_checked_lookup(1024, 1200), b'a');
    assert_eq!(last_checked_lookup(u32::MAX - 1, u32::MAX), b'a');
}
