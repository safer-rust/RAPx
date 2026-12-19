#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

// A decoder failure returns the sentinel used for a missing bit.
fn decode_bit(frame: u32) -> u32 {
    std::panic::catch_unwind(|| (frame & 0xff).ilog2()).unwrap_or(32)
}

/// # Safety
/// The shift amount must be smaller than 32.
#[rapx::verify]
#[rapx::requires(ValidNum(bit < 32), kind = "precond")]
unsafe fn bit_mask(bit: u32) -> u32 {
    unsafe { 1u32.unchecked_shl(bit) }
}

/// Return the first decoded mask, or bit zero if the input is exhausted.
#[rapx::verify]
pub fn first_valid_mask(mut frame: u32, end: u32) -> u32 {
    let mut bit = 32;
    #[rapx::loops::invariant(bit <= 32)]
    #[rapx::loops::ensures(bit < 32)]
    while bit == 32 {
        if frame >= end {
            bit = 0;
            break;
        }
        let candidate = decode_bit(frame);
        if candidate < 32 {
            bit = candidate;
        }
        frame += 1;
    }
    // SAFETY: a decoded bit is below 32; exhaustion selects bit zero.
    unsafe { bit_mask(bit) }
}

#[test]
fn mask_and_sentinel_exits() {
    assert_eq!(first_valid_mask(16, 16), 1);
    assert_eq!(first_valid_mask(8, 10), 8);
    assert_eq!(first_valid_mask(256, 257), 1);
    assert_eq!(first_valid_mask(256, 259), 1);
}
