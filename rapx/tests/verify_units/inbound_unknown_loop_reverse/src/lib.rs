#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

// Decrementing a positive end gives an index strictly below len.
#[rapx::verify]
pub fn clear_backwards(bytes: &mut [u8]) {
    let len = bytes.len();
    let mut end = len;
    #[rapx::loop_invariant(end <= len)]
    while end > 0 {
        end -= 1;
        // SAFETY: end is the previous positive end minus one, and len is unchanged.
        unsafe { *bytes.get_unchecked_mut(end) = 0 };
    }
}
