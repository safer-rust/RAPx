#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

use std::mem::MaybeUninit;

// Use an explicit count so the checkpoint asks about the entire buffer.
#[rapx::requires(Init::<u32>(_buf, 4))]
unsafe fn require_initialized(_buf: &[MaybeUninit<u32>; 4]) {}

#[rapx::verify]
#[rapx::requires(Init::<u32>(alternate, 3))]
pub fn rebound_buffer<'a>(
    mut buf: &'a mut [MaybeUninit<u32>; 4],
    alternate: &'a mut [MaybeUninit<u32>; 4],
    rounds: usize,
) {
    if rounds > 0 {
        buf = alternate;
    }
    let mut i = 0;
    #[rapx::loops::invariant(Init::<u32>(buf, 3))]
    while i < rounds {
        unsafe { require_initialized(buf) };
        i += 1;
    }
}
