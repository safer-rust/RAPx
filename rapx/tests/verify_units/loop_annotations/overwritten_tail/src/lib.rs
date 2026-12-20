#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

use std::mem::MaybeUninit;

// Use an explicit count so the checkpoint asks about the entire buffer.
#[rapx::requires(Init(_buf, u32, 4))]
unsafe fn require_initialized(_buf: &[MaybeUninit<u32>; 4]) {}

#[rapx::verify]
#[rapx::requires(Init(buf, u32, 4))]
pub fn overwritten_tail(buf: &mut [MaybeUninit<u32>; 4]) {
    let mut i = 3;
    #[rapx::loops::ensures(Init(buf, u32, 3))]
    while i < 4 {
        buf[i] = MaybeUninit::uninit();
        i += 1;
    }
    unsafe { require_initialized(buf) };
}
