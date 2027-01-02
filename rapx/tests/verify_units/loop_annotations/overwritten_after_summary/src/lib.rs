#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

use std::mem::MaybeUninit;

// Use an explicit count so the checkpoint asks about the entire buffer.
#[rapx::requires(Init::<u32>(_buf, 4))]
unsafe fn require_initialized(_buf: &[MaybeUninit<u32>; 4]) {}

#[rapx::verify]
pub fn overwritten_after_summary(buf: &mut [MaybeUninit<u32>; 4]) {
    let mut i = 0;
    #[rapx::loops::invariant(i <= 4, Init::<u32>(buf, i))]
    while i < 4 {
        buf[i] = MaybeUninit::new(42);
        i += 1;
    }
    buf[3] = MaybeUninit::uninit();
    unsafe { require_initialized(buf) };
}
