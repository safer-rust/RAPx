#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

use std::mem::MaybeUninit;

// Use an explicit count so the checkpoint asks about the entire buffer.
#[rapx::requires(Init::<u32>(_buf, 4))]
unsafe fn require_initialized(_buf: &[MaybeUninit<u32>; 4]) {}

#[rapx::verify]
#[rapx::requires(Init::<u32>(buf, 4))]
pub fn read_after_previous_overwrite(buf: &mut [MaybeUninit<u32>; 4]) {
    let mut i = 0;
    #[rapx::loops::invariant(Init::<u32>(buf, 3))]
    while i < 2 {
        unsafe { require_initialized(buf) };
        buf[3] = MaybeUninit::uninit();
        i += 1;
    }
}
