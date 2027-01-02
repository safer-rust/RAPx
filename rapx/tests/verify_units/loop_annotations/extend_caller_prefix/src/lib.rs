#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

use std::mem::MaybeUninit;

#[rapx::requires(Init::<u32>(_buf, 4))]
unsafe fn require_array(_buf: &[MaybeUninit<u32>; 4]) {}

#[rapx::verify]
#[rapx::requires(Init::<u32>(buf, 2))]
pub fn extend_caller_prefix(buf: &mut [MaybeUninit<u32>; 4]) {
    let mut i = 2;
    #[rapx::loops::invariant(i <= 4, Init::<u32>(buf, i))]
    while i < 4 {
        buf[i] = MaybeUninit::new(42);
        i += 1;
    }
    unsafe { require_array(buf) };
}
