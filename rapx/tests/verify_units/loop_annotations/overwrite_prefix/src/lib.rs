#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

use std::mem::MaybeUninit;

#[rapx::requires(Init(_buf, u32, 1))]
unsafe fn require_first(_buf: &[MaybeUninit<u32>; 4]) {}

#[rapx::verify]
pub fn overwrite_prefix(buf: &mut [MaybeUninit<u32>; 4]) {
    buf[0] = MaybeUninit::new(42);
    let mut i = 0;
    #[rapx::loops::invariant(i <= 2, Init(buf, u32, 1))]
    #[rapx::loops::ensures(Init(buf, u32, 1))]
    while i < 2 {
        buf[0] = MaybeUninit::uninit();
        i += 1;
    }
    // An empty checkpoint body isolates the contract from an actual read.
    unsafe { require_first(buf) };
}
