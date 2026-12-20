#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

use std::mem::MaybeUninit;

#[rapx::requires(Init(_buf, u32, 4))]
unsafe fn require_array(_buf: &[MaybeUninit<u32>; 4]) {}

#[rapx::verify]
pub fn skip_write(buf: &mut [MaybeUninit<u32>; 4], skip: bool) {
    let mut i = 0;
    #[rapx::loops::invariant(i <= 4, Init(buf, u32, i))]
    #[rapx::loops::ensures(Init(buf, u32, 4))]
    while i < 4 {
        if !skip {
            buf[i] = MaybeUninit::new(42);
        }
        i += 1;
    }
    unsafe { require_array(buf) };
}
