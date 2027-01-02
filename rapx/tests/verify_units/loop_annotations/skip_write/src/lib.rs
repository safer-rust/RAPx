#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

use std::mem::MaybeUninit;

#[rapx::requires(Init::<u32>(_buf, 4))]
unsafe fn require_array(_buf: &[MaybeUninit<u32>; 4]) {}

#[rapx::verify]
pub fn skip_write(buf: &mut [MaybeUninit<u32>; 4], skip: bool) {
    let mut i = 0;
    #[rapx::loops::invariant(i <= 4, Init::<u32>(buf, i))]
    while i < 4 {
        if !skip {
            buf[i] = MaybeUninit::new(42);
        }
        i += 1;
    }
    unsafe { require_array(buf) };
}
