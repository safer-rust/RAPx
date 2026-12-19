#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

use std::mem::MaybeUninit;

#[rapx::requires(Init(_buf, u32, 4))]
unsafe fn require_array(_buf: &[MaybeUninit<u32>; 4]) {}

#[rapx::verify]
pub fn read_then_append(buf: &mut [MaybeUninit<u32>; 4]) {
    buf[0] = MaybeUninit::new(42);
    let mut i = 1;
    #[rapx::loops::invariant(1 <= i, i <= 4, Init(buf, u32, i))]
    #[rapx::loops::ensures(Init(buf, u32, 4))]
    while i < 4 {
        let previous = *unsafe { buf[i - 1].assume_init_ref() };
        buf[i] = MaybeUninit::new(previous);
        i += 1;
    }
    unsafe { require_array(buf) };
}
