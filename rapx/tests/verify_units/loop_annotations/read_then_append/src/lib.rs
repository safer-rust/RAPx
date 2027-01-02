#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

use std::mem::MaybeUninit;

#[rapx::requires(Init::<u32>(_buf, 4))]
unsafe fn require_array(_buf: &[MaybeUninit<u32>; 4]) {}

#[rapx::verify]
pub fn read_then_append(buf: &mut [MaybeUninit<u32>; 4]) {
    buf[0] = MaybeUninit::new(42);
    let mut i = 1;
    #[rapx::loops::invariant(1 <= i, i <= 4, Init::<u32>(buf, i))]
    while i < 4 {
        let previous = *unsafe { buf[i - 1].assume_init_ref() };
        buf[i] = MaybeUninit::new(previous);
        i += 1;
    }
    unsafe { require_array(buf) };
}
