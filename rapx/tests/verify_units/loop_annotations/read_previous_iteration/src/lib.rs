#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

use std::mem::MaybeUninit;

#[rapx::verify]
pub fn read_previous_iteration(buf: &mut [MaybeUninit<u32>; 4]) {
    buf[0] = MaybeUninit::new(1);
    let mut i = 1;
    #[rapx::loops::invariant(1 <= i, i <= 4, Init(buf, u32, i))]
    while i < 4 {
        let previous = *unsafe { buf[i - 1].assume_init_ref() };
        buf[i] = MaybeUninit::new(previous);
        i += 1;
    }
}
