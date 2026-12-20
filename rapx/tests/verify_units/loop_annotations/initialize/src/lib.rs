#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

use std::mem::MaybeUninit;

#[rapx::verify]
pub fn initialize<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    // Each iteration initializes one slot.
    #[rapx::loops::invariant(_i <= N, Init(buf, u32, _i))]
    for (_i, slot) in buf.iter_mut().enumerate() {
        slot.write(42);
    }
}
