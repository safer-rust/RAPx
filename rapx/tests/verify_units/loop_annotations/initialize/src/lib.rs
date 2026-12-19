#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

use std::mem::MaybeUninit;

#[rapx::verify]
pub fn initialize<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    // On loop exit, all N slots must contain initialized u32 values.
    #[rapx::loops::ensures(Init(buf, u32, N))]
    for slot in buf.iter_mut() {
        slot.write(42);
    }
}
