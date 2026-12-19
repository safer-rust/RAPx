#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

use std::mem::MaybeUninit;

#[rapx::requires(Init(_buf, u32, _len))]
unsafe fn require_slice(_buf: &[MaybeUninit<u32>], _len: usize) {}

#[rapx::verify]
pub fn certified_slice(buf: &mut [MaybeUninit<u32>]) {
    let len = buf.len();
    let mut i = 0;
    #[rapx::loops::invariant(i <= len, Init(buf, u32, i))]
    #[rapx::loops::ensures(Init(buf, u32, len))]
    while i < len {
        buf[i] = MaybeUninit::new(42);
        i += 1;
    }
    unsafe { require_slice(buf, len) };
}
