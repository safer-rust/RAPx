#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

use std::mem::MaybeUninit;

#[rapx::requires(Init(_buf, u32, 4))]
unsafe fn require_initialized(_buf: &[MaybeUninit<u32>; 4]) {}

#[rapx::verify]
#[rapx::requires(Init(buf, u32, 4))]
pub fn break_overwrites_tail(buf: &mut [MaybeUninit<u32>; 4], stop: bool, mut rounds: usize) {
    #[rapx::loops::ensures(Init(buf, u32, 3))]
    while rounds > 0 {
        if stop {
            buf[3] = MaybeUninit::uninit();
            break;
        }
        rounds -= 1;
    }
    unsafe { require_initialized(buf) };
}
