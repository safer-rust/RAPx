#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

use std::mem::MaybeUninit;

#[rapx::requires(Init::<u32>(buf, N))]
unsafe fn require_initialized<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    let _ = buf;
}

#[rapx::verify]
pub fn initialize_then_count<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    let mut range = 0..N;
    #[rapx::loops::invariant(range.start <= N, Init::<u32>(buf, range.start))]
    while let Some(i) = range.next() {
        buf[i].write(42);
    }
    let mut count = 0;
    #[rapx::loops::invariant(count <= N)]
    while count < N {
        count += 1;
    }
    unsafe { require_initialized(buf) };
}
