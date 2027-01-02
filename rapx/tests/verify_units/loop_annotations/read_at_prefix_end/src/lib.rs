#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

use std::mem::MaybeUninit;

#[rapx::verify]
pub fn read_at_prefix_end(buf: &mut [MaybeUninit<u32>; 4]) {
    buf[0] = MaybeUninit::new(42);
    buf[1] = MaybeUninit::new(42);
    buf[2] = MaybeUninit::new(42);
    buf[3] = MaybeUninit::new(42);
    let mut i = 0;
    // The invariant guarantees the elements strictly before i. Rewriting
    // slot i after reading it cannot establish that the earlier read was valid.
    #[rapx::loops::invariant(i <= 4, Init::<u32>(buf, i))]
    while i < 4 {
        let current = *unsafe { buf[i].assume_init_ref() };
        buf[i] = MaybeUninit::new(current);
        i += 1;
    }
}
