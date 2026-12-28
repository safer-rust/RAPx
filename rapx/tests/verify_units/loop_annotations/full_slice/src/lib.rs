#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

use std::mem::MaybeUninit;

#[rapx::requires(Init(_buf, u32, _len))]
unsafe fn require_initialized_slice(_buf: &[MaybeUninit<u32>], _len: usize) {}

#[rapx::verify]
pub fn full_slice(buf: &mut [MaybeUninit<u32>]) {
    let len = buf.len();
    let mut i = 0;
    #[rapx::loops::invariant(i <= len, Init(buf, u32, i))]
    while i < len {
        buf[i] = MaybeUninit::new(42);
        i += 1;
    }
    unsafe { require_initialized_slice(buf, len) };
}

#[rapx::verify]
pub fn full_slice_iter_mut(buf: &mut [MaybeUninit<u32>]) {
    let len = buf.len();
    #[rapx::loops::invariant(i <= len, Init(buf, u32, i))]
    for (i, slot) in buf.iter_mut().enumerate() {
        slot.write(42);
    }
    unsafe { require_initialized_slice(buf, len) };
}

#[inline(never)]
fn slice_len_leaf(buf: &[MaybeUninit<u32>]) -> usize {
    buf.len()
}

macro_rules! slice_len_forward {
    ($name:ident, $inner:ident) => {
        #[inline(never)]
        fn $name(buf: &[MaybeUninit<u32>]) -> usize {
            $inner(buf)
        }
    };
}

slice_len_forward!(slice_len_1, slice_len_leaf);
slice_len_forward!(slice_len_2, slice_len_1);
slice_len_forward!(slice_len_3, slice_len_2);
slice_len_forward!(slice_len_4, slice_len_3);
slice_len_forward!(slice_len_5, slice_len_4);
slice_len_forward!(slice_len_6, slice_len_5);
slice_len_forward!(slice_len_7, slice_len_6);
slice_len_forward!(slice_len_8, slice_len_7);
slice_len_forward!(slice_len_9, slice_len_8);
slice_len_forward!(slice_len_10, slice_len_9);
slice_len_forward!(slice_len_11, slice_len_10);
slice_len_forward!(slice_len_12, slice_len_11);
slice_len_forward!(slice_len_13, slice_len_12);

#[rapx::verify]
pub fn full_slice_deep_metadata(buf: &mut [MaybeUninit<u32>]) {
    let len = slice_len_13(buf);
    let mut i = 0;
    #[rapx::loops::invariant(i <= len, Init(buf, u32, i))]
    while i < len {
        buf[i] = MaybeUninit::new(42);
        i += 1;
    }
    unsafe { require_initialized_slice(buf, len) };
}
