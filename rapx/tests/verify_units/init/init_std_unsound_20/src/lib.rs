#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]
#![deny(unsafe_op_in_unsafe_fn)]

use std::mem::MaybeUninit;

// UNSOUND: the elements of `s` may be uninitialized, but the result reads them
// as `[T; N]`. `[T; N]` has no known layout here and must not count as a ZST.
#[rapx::verify]
#[rapx::requires(ValidNum(N, "[1,)"))]
pub unsafe fn unsound_uninit_array_chunks<T, const N: usize>(s: &[MaybeUninit<T>]) -> &[[T; N]] {
    unsafe { std::slice::from_raw_parts(s.as_ptr().cast::<[T; N]>(), s.len() / N) }
}
