#![feature(register_tool)]
#![register_tool(rapx)]
#![feature(core_intrinsics)]
#![allow(dead_code, internal_features)]
#![deny(unsafe_op_in_unsafe_fn)]

use std::intrinsics::exact_div;

// SOUND: the body of `<[T]>::as_chunks_unchecked`. The `len / N` chunks of
// `[T; N]` cover exactly the bytes of `s`.
#[rapx::verify]
#[rapx::requires(ValidNum(N, "[1,)"))]
#[rapx::requires(ValidNum(len(s) % N == 0))]
pub unsafe fn sound_array_chunks<T, const N: usize>(s: &[T]) -> &[[T; N]] {
    let new_len = unsafe { exact_div(s.len(), N) };
    unsafe { std::slice::from_raw_parts(s.as_ptr().cast(), new_len) }
}
