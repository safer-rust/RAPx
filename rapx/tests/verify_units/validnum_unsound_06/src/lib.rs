#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

// Regression for https://github.com/safer-rust/RAPx/issues/363
// Rust bounds `len * size_of::<T>()` by `isize::MAX`, not `len`. A ZST slice
// can have `usize::MAX` elements, e.g. `vec![(); usize::MAX]`.

// UNSOUND: overflows when `T` is a ZST and `s.len() == usize::MAX`.
#[rapx::verify]
pub fn unsound_generic_len_plus_one<T>(s: &[T]) -> usize {
    unsafe { s.len().unchecked_add(1) }
}

// UNSOUND: the same overflow with a concrete ZST.
#[rapx::verify]
pub fn unsound_zst_len_plus_one(s: &[()]) -> usize {
    unsafe { s.len().unchecked_add(1) }
}

// UNSOUND: a trait bound does not rule out a ZST, and the largest
// implementor size does not bound smaller types.
#[rapx::verify]
pub fn unsound_bounded_len_times_4<T: Copy>(s: &[T]) -> usize {
    unsafe { s.len().unchecked_mul(4) }
}
