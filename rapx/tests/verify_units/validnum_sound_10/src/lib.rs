#![feature(register_tool)]
#![register_tool(rapx)]
#![feature(core_intrinsics)]
#![allow(dead_code, internal_features)]
#![deny(unsafe_op_in_unsafe_fn)]

use std::intrinsics::{unchecked_shl, unchecked_shr, unchecked_sub};
use std::slice::from_raw_parts;

// SOUND: `<[T]>::split_at_unchecked`. `mid <= s.len()`, so
// `unchecked_sub(len, mid)` does not overflow.
#[rapx::verify]
#[rapx::requires(ValidNum(mid, "[0,s.len()]"))]
pub unsafe fn split<T>(s: &[T], mid: usize) -> (&[T], &[T]) {
    let len = s.len();
    let ptr = s.as_ptr();
    unsafe { (from_raw_parts(ptr, mid), from_raw_parts(ptr.add(mid), unchecked_sub(len, mid))) }
}

// SOUND: both operands are in `[0, 100]`, so the signed difference fits `i32`.
#[rapx::verify]
#[rapx::requires(ValidNum(a, "[0,100]"))]
#[rapx::requires(ValidNum(b, "[0,100]"))]
pub unsafe fn sub_signed(a: i32, b: i32) -> i32 {
    unsafe { unchecked_sub(a, b) }
}

// SOUND: the shift amount is less than 32.
#[rapx::verify]
#[rapx::requires(ValidNum(b, "[0,31]"))]
pub unsafe fn shl_in_range(a: u32, b: u32) -> u32 {
    unsafe { unchecked_shl(a, b) }
}

// SOUND: the shift amount is less than 64, the bit width of `a`.
#[rapx::verify]
#[rapx::requires(ValidNum(b, "[0,63]"))]
pub unsafe fn shr_in_range(a: i64, b: u32) -> i64 {
    unsafe { unchecked_shr(a, b) }
}
