#![feature(register_tool)]
#![register_tool(rapx)]
#![feature(core_intrinsics)]
#![allow(dead_code, internal_features)]
#![deny(unsafe_op_in_unsafe_fn)]

use std::intrinsics::{unchecked_add, unchecked_mul, unchecked_shl, unchecked_shr, unchecked_sub};

// UNSOUND: rustc lowers each `unchecked_*` intrinsic call to a MIR binary
// operation, not a call. Each operation must still meet the intrinsic's
// precondition, and each contract here is too weak for it.

// `a - b` overflows when `b > a`, for example `a = 0` and `b = 1`.
#[rapx::verify]
#[rapx::requires(ValidNum(b, "[0,10]"))]
pub unsafe fn sub_unbounded(a: usize, b: usize) -> usize {
    unsafe { unchecked_sub(a, b) }
}

// `a + b` overflows when `a = usize::MAX` and `b > 0`.
#[rapx::verify]
#[rapx::requires(ValidNum(b, "[0,10]"))]
pub unsafe fn add_unbounded(a: usize, b: usize) -> usize {
    unsafe { unchecked_add(a, b) }
}

// `a * b` overflows when `a = usize::MAX` and `b > 1`.
#[rapx::verify]
#[rapx::requires(ValidNum(b, "[0,10]"))]
pub unsafe fn mul_unbounded(a: usize, b: usize) -> usize {
    unsafe { unchecked_mul(a, b) }
}

// A signed `a - b` overflows below `i32::MIN`.
#[rapx::verify]
#[rapx::requires(ValidNum(b, "[0,10]"))]
pub unsafe fn sub_signed_unbounded(a: i32, b: i32) -> i32 {
    unsafe { unchecked_sub(a, b) }
}

// The shift amount can be 32.
#[rapx::verify]
#[rapx::requires(ValidNum(b, "[0,32]"))]
pub unsafe fn shl_unbounded(a: u32, b: u32) -> u32 {
    unsafe { unchecked_shl(a, b) }
}

// The shift amount can be 64. The bound comes from `a`, not from the type of
// `b`.
#[rapx::verify]
#[rapx::requires(ValidNum(b, "[0,64]"))]
pub unsafe fn shr_unbounded(a: i64, b: u32) -> i64 {
    unsafe { unchecked_shr(a, b) }
}
