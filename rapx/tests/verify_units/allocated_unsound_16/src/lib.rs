#![feature(register_tool)]
#![register_tool(rapx)]
#![feature(core_intrinsics)]
#![allow(dead_code, internal_features)]
#![deny(unsafe_op_in_unsafe_fn)]

use std::intrinsics::unchecked_sub;
use std::slice::from_raw_parts;

// UNSOUND: the body of `<[T]>::split_at_unchecked`, but both views in the
// returned tuple point into `local`, whose storage dies when the function
// returns. Each tuple field must meet the exit invariants of `&[u32]`.
#[rapx::verify]
#[rapx::requires(ValidNum(mid, "[0,4]"))]
pub unsafe fn split_local<'a>(_s: &'a [u32], mid: usize) -> (&'a [u32], &'a [u32]) {
    let local = [0u32; 4];
    let len = local.len();
    let ptr = local.as_ptr();
    unsafe { (from_raw_parts(ptr, mid), from_raw_parts(ptr.add(mid), unchecked_sub(len, mid))) }
}

// UNSOUND: only the second field points into `local`.
#[rapx::verify]
#[rapx::requires(ValidNum(mid, "[0,s.len()]"))]
pub unsafe fn split_local_second<'a>(s: &'a [u32], mid: usize) -> (&'a [u32], &'a [u32]) {
    let local = [0u32; 4];
    let ptr = s.as_ptr();
    unsafe { (from_raw_parts(ptr, mid), from_raw_parts(local.as_ptr(), 4)) }
}

// UNSOUND: `split_local` with a call that may panic before the tuple is built.
// Only the unwind exit skips the returned views; the normal return still
// fails.
#[rapx::verify]
pub fn split_local_after_call<'a, F: FnMut(&mut u32) -> bool>(
    _s: &'a [u32],
    mut f: F,
) -> (&'a [u32], &'a [u32]) {
    let mut local = [0u32; 4];
    let _ = f(&mut local[0]);
    let ptr = local.as_ptr();
    unsafe { (from_raw_parts(ptr, 2), from_raw_parts(ptr.add(2), 2)) }
}
