#![feature(register_tool)]
#![register_tool(rapx)]
#![feature(core_intrinsics)]
#![allow(internal_features)]

use std::intrinsics::unchecked_sub;
use std::slice::from_raw_parts;

/// UNSOUND: the body of `<[T]>::split_at_unchecked`, but both returned views
/// claim a region `'b` not tied to `'a`. The views sit in a returned tuple,
/// so the escape check has to follow the tuple field.
#[rapx::verify]
#[rapx::requires(ValidNum(mid, "[0,s.len()]"))]
pub unsafe fn split_unbounded<'a, 'b, T>(s: &'a [T], mid: usize) -> (&'b [T], &'b [T]) {
    let len = s.len();
    let ptr = s.as_ptr();
    unsafe { (from_raw_parts(ptr, mid), from_raw_parts(ptr.add(mid), unchecked_sub(len, mid))) }
}

/// UNSOUND: only the second view claims the unbounded region `'b`.
#[rapx::verify]
#[rapx::requires(ValidNum(mid, "[0,s.len()]"))]
pub unsafe fn split_second_unbounded<'a, 'b, T>(s: &'a [T], mid: usize) -> (&'a [T], &'b [T]) {
    let len = s.len();
    let ptr = s.as_ptr();
    unsafe { (from_raw_parts(ptr, mid), from_raw_parts(ptr.add(mid), unchecked_sub(len, mid))) }
}
