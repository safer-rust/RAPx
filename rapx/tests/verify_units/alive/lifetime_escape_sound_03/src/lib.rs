#![feature(register_tool)]
#![register_tool(rapx)]
#![feature(core_intrinsics)]
#![allow(internal_features)]

use std::intrinsics::unchecked_sub;
use std::slice::from_raw_parts;

/// SOUND: `<[T]>::split_at_unchecked`. Both views in the returned tuple keep
/// the region `'a` of `s`.
#[rapx::verify]
#[rapx::requires(ValidNum(mid, "[0,s.len()]"))]
pub unsafe fn split_bounded<'a, T>(s: &'a [T], mid: usize) -> (&'a [T], &'a [T]) {
    let len = s.len();
    let ptr = s.as_ptr();
    unsafe { (from_raw_parts(ptr, mid), from_raw_parts(ptr.add(mid), unchecked_sub(len, mid))) }
}

/// SOUND: each tuple field has its own region, and each view comes from the
/// parameter with that region.
#[rapx::verify]
pub unsafe fn two_sources<'a, 'b, T>(s: &'a [T], t: &'b [T]) -> (&'a [T], &'b [T]) {
    unsafe { (from_raw_parts(s.as_ptr(), s.len()), from_raw_parts(t.as_ptr(), t.len())) }
}
