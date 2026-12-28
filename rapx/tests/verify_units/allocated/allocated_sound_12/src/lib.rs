#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]
#![deny(unsafe_op_in_unsafe_fn)]

use std::slice::{from_raw_parts, from_raw_parts_mut};

// SOUND: the view of `local` is only read inside the function. The returned
// tuple holds a view of `s` and a copied integer.
#[rapx::verify]
pub unsafe fn local_used_inside<'a>(s: &'a [u32]) -> (&'a [u32], u32) {
    let local = [7u32; 4];
    let view = unsafe { from_raw_parts(local.as_ptr(), 4) };
    (unsafe { from_raw_parts(s.as_ptr(), s.len()) }, view[0])
}

// SOUND: `f` may panic, and then `f` is dropped on the way out. That unwind
// exit has no return value, so the exit invariants of the returned view are
// checked only at the normal returns.
#[rapx::verify]
pub fn tail_after_call<F: FnMut(&mut u32) -> bool>(s: &mut [u32], mut f: F) -> &mut [u32] {
    let len = s.len();
    if len <= 1 {
        return s;
    }
    let ptr = s.as_mut_ptr();
    let _ = f(unsafe { &mut *ptr.add(1) });
    unsafe { from_raw_parts_mut(ptr.add(1), len - 1) }
}

// SOUND: the same for a returned tuple, in the shape of
// `<[T]>::partition_dedup_by`.
#[rapx::verify]
pub fn split_after_call<F: FnMut(&mut u32) -> bool>(
    s: &mut [u32],
    mut f: F,
) -> (&mut [u32], &mut [u32]) {
    let len = s.len();
    if len <= 1 {
        return (s, &mut []);
    }
    let ptr = s.as_mut_ptr();
    let _ = f(unsafe { &mut *ptr.add(1) });
    unsafe { (from_raw_parts_mut(ptr, 1), from_raw_parts_mut(ptr.add(1), len - 1)) }
}
