#![feature(register_tool)]
#![register_tool(rapx)]
#![feature(core_intrinsics)]
#![allow(internal_features)]

use std::intrinsics::unchecked_sub;
use std::slice::from_raw_parts_mut;

/// UNSOUND: the body of `<[T]>::split_at_mut_unchecked`, but the first view
/// is one element too long, so both views hold `s[mid]`. Producing the second
/// `&mut` while the first is live and overlaps it breaks `Alias`.
#[rapx::verify]
#[rapx::requires(ValidNum(mid, "[0,s.len())"))]
pub unsafe fn unsound_split_mut_overlap(s: &mut [u32], mid: usize) -> (&mut [u32], &mut [u32]) {
    let len = s.len();
    let ptr = s.as_mut_ptr();
    unsafe {
        (
            from_raw_parts_mut(ptr, mid + 1),
            from_raw_parts_mut(ptr.add(mid), unchecked_sub(len, mid)),
        )
    }
}

/// UNSOUND: the same overlap for a generic `T`, with the second view made
/// first. The live view is now the later one.
#[rapx::verify]
#[rapx::requires(ValidNum(mid, "[0,s.len())"))]
pub unsafe fn unsound_split_mut_overlap_reversed<T>(s: &mut [T], mid: usize) -> (&mut [T], &mut [T]) {
    let len = s.len();
    let ptr = s.as_mut_ptr();
    let tail = unsafe { from_raw_parts_mut(ptr.add(mid), unchecked_sub(len, mid)) };
    let head = unsafe { from_raw_parts_mut(ptr, mid + 1) };
    (head, tail)
}
