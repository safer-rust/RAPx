#![feature(register_tool)]
#![register_tool(rapx)]
#![feature(core_intrinsics)]
#![allow(internal_features)]

use std::intrinsics::unchecked_sub;
use std::slice::from_raw_parts_mut;

/// SOUND: the body of `<[T]>::split_at_mut_unchecked`. The views `[0, mid)`
/// and `[mid, len)` share no element, so both `&mut` may be live together.
#[rapx::verify]
#[rapx::requires(ValidNum(mid, "[0,s.len()]"))]
pub unsafe fn sound_split_mut_disjoint<T>(s: &mut [T], mid: usize) -> (&mut [T], &mut [T]) {
    let len = s.len();
    let ptr = s.as_mut_ptr();
    unsafe { (from_raw_parts_mut(ptr, mid), from_raw_parts_mut(ptr.add(mid), unchecked_sub(len, mid))) }
}

/// SOUND: the same views, with the second one made first.
#[rapx::verify]
#[rapx::requires(ValidNum(mid, "[0,s.len()]"))]
pub unsafe fn sound_split_mut_disjoint_reversed<T>(s: &mut [T], mid: usize) -> (&mut [T], &mut [T]) {
    let len = s.len();
    let ptr = s.as_mut_ptr();
    let tail = unsafe { from_raw_parts_mut(ptr.add(mid), unchecked_sub(len, mid)) };
    let head = unsafe { from_raw_parts_mut(ptr, mid) };
    (head, tail)
}

/// SOUND: zero-sized elements take no bytes, so the views overlap in index
/// but not in memory.
#[rapx::verify]
#[rapx::requires(ValidNum(mid, "[0,s.len())"))]
pub unsafe fn sound_split_mut_zst_overlap(s: &mut [()], mid: usize) -> (&mut [()], &mut [()]) {
    let len = s.len();
    let ptr = s.as_mut_ptr();
    unsafe { (from_raw_parts_mut(ptr, mid + 1), from_raw_parts_mut(ptr.add(mid), unchecked_sub(len, mid))) }
}

/// SOUND: `s` is used again after a `&mut` view made from it. The view is
/// derived from `s`, so the two do not conflict.
#[rapx::verify]
#[rapx::requires(ValidNum(s.len(), "[1,)"))]
pub unsafe fn sound_mut_view_then_parent(s: &mut [u32]) -> u32 {
    let ptr = s.as_mut_ptr();
    let view = unsafe { from_raw_parts_mut(ptr, 1) };
    view[0] = 1;
    s[0]
}
