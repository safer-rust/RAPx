#![feature(register_tool)]
#![register_tool(rapx)]

use std::cell::Cell;
use std::ptr::NonNull;

/// SOUND: `as_mut_ptr` borrows `s` as `&mut`.
#[rapx::verify]
pub fn sound_first(s: &mut [u32; 4]) -> &mut u32 {
    let p = s.as_mut_ptr();
    unsafe { &mut *p }
}

/// SOUND: a shared reference only needs to read.
#[rapx::verify]
pub fn sound_shared_ref(s: &mut [u32; 4]) -> &u32 {
    let p = s.as_ptr().cast_mut();
    unsafe { &*p }
}

/// SOUND: a `Cell` may be written through a shared reference.
#[rapx::verify]
pub fn sound_cell(s: &mut [Cell<u32>; 4]) -> &mut Cell<u32> {
    let p = s.as_ptr().cast_mut();
    unsafe { &mut *p }
}

/// SOUND: a `&mut` to a zero-sized type covers no bytes.
#[rapx::verify]
pub fn sound_zero_sized(s: &mut [(); 4]) -> &mut () {
    let p = s.as_ptr().cast_mut();
    unsafe { &mut *p }
}

/// SOUND: the `NonNull` comes from a `&mut`.
#[rapx::verify]
pub fn sound_nonnull_as_mut(x: &mut u32) {
    let mut p = NonNull::from(x);
    unsafe { *p.as_mut() = 1 }
}
