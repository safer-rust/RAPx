#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

use std::mem::MaybeUninit;

// UNSOUND: writes an uninitialized `MaybeUninit<T>` over `s[i]`, so the caller
// gets back a `&mut [T]` holding an uninitialized `T`.
#[rapx::verify]
#[rapx::requires(ValidNum(i, "[0,s.len())"))]
pub unsafe fn unsound_write_uninit_into_slice<T>(s: &mut [T], i: usize) {
    let p = s.as_mut_ptr();
    unsafe { (p.add(i) as *mut MaybeUninit<T>).write(MaybeUninit::uninit()) }
}

// UNSOUND: the same write as a plain assignment.
#[rapx::verify]
#[rapx::requires(ValidNum(i, "[0,s.len())"))]
pub unsafe fn unsound_assign_uninit_into_slice(s: &mut [u32], i: usize) {
    let p = s.as_mut_ptr();
    unsafe { *(p.add(i) as *mut MaybeUninit<u32>) = MaybeUninit::uninit() }
}
