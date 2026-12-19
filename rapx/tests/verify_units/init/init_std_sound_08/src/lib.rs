#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

use std::mem::MaybeUninit;

// SOUND: the elements are `MaybeUninit<T>`, so they may be uninitialized.
#[rapx::verify]
#[rapx::requires(ValidNum(i, "[0,s.len())"))]
pub unsafe fn sound_write_uninit_into_maybe_uninit_slice<T>(s: &mut [MaybeUninit<T>], i: usize) {
    let p = s.as_mut_ptr();
    unsafe { p.add(i).write(MaybeUninit::uninit()) }
}

// SOUND: the written value is initialized.
#[rapx::verify]
#[rapx::requires(ValidNum(i, "[0,s.len())"))]
pub unsafe fn sound_write_init_maybe_uninit_into_slice<T: Copy>(s: &mut [T], i: usize, v: T) {
    let p = s.as_mut_ptr();
    unsafe { (p.add(i) as *mut MaybeUninit<T>).write(MaybeUninit::new(v)) }
}

#[derive(Clone, Copy)]
pub struct Buf {
    len: usize,
    data: MaybeUninit<u64>,
}

// SOUND: the written field is declared `MaybeUninit<u64>`, so reading the
// whole `Buf` afterwards is fine.
#[rapx::verify]
pub fn sound_write_uninit_into_maybe_uninit_field() -> usize {
    let mut b = Buf { len: 3, data: MaybeUninit::new(7) };
    let p = &raw mut b;
    unsafe { (*p).data = MaybeUninit::uninit() };
    unsafe { p.read().len }
}
