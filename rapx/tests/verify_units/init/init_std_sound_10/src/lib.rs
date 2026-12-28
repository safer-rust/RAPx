#![feature(register_tool)]
#![register_tool(rapx)]
#![deny(unsafe_op_in_unsafe_fn)]

use std::mem::MaybeUninit;
use std::ptr;

// SOUND: the body of `ptr::swap`. A copy may move uninitialized memory, so
// nothing has to be initialized.
#[rapx::verify]
#[rapx::requires(ValidPtr(x, T))]
#[rapx::requires(Align(x, T))]
#[rapx::requires(ValidPtr(y, T))]
#[rapx::requires(Align(y, T))]
pub unsafe fn sound_swap<T>(x: *mut T, y: *mut T) {
    let mut tmp = MaybeUninit::<T>::uninit();
    unsafe {
        ptr::copy_nonoverlapping(x, tmp.as_mut_ptr(), 1);
        ptr::copy(y, x, 1);
        ptr::copy_nonoverlapping(tmp.as_ptr(), y, 1);
    }
}

// SOUND: `tmp` receives an initialized value and passes it on.
#[rapx::verify]
#[rapx::requires(ValidPtr(x, u32))]
#[rapx::requires(Align(x, u32))]
#[rapx::requires(ValidPtr(y, u32))]
#[rapx::requires(Align(y, u32))]
#[rapx::requires(Init(y, u32))]
pub unsafe fn sound_copy_through_scratch(x: *mut u32, y: *mut u32) -> u32 {
    let mut tmp = MaybeUninit::<u32>::uninit();
    unsafe {
        ptr::copy_nonoverlapping(y, tmp.as_mut_ptr(), 1);
        ptr::copy_nonoverlapping(tmp.as_ptr(), x, 1);
        ptr::read(x)
    }
}

// SOUND: `MaybeUninit::new` initializes the source.
#[rapx::verify]
pub fn sound_copy_new_into_slice(dst: &mut [u32]) {
    if dst.is_empty() {
        return;
    }
    let source = MaybeUninit::new(1);
    unsafe { ptr::copy_nonoverlapping(source.as_ptr(), dst.as_mut_ptr(), 1) }
}

// SOUND: `y` does not overlap the uninitialized `x`.
#[rapx::verify]
#[rapx::requires(ValidPtr(x, u32))]
#[rapx::requires(Align(x, u32))]
#[rapx::requires(ValidPtr(y, u32))]
#[rapx::requires(Align(y, u32))]
#[rapx::requires(Init(y, u32))]
#[rapx::requires(NonOverlap(x, y, u32, 1))]
pub unsafe fn sound_copy_uninit_next_to_pointer(x: *mut u32, y: *mut u32) -> u32 {
    let source = MaybeUninit::<u32>::uninit();
    unsafe {
        ptr::copy(source.as_ptr(), x, 1);
        ptr::read(y)
    }
}

// SOUND: the write initializes the whole value again.
#[rapx::verify]
pub fn sound_restored_after_uninit_copy(value: &mut u32) -> u32 {
    let source = MaybeUninit::<u32>::uninit();
    let pointer: *mut u32 = value;
    unsafe {
        ptr::copy(source.as_ptr(), pointer, 1);
        ptr::write(pointer, 1);
        ptr::read(pointer)
    }
}
