#![feature(register_tool)]
#![register_tool(rapx)]
#![deny(unsafe_op_in_unsafe_fn)]

use std::mem::{ManuallyDrop, MaybeUninit};
use std::slice;

// SOUND: the byte 1 is `true`.
#[rapx::verify]
pub fn sound_write_valid_bool(s: &mut [bool]) {
    if s.is_empty() {
        return;
    }
    unsafe { s.as_mut_ptr().cast::<u8>().write(1) }
}

// SOUND: `ManuallyDrop<T>` has the same valid values as `T`.
#[rapx::verify]
pub fn sound_write_through_wrapper<T: Copy>(s: &mut [T], value: T) {
    if s.is_empty() {
        return;
    }
    let p = s.as_mut_ptr().cast::<ManuallyDrop<T>>();
    unsafe { p.write(ManuallyDrop::new(value)) }
}

#[repr(C)]
pub struct Entry {
    pub key: u8,
    pub used: bool,
}

// SOUND: the byte at offset 0 belongs to the `u8` field.
#[rapx::verify]
pub fn sound_write_byte_into_byte_field(s: &mut [Entry]) {
    if s.is_empty() {
        return;
    }
    unsafe { s.as_mut_ptr().cast::<u8>().write(2) }
}

// SOUND: every initialized byte is a valid part of a `u32`.
#[rapx::verify]
pub fn sound_copy_bytes_into_integers(s: &mut [u32], src: &[u8]) {
    if s.len() != src.len() {
        return;
    }
    let bytes = unsafe { slice::from_raw_parts_mut(s.as_mut_ptr().cast::<u8>(), s.len()) };
    bytes.copy_from_slice(src);
}

// SOUND: `y` does not overlap the byte behind `x`.
#[rapx::verify]
#[rapx::requires(ValidPtr::<u8>(x))]
#[rapx::requires(ValidPtr::<bool>(y))]
#[rapx::requires(Init::<bool>(y))]
#[rapx::requires(NonOverlap::<u8>(x, y, 1))]
pub unsafe fn sound_write_byte_next_to_pointer(x: *mut u8, y: *mut bool) -> bool {
    unsafe {
        x.write(2);
        y.read()
    }
}

fn swap_chunk(x: &mut MaybeUninit<[u8; 2]>, y: &mut MaybeUninit<[u8; 2]>) {
    let a = *x;
    let b = *y;
    *x = b;
    *y = a;
}

#[rapx::requires(ValidPtr::<u8>(x, 4))]
#[rapx::requires(ValidPtr::<u8>(y, 4))]
#[rapx::requires(NonOverlap::<u8>(x, y, 4))]
unsafe fn swap_two_chunks(x: *mut u8, y: *mut u8) {
    unsafe {
        swap_chunk(&mut *x.cast(), &mut *y.cast());
        swap_chunk(&mut *x.add(2).cast(), &mut *y.add(2).cast());
    }
}

// SOUND: both halves of each `char` move, as in `ptr::swap_nonoverlapping`.
#[rapx::verify]
pub fn sound_swap_chars_in_chunks(a: &mut [char], b: &mut [char]) {
    if a.len() != 1 || b.len() != 1 {
        return;
    }
    unsafe { swap_two_chunks(a.as_mut_ptr().cast(), b.as_mut_ptr().cast()) }
}
