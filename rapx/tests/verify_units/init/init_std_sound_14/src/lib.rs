#![feature(register_tool)]
#![register_tool(rapx)]
#![deny(unsafe_op_in_unsafe_fn)]

use std::cell::Cell;
use std::slice::from_raw_parts;

// SOUND: every `bool` is a valid byte.
#[rapx::verify]
pub fn sound_bools_as_bytes(bools: &[bool]) -> &[u8] {
    unsafe { from_raw_parts(bools.as_ptr().cast::<u8>(), bools.len()) }
}

// SOUND: an array holds the same elements.
#[rapx::verify]
pub fn sound_elements_as_array<T>(slice: &[T]) -> Option<&[T; 2]> {
    if slice.len() < 2 {
        return None;
    }
    Some(unsafe { &*slice.as_ptr().cast::<[T; 2]>() })
}

// SOUND: `Cell<T>` has the same valid values as `T`.
#[rapx::verify]
pub fn sound_value_as_cell<T>(value: &mut T) -> &Cell<T> {
    unsafe { &*(value as *mut T).cast::<Cell<T>>() }
}

#[repr(C)]
pub struct Switch {
    pub on: bool,
    pub level: u8,
}

// SOUND: the first field is a `bool`.
#[rapx::verify]
pub fn sound_struct_as_first_field(switch: &Switch) -> &bool {
    unsafe { &*(switch as *const Switch).cast::<bool>() }
}

// SOUND: the byte is 0 or 1.
#[rapx::verify]
pub fn sound_checked_byte_as_bool(byte: &u8) -> Option<&bool> {
    if *byte > 1 {
        return None;
    }
    Some(unsafe { &*(byte as *const u8).cast::<bool>() })
}

// SOUND: the caller promises that each `T` is a valid `U`.
#[rapx::verify]
#[rapx::requires(SubsliceTransmute::<[T], [U]>())]
pub unsafe fn sound_promised_view<T, U>(slice: &[T]) -> &[U] {
    if size_of::<T>() == 0 || size_of::<T>() != size_of::<U>() || align_of::<T>() != align_of::<U>()
    {
        return &[];
    }
    unsafe { from_raw_parts(slice.as_ptr().cast::<U>(), slice.len()) }
}

// SOUND: the same promise, passed on to `align_to`.
#[rapx::verify]
#[rapx::requires(SubsliceTransmute::<[T], [U]>())]
pub unsafe fn sound_promised_align_to<T, U>(slice: &[T]) -> (&[T], &[U], &[T]) {
    unsafe { slice.align_to::<U>() }
}
