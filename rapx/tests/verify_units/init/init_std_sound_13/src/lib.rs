#![feature(register_tool)]
#![register_tool(rapx)]
#![deny(unsafe_op_in_unsafe_fn)]

use std::ptr;

// SOUND: the slice has the `len` elements that `Init` declares.
#[rapx::verify]
#[rapx::requires(NonNull(data))]
#[rapx::requires(Align::<T>(data))]
#[rapx::requires(ValidPtr::<T>(data, len))]
#[rapx::requires(Init::<T>(data, len))]
#[rapx::requires(Alive::<'a>(data))]
#[rapx::requires(Alias(data))]
#[rapx::requires(ValidNum(size_of(T) * len <= isize::MAX))]
pub unsafe fn sound_view_as_slice<'a, T>(data: *const T, len: usize) -> &'a [T] {
    unsafe { &*ptr::slice_from_raw_parts(data, len) }
}

// SOUND: elements 1 and 2 are two of the three initialized elements.
#[rapx::verify]
#[rapx::requires(NonNull(data))]
#[rapx::requires(Align::<u32>(data))]
#[rapx::requires(ValidPtr::<u32>(data, 4))]
#[rapx::requires(Init::<u32>(data, 3))]
#[rapx::requires(Alive::<'a>(data))]
#[rapx::requires(Alias(data))]
pub unsafe fn sound_view_tail_as_slice<'a>(data: *const u32) -> &'a [u32] {
    unsafe { &*ptr::slice_from_raw_parts(data.add(1), 2) }
}

// SOUND: an array of four elements is the same as four elements.
#[rapx::verify]
#[rapx::requires(NonNull(data))]
#[rapx::requires(Align::<u32>(data))]
#[rapx::requires(ValidPtr::<u32>(data, 4))]
#[rapx::requires(Init::<u32>(data, 4))]
#[rapx::requires(Alive::<'a>(data))]
#[rapx::requires(Alias(data))]
pub unsafe fn sound_view_as_array<'a>(data: *const u32) -> &'a [u32; 4] {
    unsafe { &*(data as *const [u32; 4]) }
}

// SOUND: four arrays of two elements are eight elements.
#[rapx::verify]
#[rapx::requires(NonNull(data))]
#[rapx::requires(Align::<[u32; 2]>(data))]
#[rapx::requires(ValidPtr::<[u32; 2]>(data, 4))]
#[rapx::requires(Init::<[u32; 2]>(data, 4))]
#[rapx::requires(Alive::<'a>(data))]
#[rapx::requires(Alias(data))]
pub unsafe fn sound_view_arrays_as_elements<'a>(data: *const [u32; 2]) -> &'a [u32] {
    unsafe { &*ptr::slice_from_raw_parts(data as *const u32, 8) }
}
