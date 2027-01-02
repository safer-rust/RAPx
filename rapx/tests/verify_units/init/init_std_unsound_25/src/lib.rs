#![feature(register_tool)]
#![register_tool(rapx)]
#![deny(unsafe_op_in_unsafe_fn)]

use std::ptr;

// UNSOUND: the last element of the slice may be uninitialized.
#[rapx::verify]
#[rapx::requires(NonNull(data))]
#[rapx::requires(Align::<T>(data))]
#[rapx::requires(ValidPtr::<T>(data, len))]
#[rapx::requires(Init::<T>(data, len - 1))]
#[rapx::requires(Alive::<'a>(data))]
#[rapx::requires(Alias(data))]
#[rapx::requires(ValidNum(size_of(T) * len <= isize::MAX))]
pub unsafe fn unsound_view_as_slice<'a, T>(data: *const T, len: usize) -> &'a [T] {
    unsafe { &*ptr::slice_from_raw_parts(data, len) }
}

// UNSOUND: element 2 may be uninitialized.
#[rapx::verify]
#[rapx::requires(NonNull(data))]
#[rapx::requires(Align::<u32>(data))]
#[rapx::requires(ValidPtr::<u32>(data, 4))]
#[rapx::requires(Init::<u32>(data, 2))]
#[rapx::requires(Alive::<'a>(data))]
#[rapx::requires(Alias(data))]
pub unsafe fn unsound_view_tail_as_slice<'a>(data: *const u32) -> &'a [u32] {
    unsafe { &*ptr::slice_from_raw_parts(data.add(1), 2) }
}

// UNSOUND: the last element of the array may be uninitialized.
#[rapx::verify]
#[rapx::requires(NonNull(data))]
#[rapx::requires(Align::<u32>(data))]
#[rapx::requires(ValidPtr::<u32>(data, 4))]
#[rapx::requires(Init::<u32>(data, 3))]
#[rapx::requires(Alive::<'a>(data))]
#[rapx::requires(Alias(data))]
pub unsafe fn unsound_view_as_array<'a>(data: *const u32) -> &'a [u32; 4] {
    unsafe { &*(data as *const [u32; 4]) }
}

// UNSOUND: elements 6 and 7 may be uninitialized.
#[rapx::verify]
#[rapx::requires(NonNull(data))]
#[rapx::requires(Align::<[u32; 2]>(data))]
#[rapx::requires(ValidPtr::<[u32; 2]>(data, 4))]
#[rapx::requires(Init::<[u32; 2]>(data, 3))]
#[rapx::requires(Alive::<'a>(data))]
#[rapx::requires(Alias(data))]
pub unsafe fn unsound_view_arrays_as_elements<'a>(data: *const [u32; 2]) -> &'a [u32] {
    unsafe { &*ptr::slice_from_raw_parts(data as *const u32, 8) }
}
