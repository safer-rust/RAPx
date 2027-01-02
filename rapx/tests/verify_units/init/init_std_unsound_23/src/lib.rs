#![feature(register_tool)]
#![register_tool(rapx)]
#![deny(unsafe_op_in_unsafe_fn)]

use std::slice;

// UNSOUND: the byte 2 is not a valid `bool`.
#[rapx::verify]
pub fn unsound_write_invalid_bool(s: &mut [bool]) {
    if s.is_empty() {
        return;
    }
    unsafe { s.as_mut_ptr().cast::<u8>().write(2) }
}

// UNSOUND: `T` can be `bool`.
#[rapx::verify]
pub fn unsound_write_byte_into_generic<T>(s: &mut [T]) {
    if s.is_empty() || size_of::<T>() != 1 {
        return;
    }
    unsafe { s.as_mut_ptr().cast::<u8>().write(2) }
}

#[repr(C)]
pub struct Entry {
    pub key: u8,
    pub used: bool,
}

// UNSOUND: the byte at offset 1 belongs to the `bool` field.
#[rapx::verify]
pub fn unsound_write_byte_into_bool_field(s: &mut [Entry]) {
    if s.is_empty() {
        return;
    }
    unsafe { s.as_mut_ptr().cast::<u8>().add(1).write(2) }
}

// UNSOUND: `bytes[0]` is the first `bool`.
#[rapx::verify]
pub fn unsound_write_through_byte_view(s: &mut [bool]) {
    if s.is_empty() {
        return;
    }
    let bytes = unsafe { slice::from_raw_parts_mut(s.as_mut_ptr().cast::<u8>(), s.len()) };
    bytes[0] = 2;
}

// UNSOUND: the bytes in `src` can be any number.
#[rapx::verify]
pub fn unsound_copy_bytes_into_bools(s: &mut [bool], src: &[u8]) {
    if s.len() != src.len() {
        return;
    }
    let bytes = unsafe { slice::from_raw_parts_mut(s.as_mut_ptr().cast::<u8>(), s.len()) };
    bytes.copy_from_slice(src);
}

// UNSOUND: the second byte in `src` goes into the `bool` field.
#[rapx::verify]
pub fn unsound_copy_bytes_over_bool_field(s: &mut [Entry], src: &[u8]) {
    if s.len() != 1 || src.len() != 2 {
        return;
    }
    let bytes = unsafe { slice::from_raw_parts_mut(s.as_mut_ptr().cast::<u8>(), 2) };
    bytes.copy_from_slice(src);
}

// UNSOUND: `x` and `y` can point to the same byte.
#[rapx::verify]
#[rapx::requires(ValidPtr::<u8>(x))]
#[rapx::requires(ValidPtr::<bool>(y))]
#[rapx::requires(Init::<bool>(y))]
pub unsafe fn unsound_write_byte_over_aliased_pointer(x: *mut u8, y: *mut bool) -> bool {
    unsafe {
        x.write(2);
        y.read()
    }
}
