#![feature(register_tool)]
#![register_tool(rapx)]
#![deny(unsafe_op_in_unsafe_fn)]

use std::slice::from_raw_parts;

// UNSOUND: a byte can be 2, which is not a valid `bool`.
#[rapx::verify]
pub fn unsound_bytes_as_bools(bytes: &[u8]) -> &[bool] {
    unsafe { from_raw_parts(bytes.as_ptr().cast::<bool>(), bytes.len()) }
}

// UNSOUND: a `u32` can be a value that is not a `char`.
#[rapx::verify]
pub fn unsound_integer_as_char(integer: &u32) -> &char {
    unsafe { &*(integer as *const u32).cast::<char>() }
}

#[repr(C)]
pub struct Switch {
    pub on: bool,
    pub level: u8,
}

// UNSOUND: `level` can be 2.
#[rapx::verify]
pub fn unsound_second_field_as_bool(switch: &Switch) -> &bool {
    unsafe { &*(&raw const switch.level).cast::<bool>() }
}

#[repr(C)]
pub struct Padded {
    pub small: u8,
    pub large: u16,
}

// UNSOUND: the byte between the two fields is not initialized.
#[rapx::verify]
pub fn unsound_padding_as_bytes(value: &Padded) -> &[u8; 4] {
    unsafe { &*(value as *const Padded).cast::<[u8; 4]>() }
}

// UNKNOWN: nothing says that a `T` is a valid `U`.
#[rapx::verify]
pub fn unsound_generic_view<T, U>(value: &T) -> Option<&U> {
    if size_of::<T>() != size_of::<U>() || align_of::<T>() != align_of::<U>() {
        return None;
    }
    Some(unsafe { &*(value as *const T).cast::<U>() })
}

// UNSOUND: the byte is overwritten after the check.
#[rapx::verify]
pub fn unsound_view_after_write(byte: &mut u8, new: u8) -> Option<&bool> {
    if *byte > 1 {
        return None;
    }
    *byte = new;
    Some(unsafe { &*(byte as *mut u8).cast::<bool>() })
}

// UNSOUND: the promise is about the bytes before the write.
#[rapx::verify]
#[rapx::requires(SubsliceTransmute::<[u8], [bool]>())]
pub unsafe fn unsound_promised_view_after_write(bytes: &mut [u8], new: u8) -> &[bool] {
    if let Some(first) = bytes.first_mut() {
        *first = new;
    }
    unsafe { from_raw_parts(bytes.as_ptr().cast::<bool>(), bytes.len()) }
}
