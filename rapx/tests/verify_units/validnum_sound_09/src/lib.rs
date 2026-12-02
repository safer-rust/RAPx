#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

// SOUND: `s.len() <= isize::MAX` for `u8`, so `+ 1` cannot overflow.
#[rapx::verify]
pub fn sound_u8_len_plus_one(s: &[u8]) -> usize {
    unsafe { s.len().unchecked_add(1) }
}

// SOUND: a non-zero element size bounds `s.len()` by `isize::MAX`.
#[rapx::verify]
pub fn sound_sized_generic_len_plus_one<T>(s: &[T]) -> usize {
    if size_of::<T>() > 0 {
        unsafe { s.len().unchecked_add(1) }
    } else {
        0
    }
}

// SOUND: a raw slice pointer keeps one length, so the fact on `p.len()`
// bounds the `p.len()` read in the body.
#[rapx::verify]
#[rapx::requires(ValidNum(p.len() <= 10))]
pub unsafe fn sound_raw_slice_len<T>(p: *const [T]) -> usize {
    unsafe { p.len().unchecked_add(1) }
}

pub struct RawSlice<T> {
    pointer: *const [T],
}

// SOUND: the same through a raw slice pointer field.
#[rapx::verify]
#[rapx::requires(ValidNum(s.pointer.len() <= 10))]
pub unsafe fn sound_field_raw_slice_len<T>(s: RawSlice<T>) -> usize {
    unsafe { s.pointer.len().unchecked_add(1) }
}
