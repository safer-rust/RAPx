#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

use std::ffi::CStr;
use std::slice;

// SOUND: the byte slice is a literal C string with one trailing NUL and no interior NUL.
#[rapx::verify]
pub fn sound_literal_bytes_with_nul() -> usize {
    let bytes = b"hello\0";
    let cstr = unsafe { CStr::from_bytes_with_nul_unchecked(bytes) };
    cstr.to_bytes().len()
}

fn nonzero(byte: u8) -> u8 {
    if byte == 0 { 1 } else { byte }
}

// SOUND: the content is variable, but both interior bytes are normalized to nonzero.
#[rapx::verify]
pub fn sound_variable_bytes_with_guard(a: u8, b: u8) -> usize {
    let bytes = [nonzero(a), nonzero(b), 0];
    let cstr = unsafe { CStr::from_bytes_with_nul_unchecked(&bytes) };
    cstr.to_bytes().len()
}

// SOUND: the loop writes only nonzero bytes before writing the final NUL terminator.
#[rapx::verify]
pub fn sound_loop_builds_valid_c_string(seed: u8) -> usize {
    let mut bytes = [0_u8; 5];
    let mut i = 0;

    while i < bytes.len() {
        if i == bytes.len() - 1 {
            bytes[i] = 0;
        } else if seed == 0 {
            bytes[i] = b'a';
        } else {
            bytes[i] = seed;
        }
        i += 1;
    }

    let cstr = unsafe { CStr::from_bytes_with_nul_unchecked(&bytes) };
    cstr.to_bytes().len()
}

// SOUND: a `from_raw_parts` sub-slice starting at a non-zero offset is still a
// NUL-terminated C string (the trailing NUL is inside the sub-slice).
#[rapx::verify]
pub fn sound_subslice_cstr() -> usize {
    let bytes = b"xxhello\0";            // 8 bytes, NUL at offset 7
    let q = unsafe { bytes.as_ptr().add(2) }; // points at "hello\0"
    let sub = unsafe { slice::from_raw_parts(q, 6) }; // "hello\0"
    let cstr = unsafe { CStr::from_bytes_with_nul_unchecked(sub) };
    cstr.to_bytes().len()
}
