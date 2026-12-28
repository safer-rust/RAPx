#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

use std::ffi::CStr;
use std::slice;

// UNSOUND: the byte slice has no trailing NUL terminator.
#[rapx::verify]
pub fn unsound_bytes_without_nul() -> usize {
    let bytes = b"hello";
    let cstr = unsafe { CStr::from_bytes_with_nul_unchecked(bytes) };
    cstr.to_bytes().len()
}

// UNSOUND: the byte slice has an interior NUL before the trailing NUL.
#[rapx::verify]
pub fn unsound_bytes_with_interior_nul() -> usize {
    let bytes = b"he\0llo\0";
    let cstr = unsafe { CStr::from_bytes_with_nul_unchecked(bytes) };
    cstr.to_bytes().len()
}

// UNSOUND: the input slice only checks the final NUL, not the absence of interior NUL bytes.
#[rapx::verify]
pub fn unsound_input_slice_only_checks_last_nul(bytes: &[u8]) -> usize {
    if bytes.len() >= 2 && bytes[bytes.len() - 1] == 0 {
        let cstr = unsafe { CStr::from_bytes_with_nul_unchecked(bytes) };
        cstr.to_bytes().len()
    } else {
        0
    }
}

// UNSOUND: the sub-slice "hello" (from b"xx\0hello"[3..]) has no trailing NUL,
// yet a CStr is formed from it.
#[rapx::verify]
pub fn unsound_subslice_cstr() -> usize {
    let bytes = b"xx\0hello";             // NUL at offset 2
    let q = unsafe { bytes.as_ptr().add(3) }; // points at "hello" (no NUL)
    let sub = unsafe { slice::from_raw_parts(q, 5) }; // "hello" — NOT NUL-terminated
    let cstr = unsafe { CStr::from_bytes_with_nul_unchecked(sub) };
    cstr.to_bytes().len()
}
