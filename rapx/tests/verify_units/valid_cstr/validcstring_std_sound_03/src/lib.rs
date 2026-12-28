#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

use std::ffi::{CStr, c_char};

static VALID: &[u8] = b"static-name\0";

// SOUND: `from_ptr` starts from a static NUL-terminated byte string.
#[rapx::verify]
pub fn sound_static_from_ptr() -> usize {
    let ptr = VALID.as_ptr() as *const c_char;
    let cstr = unsafe { CStr::from_ptr(ptr) };
    cstr.to_bytes().len()
}

static LEFT: &[u8] = b"left\0";
static RIGHT: &[u8] = b"right\0";

// SOUND: both branch targets are valid C strings.
#[rapx::verify]
pub fn sound_branch_selects_valid_source(choice: bool) -> usize {
    let ptr = if choice { LEFT.as_ptr() } else { RIGHT.as_ptr() };
    let cstr = unsafe { CStr::from_ptr(ptr as *const c_char) };
    cstr.to_bytes().len()
}

static PREFIXED: &[u8] = b"xxsuffix\0";

// SOUND: pointer arithmetic skips a non-C-string prefix and lands on a valid suffix.
#[rapx::verify]
pub fn sound_from_ptr_suffix_after_add() -> usize {
    let ptr = unsafe { PREFIXED.as_ptr().add(2) };
    let cstr = unsafe { CStr::from_ptr(ptr as *const c_char) };
    cstr.to_bytes().len()
}
