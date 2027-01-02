#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

// UNSOUND: the byte string literal is not valid UTF-8 (0xFF / 0xFE are invalid
// lead bytes).
#[allow(invalid_from_utf8_unchecked)] // Exercise RAPx on this deliberately invalid literal.
#[rapx::verify]
pub fn unsound_invalid_utf8_literal() -> usize {
    let s = unsafe { std::str::from_utf8_unchecked(b"\xFF\xFE") };
    s.len()
}

#[rapx::requires(ValidString::<u8>(ptr, len))]
unsafe fn require_utf8(ptr: *const u8, len: usize) { let _ = (ptr, len); }

// UNSOUND: the full buffer is valid UTF-8, but the one-byte prefix is not.
#[rapx::verify]
pub fn unsound_truncated_utf8() {
    let bytes = [0xC2_u8, 0xA2_u8];
    unsafe { require_utf8(bytes.as_ptr(), 1); }
}

// A contract for one byte must not establish UTF-8 validity for two bytes.
#[rapx::requires(ValidString::<u8>(ptr, 1))]
#[rapx::verify]
pub unsafe fn unproved_utf8_extension(ptr: *const u8) {
    unsafe { require_utf8(ptr, 2); }
}

#[rapx::requires(ValidString(bytes))]
unsafe fn require_utf8_iter<I: Iterator<Item = u8>>(bytes: &mut I) { let _ = bytes; }

// UNSOUND: consuming the lead byte leaves an invalid UTF-8 continuation byte.
#[rapx::verify]
pub fn unsound_truncated_utf8_iter() {
    let bytes = [0xC2_u8, 0xA2_u8];
    let mut iter = bytes.iter().copied();
    iter.next();
    unsafe { require_utf8_iter(&mut iter); }
}

// UNSOUND: the path fixes `len` to one, truncating a valid two-byte sequence.
#[rapx::verify]
pub fn unsound_path_constrained_utf8_len(len: usize) {
    if len != 1 { return; }
    let bytes = [0xC2_u8, 0xA2_u8];
    unsafe { require_utf8(bytes.as_ptr(), len); }
}

// UNKNOWN: one allowed length truncates the sequence, while the other is valid.
#[rapx::verify]
pub fn ambiguous_utf8_len(len: usize) {
    if len < 1 || len > 2 { return; }
    let bytes = [0xC2_u8, 0xA2_u8];
    unsafe { require_utf8(bytes.as_ptr(), len); }
}
