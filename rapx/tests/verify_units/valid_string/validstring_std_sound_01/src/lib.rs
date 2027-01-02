#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

// SOUND: the byte string literal is valid UTF-8 (all-ASCII "hello").
#[rapx::verify]
pub fn sound_valid_utf8_literal() -> usize {
    let s = unsafe { std::str::from_utf8_unchecked(b"hello") };
    s.len()
}

#[rapx::requires(ValidString::<u8>(ptr, len))]
unsafe fn require_utf8(ptr: *const u8, len: usize) { let _ = (ptr, len); }

// SOUND: only the valid suffix is passed to the UTF-8 contract.
#[rapx::verify]
pub fn sound_utf8_suffix() {
    let bytes = [0xFF_u8, b'A'];
    unsafe { require_utf8(bytes.as_ptr().add(1), 1); }
}

#[rapx::requires(ValidString(bytes))]
unsafe fn require_utf8_iter<I: Iterator<Item = u8>>(bytes: &mut I) { let _ = bytes; }

// SOUND: the iterator still contains only an ASCII byte.
#[rapx::verify]
pub fn sound_utf8_iter() {
    let bytes = [b'A'];
    let mut iter = bytes.iter().copied();
    unsafe { require_utf8_iter(&mut iter); }
}

// SOUND: this path constrains the symbolic length to the valid one-byte range.
#[rapx::verify]
pub fn sound_path_constrained_utf8_len(len: usize) {
    if len != 1 { return; }
    let bytes = [b'A'];
    unsafe { require_utf8(bytes.as_ptr(), len); }
}
