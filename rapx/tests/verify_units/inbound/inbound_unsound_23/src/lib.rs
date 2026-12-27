#![feature(register_tool)]
#![register_tool(rapx)]

// UNSOUND: `i` can be 0, so `offset(-1)` goes before the start of `s`.
#[rapx::verify]
pub fn unsound_offset_before_start(s: &[u32], i: usize) -> *const u32 {
    if i >= s.len() {
        return s.as_ptr();
    }
    unsafe { s.as_ptr().add(i).offset(-1) }
}

// UNSOUND: `i` can be 0, so `byte_offset(-4)` goes before the start of `s`.
#[rapx::verify]
pub fn unsound_byte_offset_before_start(s: &[u32], i: usize) -> *const u32 {
    if i >= s.len() {
        return s.as_ptr();
    }
    unsafe { s.as_ptr().add(i).byte_offset(-4) }
}

// SOUND: `i` is at least 1, so `offset(-1)` stays in `s`.
#[rapx::verify]
pub fn sound_offset_back_one(s: &[u32], i: usize) -> *const u32 {
    if i == 0 || i >= s.len() {
        return s.as_ptr();
    }
    unsafe { s.as_ptr().add(i).offset(-1) }
}

// SOUND: `i` is at least 1, so `byte_offset(-4)` stays in `s`.
#[rapx::verify]
pub fn sound_byte_offset_back_one(s: &[u32], i: usize) -> *const u32 {
    if i == 0 || i >= s.len() {
        return s.as_ptr();
    }
    unsafe { s.as_ptr().add(i).byte_offset(-4) }
}
