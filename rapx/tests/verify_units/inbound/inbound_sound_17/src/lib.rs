#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

/// SOUND: the slice is not empty.
#[rapx::verify]
pub fn sound_first_of_short_slice(s: &[u32]) -> u32 {
    if s.len() > 5 || s.len() == 0 {
        return 0;
    }
    unsafe { *s.get_unchecked(0) }
}

/// SOUND: the first half is not empty.
#[rapx::verify]
pub fn sound_first_of_short_half(s: &[u32], mid: usize) -> u32 {
    let (left, _) = s.split_at(mid);
    if left.len() > 5 || left.len() == 0 {
        return 0;
    }
    unsafe { *left.get_unchecked(0) }
}
