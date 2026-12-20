#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

/// UNSOUND: the length is checked, but it can still be 0.
#[rapx::verify]
pub fn unsound_first_of_short_slice(s: &[u32]) -> u32 {
    if s.len() > 5 {
        return 0;
    }
    unsafe { *s.get_unchecked(0) }
}

/// UNSOUND: `mid` can be 0, and then the first half is empty.
#[rapx::verify]
pub fn unsound_first_of_short_half(s: &[u32], mid: usize) -> u32 {
    let (left, _) = s.split_at(mid);
    if left.len() > 5 {
        return 0;
    }
    unsafe { *left.get_unchecked(0) }
}
