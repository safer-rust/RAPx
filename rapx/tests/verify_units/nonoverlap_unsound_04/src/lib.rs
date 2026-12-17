#![feature(register_tool)]
#![register_tool(rapx)]
#![deny(unsafe_op_in_unsafe_fn)]

use std::slice::from_raw_parts_mut;

/// UNSOUND: like `<[T]>::split_first_chunk_mut`, but the second slice starts at
/// the second element, which the first one covers too.
#[rapx::verify]
pub fn unsound_split_first_chunk_mut(s: &mut [u32]) -> Option<(&mut [u32; 2], &mut [u32])> {
    if s.len() < 2 {
        return None;
    }
    let (p, len) = (s.as_mut_ptr(), s.len());
    unsafe {
        Some((
            &mut *p.cast::<[u32; 2]>(),
            from_raw_parts_mut(p.add(1), len - 1),
        ))
    }
}

pub struct Pair<'a> {
    pub left: &'a mut u32,
    pub right: &'a mut u32,
}

/// UNSOUND: both fields point to the first element.
#[rapx::verify]
pub fn unsound_pair(s: &mut [u32; 4]) -> Pair<'_> {
    let p = s.as_mut_ptr();
    unsafe {
        Pair {
            left: &mut *p,
            right: &mut *p,
        }
    }
}

/// UNSOUND: when `both` is true, both options point to the first element.
#[rapx::verify]
pub fn unsound_two_options(s: &mut [u32; 4], both: bool) -> [Option<&mut u32>; 2] {
    let p = s.as_mut_ptr();
    let second = if both { Some(unsafe { &mut *p }) } else { None };
    [Some(unsafe { &mut *p }), second]
}
