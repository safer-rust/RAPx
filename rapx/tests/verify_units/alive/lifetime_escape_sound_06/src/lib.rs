#![feature(register_tool)]
#![register_tool(rapx)]

use std::slice::from_raw_parts;

/// SOUND: `<[T]>::first_chunk`. The reference in `Some` keeps the region `'a`
/// of `s`.
#[rapx::verify]
pub fn first_chunk_bounded<'a, T, const N: usize>(s: &'a [T]) -> Option<&'a [T; N]> {
    if s.len() < N { None } else { Some(unsafe { &*s.as_ptr().cast::<[T; N]>() }) }
}

/// SOUND: both views in the tuple inside `Some` keep the region `'a` of `s`.
#[rapx::verify]
pub fn split_first_bounded<'a, T>(s: &'a [T]) -> Option<(&'a T, &'a [T])> {
    if s.is_empty() {
        return None;
    }
    let ptr = s.as_ptr();
    Some(unsafe { (&*ptr, from_raw_parts(ptr.add(1), s.len() - 1)) })
}

/// SOUND: the view is element 0 of `pair`, but only element 1 is returned.
#[rapx::verify]
pub fn returns_the_other_element<'a>(x: &'a u32, y: &'static u32) -> &'static u32 {
    let pair = (unsafe { &*(x as *const u32) }, y);
    pair.1
}
