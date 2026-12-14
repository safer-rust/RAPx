#![feature(register_tool)]
#![register_tool(rapx)]

use std::slice::{from_raw_parts, from_raw_parts_mut};

/// SOUND: the view is re-borrowed from the local `rest`, a sub-slice of
/// `s: &'a [u8]`, and is returned with the same region `'a`.
#[rapx::verify]
pub fn subslice_bounded<'a>(s: &'a [u8]) -> &'a [u8] {
    if s.is_empty() {
        return &[];
    }
    let rest = &s[1..];
    unsafe { from_raw_parts(rest.as_ptr(), rest.len()) }
}

/// SOUND: the same for a `&mut` view.
#[rapx::verify]
pub fn subslice_mut_bounded<'a>(s: &'a mut [u8]) -> &'a mut [u8] {
    if s.is_empty() {
        return &mut [];
    }
    let rest = &mut s[1..];
    unsafe { from_raw_parts_mut(rest.as_mut_ptr(), rest.len()) }
}
