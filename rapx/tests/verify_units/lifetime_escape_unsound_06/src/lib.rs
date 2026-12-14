#![feature(register_tool)]
#![register_tool(rapx)]

use std::slice::{from_raw_parts, from_raw_parts_mut};

/// UNSOUND: the view is re-borrowed from the local `rest`, a sub-slice of
/// `s: &'a [u8]`, but claims a region `'b` not tied to `'a`. The escape check
/// has to bound `rest` by the parameter it was split from.
#[rapx::verify]
pub fn subslice_unbounded<'a, 'b>(s: &'a [u8]) -> &'b [u8] {
    if s.is_empty() {
        return &[];
    }
    let rest = &s[1..];
    unsafe { from_raw_parts(rest.as_ptr(), rest.len()) }
}

/// UNSOUND: the same escape for a `&mut` view.
#[rapx::verify]
pub fn subslice_mut_unbounded<'a, 'b>(s: &'a mut [u8]) -> &'b mut [u8] {
    if s.is_empty() {
        return &mut [];
    }
    let rest = &mut s[1..];
    unsafe { from_raw_parts_mut(rest.as_mut_ptr(), rest.len()) }
}
