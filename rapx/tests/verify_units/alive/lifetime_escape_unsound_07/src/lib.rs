#![feature(register_tool)]
#![register_tool(rapx)]

use std::slice::from_raw_parts;

/// UNSOUND: the body of `<[T]>::first_chunk`, but the returned reference claims
/// a region `'b` not tied to `'a`. The view is the payload of `Some`, so the
/// escape check has to follow the variant's field.
#[rapx::verify]
pub fn first_chunk_unbounded<'a, 'b, T, const N: usize>(s: &'a [T]) -> Option<&'b [T; N]> {
    if s.len() < N { None } else { Some(unsafe { &*s.as_ptr().cast::<[T; N]>() }) }
}

/// UNSOUND: the views sit in a tuple inside `Some`, and only the second one
/// claims the unbounded region `'b`.
#[rapx::verify]
pub fn split_first_unbounded<'a, 'b, T>(s: &'a [T]) -> Option<(&'a T, &'b [T])> {
    if s.is_empty() {
        return None;
    }
    let ptr = s.as_ptr();
    Some(unsafe { (&*ptr, from_raw_parts(ptr.add(1), s.len() - 1)) })
}
