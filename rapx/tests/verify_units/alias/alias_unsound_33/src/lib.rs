#![feature(register_tool)]
#![register_tool(rapx)]
#![feature(slice_ptr_get)]
#![allow(invalid_reference_casting)]

use std::ptr::NonNull;

/// UNSOUND: `as_ptr` borrows `s` as shared, so the pointer may not write.
#[rapx::verify]
pub fn unsound_first(s: &mut [u32; 4]) -> &mut u32 {
    let p = s.as_ptr().cast_mut();
    unsafe { &mut *p }
}

/// UNSOUND: the same for a whole slice, whose size is not known statically.
#[rapx::verify]
pub fn unsound_whole_slice(s: &mut [u32]) -> &mut [u32] {
    let p = &*s as *const [u32] as *mut [u32];
    unsafe { &mut *p }
}

/// UNSOUND: an element of a shared slice, as in
/// `<[T]>::get_disjoint_unchecked_mut`.
#[rapx::verify]
#[rapx::requires(InBound(s, i))]
pub unsafe fn unsound_element<T>(s: &mut [T], i: usize) -> &mut T {
    let p = &*s as *const [T] as *mut [T];
    unsafe { &mut *p.get_unchecked_mut(i) }
}

/// UNSOUND: `NonNull::as_mut` also makes a `&mut`.
#[rapx::verify]
pub fn unsound_nonnull_as_mut(x: &mut u32) {
    let mut p = NonNull::from(&*x);
    unsafe { *p.as_mut() = 1 }
}

#[rapx::verify]
pub fn unbounded_nonnull<'a, 'b>(input: &'a mut u32) -> &'b mut u32 {
    let mut ptr = NonNull::from(input);
    unsafe { ptr.as_mut() }
}
