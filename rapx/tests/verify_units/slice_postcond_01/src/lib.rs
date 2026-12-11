#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

use std::ops::Range;
use std::ptr;

pub unsafe trait Sub<T> {
    /// The result covers its whole length within `slice`.
    #[rapx::requires(InBound(slice, self))]
    #[rapx::ensures(InBound(return, [T]))]
    unsafe fn sub(self, slice: &[T]) -> *const [T];
}

// `start..end` of the slice, like `<Range<usize> as SliceIndex<[T]>>`.
#[rapx::verify]
unsafe impl<T> Sub<T> for Range<usize> {
    unsafe fn sub(self, slice: &[T]) -> *const [T] {
        unsafe { ptr::slice_from_raw_parts(slice.as_ptr().add(self.start), self.end - self.start) }
    }
}

pub unsafe trait SubLong<T> {
    #[rapx::requires(InBound(slice, self))]
    #[rapx::ensures(InBound(return, [T]))]
    unsafe fn sub_long(self, slice: &[T]) -> *const [T];
}

// One element too long: `0..len` gives a result past the end of the slice.
#[rapx::verify]
unsafe impl<T> SubLong<T> for Range<usize> {
    unsafe fn sub_long(self, slice: &[T]) -> *const [T] {
        unsafe {
            ptr::slice_from_raw_parts(slice.as_ptr().add(self.start), self.end - self.start + 1)
        }
    }
}

// A range index in a precondition bounds its end: `s[r.start..r.end]` is in
// the slice.
#[rapx::verify]
#[rapx::requires(InBound(s, r))]
pub unsafe fn range_deref<T>(s: &[T], r: Range<usize>) -> &[T] {
    unsafe { &*ptr::slice_from_raw_parts(s.as_ptr().add(r.start), r.end - r.start) }
}
