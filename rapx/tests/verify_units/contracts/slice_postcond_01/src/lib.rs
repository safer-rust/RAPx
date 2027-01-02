#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

use std::ops::Range;
use std::ptr;

pub unsafe trait Sub<T> {
    /// The result covers its whole length within `slice`.
    #[rapx::requires(InBound(slice, self))]
    #[rapx::ensures(InBound::<[T]>(return))]
    #[rapx::ensures(SliceOffset(return, slice, self))]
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
    #[rapx::ensures(InBound::<[T]>(return))]
    #[rapx::ensures(SliceOffset(return, slice, self))]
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

pub unsafe trait At<T: ?Sized> {
    type Output: ?Sized;
    #[rapx::requires(InBound(slice, self))]
    #[rapx::ensures(InBound::<Self::Output>(return))]
    #[rapx::ensures(SliceOffset(return, slice, self))]
    unsafe fn at(self, slice: &T) -> *const Self::Output;
}

// The return type is written as `Self::Output`, like `<Last as SliceIndex<[T]>>`.
// The contract's `Self::Output` is still `T`, so the result is one element.
#[rapx::verify]
unsafe impl<T> At<[T]> for usize {
    type Output = T;
    unsafe fn at(self, slice: &[T]) -> *const Self::Output {
        unsafe { slice.as_ptr().add(self) }
    }
}

// A range index in a precondition bounds its end: `s[r.start..r.end]` is in
// the slice.
#[rapx::verify]
#[rapx::requires(InBound(s, r))]
pub unsafe fn range_deref<T>(s: &[T], r: Range<usize>) -> &[T] {
    unsafe { &*ptr::slice_from_raw_parts(s.as_ptr().add(r.start), r.end - r.start) }
}

// The returned pointer targets u8, while the contract names the associated u32.
pub unsafe trait Different {
    type Output;
    #[rapx::ensures(Size::<Self::Output>(1))]
    fn ptr(self) -> *const u8;
}
#[rapx::verify]
unsafe impl Different for u8 {
    type Output = u32;
    fn ptr(self) -> *const u8 {
        &0
    }
}

pub unsafe trait Short<T> {
    #[rapx::requires(InBound(slice, self))]
    #[rapx::ensures(SliceOffset(return, slice, self))]
    unsafe fn short(self, slice: &[T]) -> *const [T];
}
#[rapx::verify]
unsafe impl<T> Short<T> for Range<usize> {
    unsafe fn short(self, slice: &[T]) -> *const [T] {
        unsafe { ptr::slice_from_raw_parts(slice.as_ptr().add(self.start), 0) }
    }
}
pub unsafe trait Shift<T> {
    #[rapx::requires(InBound(slice, self))]
    #[rapx::ensures(SliceOffset(return, slice, self))]
    unsafe fn shifted(self, slice: &[T]) -> *const [T];
}
#[rapx::verify]
unsafe impl<T> Shift<T> for Range<usize> {
    unsafe fn shifted(self, slice: &[T]) -> *const [T] {
        ptr::slice_from_raw_parts(slice.as_ptr(), self.end - self.start)
    }
}
unsafe extern "Rust" {
    fn unknown_length() -> usize;
}
pub unsafe trait Opaque<T> {
    #[rapx::requires(InBound(slice, self))]
    #[rapx::ensures(SliceOffset(return, slice, self))]
    unsafe fn opaque(self, slice: &[T]) -> *const [T];
}
#[rapx::verify]
unsafe impl<T> Opaque<T> for Range<usize> {
    unsafe fn opaque(self, slice: &[T]) -> *const [T] {
        unsafe { ptr::slice_from_raw_parts(slice.as_ptr().add(self.start), unknown_length()) }
    }
}

#[rapx::verify]
#[rapx::ensures(SliceOffset(return, slice, 0))]
pub fn first_ptr(slice: &[u32]) -> *const u32 {
    slice.as_ptr()
}

#[rapx::verify]
#[rapx::ensures(SliceOffset(return, slice, 1))]
#[rapx::requires(InBound(slice, 1))]
pub unsafe fn second_ptr(slice: &[u32]) -> *const u32 {
    unsafe { slice.as_ptr().add(1) }
}

#[rapx::verify]
#[rapx::ensures(SliceOffset(return, slice, 1))]
pub fn wrong_second_ptr(slice: &[u32]) -> *const u32 {
    slice.as_ptr()
}

pub unsafe trait ZstRange {
    type Output: ?Sized;
    #[rapx::requires(InBound(slice, self))]
    #[rapx::ensures(SliceOffset(return, slice, self))]
    fn range(self, slice: &[()]) -> *const Self::Output;
}

#[rapx::verify]
unsafe impl ZstRange for Range<usize> {
    type Output = [()];
    fn range(self, slice: &[()]) -> *const Self::Output {
        ptr::slice_from_raw_parts(slice.as_ptr(), self.end - self.start)
    }
}

#[rapx::verify]
#[rapx::requires(InBound(slice, r))]
#[rapx::ensures(SliceOffset(return, slice, r))]
pub fn wrong_zst_length(slice: &[()], r: Range<usize>) -> *const [()] {
    ptr::slice_from_raw_parts(slice.as_ptr(), 0)
}

#[rapx::verify]
#[rapx::ensures(SliceOffset(return, slice, 0))]
pub fn unrelated_allocation(other: &[u32], slice: &[u32]) -> *const u32 {
    let _ = slice;
    other.as_ptr()
}
