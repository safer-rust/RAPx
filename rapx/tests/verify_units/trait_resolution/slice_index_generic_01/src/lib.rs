#![feature(register_tool)]
#![register_tool(rapx)]
#![feature(slice_index_methods)]
#![feature(ptr_metadata)]
#![allow(dead_code)]

use std::ptr;
use std::slice::SliceIndex;

// `<[T]>::get_unchecked`: `s` is a reference, so by the conditional `ensures`
// of `SliceIndex::get_unchecked`, so is the result, for every `I`.
#[rapx::verify]
#[rapx::requires(InBound(s, index))]
pub unsafe fn get_generic<T, I: SliceIndex<[T]>>(s: &[T], index: I) -> &I::Output {
    unsafe { &*index.get_unchecked(s) }
}

#[rapx::verify]
#[rapx::requires(InBound(s, index))]
pub unsafe fn get_generic_mut<T, I: SliceIndex<[T]>>(s: &mut [T], index: I) -> &mut I::Output {
    unsafe { &mut *index.get_unchecked_mut(s) }
}

// Misaligned by one byte. The generic body is not proved, and the
// monomorphized instances report the misaligned dereference.
#[rapx::verify]
#[rapx::requires(InBound(s, index))]
pub unsafe fn misaligned_generic<T, I: SliceIndex<[T]>>(s: &[T], index: I) -> &I::Output
where
    I::Output: Sized,
{
    let p = unsafe { index.get_unchecked(s) } as *const u8;
    unsafe { &*(p.wrapping_add(1) as *const I::Output) }
}

// Start of `a`, length of `b`. Each one is in bounds, the mix is not.
#[rapx::verify]
#[rapx::requires(InBound(s, a))]
#[rapx::requires(InBound(s, b))]
pub unsafe fn mixed_span<T, I: SliceIndex<[T]>>(s: &[T], a: I, b: I) -> &I::Output {
    let pa = unsafe { a.get_unchecked(s) };
    let pb = unsafe { b.get_unchecked(s) };
    let q: *const I::Output = ptr::from_raw_parts(pa as *const (), ptr::metadata(pb));
    unsafe { &*q }
}

// Nothing says that `p` is aligned for the projection.
#[rapx::verify]
#[rapx::requires(NonNull(p))]
#[rapx::requires(Allocated(p))]
#[rapx::requires(InBound(p))]
#[rapx::requires(Init(p))]
#[rapx::requires(Alias(p))]
pub unsafe fn raw_projection<'a, T: 'a, I: SliceIndex<[T]>>(p: *const I::Output) -> &'a I::Output
where
    I::Output: Sized,
{
    unsafe { &*p }
}
