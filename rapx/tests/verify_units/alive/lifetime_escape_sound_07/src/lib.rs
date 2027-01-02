#![feature(register_tool)]
#![register_tool(rapx)]

use std::{marker::PhantomData, mem::MaybeUninit, slice};

/// SOUND: `<[T]>::split_first_chunk`. The array made from `first` keeps the
/// region `'a` of `s`.
#[rapx::verify]
pub fn split_first_chunk_bounded<'a, T, const N: usize>(
    s: &'a [T],
) -> Option<(&'a [T; N], &'a [T])> {
    let Some((first, tail)) = s.split_at_checked(N) else {
        return None;
    };
    Some((unsafe { &*first.as_ptr().cast::<[T; N]>() }, tail))
}

/// SOUND: `<[T]>::split_first_chunk_mut`.
#[rapx::verify]
pub fn split_first_chunk_mut_bounded<'a, T, const N: usize>(
    s: &'a mut [T],
) -> Option<(&'a mut [T; N], &'a mut [T])> {
    let Some((first, tail)) = s.split_at_mut_checked(N) else {
        return None;
    };
    Some((unsafe { &mut *first.as_mut_ptr().cast::<[T; N]>() }, tail))
}

/// SOUND: the references are written into an array and returned by
/// `assume_init`, as in `<[T]>::get_disjoint_unchecked_mut`. They keep the
/// region `'a` of `a`.
#[rapx::verify]
pub fn written_refs_bounded<'a>(a: &'a mut [u32; 2]) -> [&'a mut u32; 2] {
    let p = a.as_mut_ptr();
    let mut refs: MaybeUninit<[&'a mut u32; 2]> = MaybeUninit::uninit();
    let out = refs.as_mut_ptr().cast::<&'a mut u32>();
    unsafe {
        out.write(&mut *p);
        out.add(1).write(&mut *p.add(1));
        refs.assume_init()
    }
}

/// SOUND: the slice made from the parts of `s` keeps its region.
#[rapx::verify]
pub fn wrapped_slice_bounded<'a>(s: &'a [u32]) -> Option<&'a [u32]> {
    wrap(unsafe { slice::from_raw_parts(s.as_ptr(), s.len()) })
}

/// SOUND: the element keeps its own region `'a`, not the region of the slice.
#[rapx::verify]
pub fn element_bounded<'a>(s: &[&'a u32]) -> &'a u32 {
    assert!(s.len() >= 2);
    let pair = unsafe { &*s.as_ptr().cast::<[&'a u32; 2]>() };
    pair[1]
}

fn wrap<T>(value: T) -> Option<T> {
    Some(value)
}

#[rapx::invariant(Align::<u32>(ptr))]
#[rapx::invariant(Allocated::<u32>(ptr, 1))]
#[rapx::invariant(InBound::<u32>(ptr, 1))]
#[rapx::invariant(Init::<u32>(ptr, 1))]
#[rapx::invariant(Alive::<'a>(ptr))]
pub struct Cursor<'a> {
    ptr: *const u32,
    _marker: PhantomData<&'a u32>,
}

impl<'x> Cursor<'x> {
    /// SOUND: the value is live for `'x`.
    #[rapx::verify]
    pub fn get_bounded(&self) -> &'x u32 {
        unsafe { &*self.ptr }
    }
}
