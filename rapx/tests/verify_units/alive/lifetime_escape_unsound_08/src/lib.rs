#![feature(register_tool)]
#![register_tool(rapx)]

use std::{marker::PhantomData, mem::MaybeUninit, slice};

/// UNSOUND: the body of `<[T]>::split_first_chunk`, but the returned array
/// claims `'static`. The pointer comes from `first`, which `split_at_checked`
/// returns in `Option<(&[T], &[T])>`.
#[rapx::verify]
pub fn split_first_chunk_static<T, const N: usize>(s: &[T]) -> Option<(&'static [T; N], &[T])> {
    let Some((first, tail)) = s.split_at_checked(N) else {
        return None;
    };
    Some((unsafe { &*first.as_ptr().cast::<[T; N]>() }, tail))
}

/// UNSOUND: the same for `<[T]>::split_first_chunk_mut`.
#[rapx::verify]
pub fn split_first_chunk_mut_static<T, const N: usize>(
    s: &mut [T],
) -> Option<(&'static mut [T; N], &mut [T])> {
    let Some((first, tail)) = s.split_at_mut_checked(N) else {
        return None;
    };
    Some((unsafe { &mut *first.as_mut_ptr().cast::<[T; N]>() }, tail))
}

/// UNSOUND: the references are written into an array and returned by
/// `assume_init`, as in `<[T]>::get_disjoint_unchecked_mut`, but they claim the
/// region `'b` not tied to `'a`.
#[rapx::verify]
pub fn written_refs_unbounded<'a, 'b>(a: &'a mut [u32; 2]) -> [&'b mut u32; 2] {
    let p = a.as_mut_ptr();
    let mut refs: MaybeUninit<[&'b mut u32; 2]> = MaybeUninit::uninit();
    let out = refs.as_mut_ptr().cast::<&'b mut u32>();
    unsafe {
        out.write(&mut *p);
        out.add(1).write(&mut *p.add(1));
        refs.assume_init()
    }
}

/// UNSOUND: the slice made from the parts of `s` claims the region `'b`, and a
/// call puts it in `Some`.
#[rapx::verify]
pub fn wrapped_slice_unbounded<'a, 'b>(s: &'a [u32]) -> Option<&'b [u32]> {
    wrap(unsafe { slice::from_raw_parts(s.as_ptr(), s.len()) })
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
    /// UNSOUND: the value is live for `'x`, but the reference claims the region
    /// `'b`.
    #[rapx::verify]
    pub fn get_unbounded<'b>(&self) -> &'b u32 {
        unsafe { &*self.ptr }
    }
}
