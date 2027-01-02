#![feature(
    get_disjoint_mut_helpers,
    register_tool,
    slice_ptr_get,
    stmt_expr_attributes
)]
#![register_tool(rapx)]

use core::slice::{GetDisjointMutIndex, SliceIndex};
use std::mem::MaybeUninit;

fn buffer_pointer<T>(buffer: &mut MaybeUninit<T>) -> *mut T {
    (&raw mut *buffer).cast()
}

#[rapx::requires(InBound::<T>(base, index))]
unsafe fn slot_pointer<T>(base: *mut T, index: usize) -> *mut T {
    unsafe { base.add(index) }
}

/// The caller must provide an in-bounds slice index for every output slot.
#[rapx::verify]
#[rapx::requires(InBound(values, indices))]
pub unsafe fn shared_references<'a, const N: usize>(
    values: &'a [u32],
    indices: [usize; N],
) -> [&'a u32; N] {
    let mut result = MaybeUninit::<[&u32; N]>::uninit();
    let result_ptr = buffer_pointer(&mut result);
    #[rapx::loops::invariant(i <= N)]
    #[rapx::loops::invariant(Init::<&u32>(result, i))]
    for i in 0..N {
        unsafe {
            let index = *indices.get_unchecked(i);
            let reference = values.get_unchecked(index);
            slot_pointer(result_ptr as *mut &u32, i).write(reference);
        }
    }
    unsafe { result.assume_init() }
}

/// Extending the lifetime of the selected elements is invalid.
#[rapx::verify]
#[rapx::requires(InBound(values, indices))]
pub unsafe fn escaping_references<const N: usize>(
    values: &[u32],
    indices: [usize; N],
) -> [&'static u32; N] {
    assert!(N <= 1);
    let slice: *const [u32] = values;
    let mut result = MaybeUninit::<[&'static u32; N]>::uninit();
    let result_ptr = result.as_mut_ptr();
    #[rapx::loops::invariant(i <= N)]
    #[rapx::loops::invariant(Init::<&u32>(result, i))]
    for i in 0..N {
        unsafe {
            let index = *indices.get_unchecked(i);
            let reference = &*slice.get_unchecked(index);
            result_ptr.cast::<&u32>().add(i).write(reference);
        }
    }
    unsafe { result.assume_init() }
}

/// In-bounds indices may still select an element twice.
#[rapx::verify]
#[rapx::requires(InBound(values, indices))]
pub unsafe fn duplicate_references<'a, const N: usize>(
    values: &'a mut [u32],
    indices: [usize; N],
) -> [&'a mut u32; N] {
    assert!(N <= 2);
    let slice: *mut [u32] = values;
    let mut result = MaybeUninit::<[&mut u32; N]>::uninit();
    let result_ptr = result.as_mut_ptr();
    #[rapx::loops::invariant(i <= N)]
    #[rapx::loops::invariant(Init::<&mut u32>(result, i))]
    for i in 0..N {
        unsafe {
            let index = *indices.get_unchecked(i);
            let reference = &mut *slice.get_unchecked_mut(index);
            result_ptr.cast::<&mut u32>().add(i).write(reference);
        }
    }
    unsafe { result.assume_init() }
}

/// Each selected element has exactly one reference in the output.
#[rapx::verify]
#[rapx::requires(InBound(values, indices))]
#[rapx::requires(NonOverlap(indices))]
pub unsafe fn unique_references<'a, const N: usize>(
    values: &'a mut [u32],
    indices: [usize; N],
    _enabled: bool,
) -> [&'a mut u32; N] {
    let slice: *mut [u32] = values;
    let mut result = MaybeUninit::<[&mut u32; N]>::uninit();
    let result_ptr = result.as_mut_ptr();
    #[rapx::loops::invariant(i <= N)]
    #[rapx::loops::invariant(Init::<&mut u32>(result, i))]
    for i in 0..N {
        unsafe {
            let index = *indices.get_unchecked(i);
            let reference = &mut *slice.get_unchecked_mut(index);
            result_ptr.cast::<&mut u32>().add(i).write(reference);
        }
    }
    unsafe { result.assume_init() }
}

fn available(enabled: bool) -> Result<(), ()> {
    let flags = [enabled];
    let mut cursor = flags.iter();
    match cursor.next() {
        Some(&true) => Ok(()),
        _ => Err(()),
    }
}

#[rapx::verify]
#[rapx::requires(InBound(values, indices))]
#[rapx::requires(NonOverlap(indices))]
pub unsafe fn wrapped_unique_references<'a, const COUNT: usize>(
    values: &'a mut [u32],
    indices: [usize; COUNT],
    enabled: bool,
) -> Result<[&'a mut u32; COUNT], ()> {
    available(enabled)?;
    Ok(unsafe { unique_references(values, indices, enabled) })
}

#[rapx::verify]
#[rapx::requires(InBound(values, indices))]
#[rapx::requires(NonOverlap(indices))]
pub unsafe fn indexed_references<T, I, const N: usize>(
    values: &mut [T],
    indices: [I; N],
) -> [&mut I::Output; N]
where
    I: GetDisjointMutIndex + SliceIndex<[T]>,
{
    let slice: *mut [T] = values;
    let mut result = MaybeUninit::<[&mut I::Output; N]>::uninit();
    let result_ptr = result.as_mut_ptr();
    #[rapx::loops::invariant(i <= N)]
    #[rapx::loops::invariant(Init::<&mut I::Output>(result, i))]
    for i in 0..N {
        unsafe {
            let index = indices.get_unchecked(i).clone();
            result_ptr
                .cast::<&mut I::Output>()
                .add(i)
                .write(&mut *slice.get_unchecked_mut(index));
        }
    }
    unsafe { result.assume_init() }
}

#[rapx::verify]
#[rapx::requires(InBound(values, indices))]
#[rapx::requires(NonOverlap(indices))]
pub unsafe fn wrapped_indexed_references<T, I, const N: usize>(
    values: &mut [T],
    indices: [I; N],
) -> Result<[&mut I::Output; N], ()>
where
    I: GetDisjointMutIndex + SliceIndex<[T]>,
{
    Ok(unsafe { indexed_references(values, indices) })
}

// Even non-overlapping inputs cannot justify reading the same slot twice.
#[rapx::verify]
#[rapx::requires(InBound(values, indices))]
#[rapx::requires(NonOverlap(indices))]
pub unsafe fn repeated_index<T, I, const N: usize>(
    values: &mut [T],
    indices: [I; N],
) -> [&mut I::Output; N]
where
    I: GetDisjointMutIndex + SliceIndex<[T]>,
{
    assert!(N <= 2);
    let slice: *mut [T] = values;
    let mut result = MaybeUninit::<[&mut I::Output; N]>::uninit();
    let result_ptr = result.as_mut_ptr();
    #[rapx::loops::invariant(i <= N)]
    #[rapx::loops::invariant(Init::<&mut I::Output>(result, i))]
    for i in 0..N {
        unsafe {
            let index = indices.get_unchecked(0).clone();
            result_ptr
                .cast::<&mut I::Output>()
                .add(i)
                .write(&mut *slice.get_unchecked_mut(index));
        }
    }
    unsafe { result.assume_init() }
}

// The association is Project<T>::Part, with T denoting the element.
pub unsafe trait Project<T> {
    type Part: ?Sized;
    #[rapx::requires(InBound(slice, self))]
    #[rapx::requires(Allocated::<[T]>(slice, 1))]
    #[rapx::ensures(SliceOffset(return, slice, self))]
    #[rapx::ensures(InBound::<Self::Part>(return))]
    #[rapx::ensures(Ptr2Ref::<Self::Part>(return) if Ptr2Ref::<[T]>(slice))]
    unsafe fn project(self, slice: *mut [T]) -> *mut Self::Part;
}
unsafe impl<T, I: SliceIndex<[T]>> Project<T> for I {
    type Part = I::Output;
    unsafe fn project(self, slice: *mut [T]) -> *mut Self::Part {
        unsafe { slice.get_unchecked_mut(self) }
    }
}

#[rapx::verify]
#[rapx::requires(InBound(values, indices))]
#[rapx::requires(NonOverlap(indices))]
pub unsafe fn projected_references<T, I, const N: usize>(
    values: &mut [T],
    indices: [I; N],
) -> [&mut I::Part; N]
where
    I: GetDisjointMutIndex + Project<T>,
{
    let slice: *mut [T] = values;
    let mut result = MaybeUninit::<[&mut I::Part; N]>::uninit();
    let result_ptr = result.as_mut_ptr();
    #[rapx::loops::invariant(i <= N)]
    #[rapx::loops::invariant(Init::<&mut I::Part>(result, i))]
    for i in 0..N {
        unsafe {
            let index = indices.get_unchecked(i).clone();
            result_ptr
                .cast::<&mut I::Part>()
                .add(i)
                .write(&mut *index.project(slice));
        }
    }
    unsafe { result.assume_init() }
}
