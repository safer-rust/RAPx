#![feature(register_tool)]
#![register_tool(rapx)]
#![feature(slice_ptr_get)]

/// UNSOUND: `s` is shared, so the `&mut` may not point into it. Only `Alias`
/// fails: the pointer is in bounds and aligned.
#[rapx::verify]
#[rapx::requires(InBound(s, i))]
pub unsafe fn unsound_shared_element<T>(s: &[T], i: usize) -> &mut T {
    let p = s as *const [T] as *mut [T];
    unsafe { &mut *p.get_unchecked_mut(i) }
}
