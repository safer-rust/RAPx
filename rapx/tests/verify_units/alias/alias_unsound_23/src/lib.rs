#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

/// UNSOUND: a shared slice from `*const` is written through a safe cast to `*mut`.
#[rapx::requires(NonNull(ptr))]
#[rapx::requires(ValidPtr::<u32>(ptr, len))]
#[rapx::requires(Align::<u32>(ptr))]
#[rapx::requires(Init::<u32>(ptr, len))]
#[rapx::requires(Owning(ptr))]
#[rapx::requires(ValidNum(size_of(u32) * len <= isize::MAX))]
#[rapx::verify]
pub unsafe fn unsound_const_slice_then_cast_write(ptr: *const u32, len: usize) -> u32 {
    let slice = unsafe { std::slice::from_raw_parts(ptr, len) };

    if !slice.is_empty() {
        let q = ptr as *mut u32;
        unsafe {
            *q = 9;
        }
        slice[0]
    } else {
        0
    }
}

#[rapx::verify]
#[rapx::requires(ValidNum(a, "[0,s.len())"))]
#[rapx::requires(ValidNum(b, "[0,s.len())"))]
pub unsafe fn unsound_swap_through_shared<T>(s: &[T], a: usize, b: usize) {
    let p = s.as_ptr() as *mut T;
    unsafe { std::ptr::swap(p.add(a), p.add(b)) }
}

#[rapx::verify]
#[rapx::requires(ValidNum(i, "[0,s.len())"))]
pub unsafe fn unsound_write_through_shared(s: &[u32], i: usize) {
    let p = s.as_ptr() as *mut u32;
    unsafe { std::ptr::write(p.add(i), 1) }
}

#[rapx::verify]
#[rapx::requires(ValidNum(i, "[0,s.len())"))]
pub unsafe fn unsound_direct_write_through_shared(s: &[u32], i: usize) {
    let p = s.as_ptr() as *mut u32;
    unsafe { *p.add(i) = 1 }
}

#[rapx::verify]
pub fn unsound_local_shared_write() -> u32 {
    let data = [1_u32];
    let s = &data[..];
    let p = s.as_ptr() as *mut u32;
    unsafe { *p = 2; }
    s[0]
}

#[rapx::verify]
pub fn sound_write_through_mut(s: &mut [u32]) {
    if !s.is_empty() {
        unsafe { std::ptr::write(s.as_mut_ptr(), 1) }
    }
}

#[rapx::verify]
pub fn sound_write_through_unsafe_cell(cell: &std::cell::UnsafeCell<u32>) {
    unsafe { std::ptr::write(cell.get(), 1) }
}

#[rapx::verify]
pub fn sound_write_through_cell(cell: &std::cell::Cell<u32>) {
    unsafe { std::ptr::write(cell.as_ptr(), 1) }
}

#[rapx::verify]
pub fn sound_zero_sized_write_through_shared(s: &[()]) {
    if !s.is_empty() {
        unsafe { std::ptr::write(s.as_ptr() as *mut (), ()) }
    }
}

#[rapx::verify]
pub fn sound_zero_count_copy_through_shared() {
    let data = [1_u32];
    let s = &data[..];
    let p = s.as_ptr() as *mut u32;
    unsafe { std::ptr::copy(p, p, 0) }
}

#[rapx::verify]
pub fn sound_swap_two_mut_slices<T>(left: &mut [T], right: &mut [T]) {
    assert!(left.len() == right.len(), "slices have different lengths");
    unsafe { std::ptr::swap_nonoverlapping(left.as_mut_ptr(), right.as_mut_ptr(), left.len()) }
}

#[rapx::verify]
pub fn unsound_nonzero_copy_through_shared() {
    let data = [1_u32];
    let s = &data[..];
    let p = s.as_ptr() as *mut u32;
    unsafe { std::ptr::copy(p, p, 1) }
}
/// UNSOUND: `as_ptr` reborrows `s` as shared, so the `&mut` view cannot write.
#[rapx::verify]
pub unsafe fn unsound_mut_view_through_shared_borrow<T>(s: &mut [T]) -> &mut [T] {
    unsafe { std::slice::from_raw_parts_mut(s.as_ptr().cast_mut(), s.len()) }
}

#[rapx::verify]
pub fn sound_mut_view_through_cell_slice(s: &mut [std::cell::Cell<u32>]) {
    let v = unsafe { std::slice::from_raw_parts_mut(s.as_ptr().cast_mut(), s.len()) };
    if let Some(x) = v.first_mut() {
        *x = std::cell::Cell::new(7);
    }
}

#[rapx::verify]
pub fn sound_zero_sized_mut_view_through_shared(s: &mut [()]) {
    let v = unsafe { std::slice::from_raw_parts_mut(s.as_ptr().cast_mut(), s.len()) };
    if let Some(x) = v.first_mut() {
        *x = ();
    }
}

// The source of a mutable view need not be the first argument.
#[rapx::requires(Alias(p))]
unsafe fn view<'a>(_: usize, p: *mut u32) -> &'a mut u32 {
    unsafe { &mut *p }
}

#[rapx::verify]
fn view_from_shared(s: &u32) {
    let _ = unsafe { view(1, std::ptr::from_ref(s).cast_mut()) };
}

#[rapx::requires(NonNull(p))]
unsafe fn view_without_alias<'a>(p: *mut u32) -> &'a mut u32 {
    unsafe { &mut *p }
}

#[rapx::verify]
fn unchecked_view_from_shared(s: &u32) {
    let _ = unsafe { view_without_alias(std::ptr::from_ref(s).cast_mut()) };
}

#[rapx::requires(Alias(p))]
unsafe fn view_and_write<'a>(p: *mut u32, q: *mut u32) -> &'a mut u32 {
    unsafe {
        *q = 2;
        &mut *p
    }
}

#[rapx::verify]
fn write_other_through_shared(s: &mut u32, q: &u32) {
    let _ = unsafe { view_and_write(s, std::ptr::from_ref(q).cast_mut()) };
}
