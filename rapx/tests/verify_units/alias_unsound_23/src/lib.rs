#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

/// UNSOUND: a shared slice from `*const` is written through a safe cast to `*mut`.
#[rapx::requires(NonNull(ptr))]
#[rapx::requires(ValidPtr(ptr, u32, len))]
#[rapx::requires(Align(ptr, u32))]
#[rapx::requires(Init(ptr, u32, len))]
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

#[rapx::verify]
pub fn unsound_swap_nonoverlapping_through_shared(s: &[u32]) {
    if s.len() > 1 {
        let p = s.as_ptr() as *mut u32;
        unsafe { std::ptr::swap_nonoverlapping(p, p.add(1), 1) }
    }
}

#[rapx::verify]
pub fn unsound_mut_ref_through_shared_borrow(s: &mut [u32]) {
    if !s.is_empty() {
        let r = unsafe { &mut *(s.as_ptr() as *mut u32) };
        *r = 7;
    }
}

#[rapx::verify]
pub fn sound_write_through_cell_slice(s: &[std::cell::Cell<u32>]) {
    if !s.is_empty() {
        unsafe { s.as_ptr().cast_mut().cast::<u32>().write(7) }
    }
}

pub struct CellField {
    pub plain: u32,
    pub cell: std::cell::Cell<u32>,
}

#[rapx::verify]
pub fn sound_write_through_cell_field(w: &CellField) {
    let p = &raw const w.cell as *mut u32;
    unsafe { std::ptr::write(p, 7) }
}

#[rapx::verify]
pub fn unsound_write_plain_field_next_to_cell(w: &CellField) {
    let p = &raw const w.plain as *mut u32;
    unsafe { std::ptr::write(p, 7) }
}

#[rapx::verify]
pub fn sound_nonnull_write_shared_value<'a>(slot: &mut &'a u32, r: &'a u32) {
    unsafe { std::ptr::NonNull::from(slot).write(r) }
}

#[repr(C)]
pub struct PaddedCells {
    pub byte: std::cell::Cell<u8>,
    pub word: std::cell::Cell<u32>,
}

/// UNSOUND: bytes 1..4 are padding, which is outside any `UnsafeCell`.
#[rapx::verify]
pub fn unsound_write_padding_between_cells(w: &PaddedCells) {
    let p = w as *const PaddedCells as *mut u32;
    unsafe { std::ptr::write(p, 7) }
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
