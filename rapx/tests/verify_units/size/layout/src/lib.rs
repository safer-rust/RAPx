#![feature(register_tool)]
#![register_tool(rapx)]

#[rapx::requires(Size(u32, n))]
unsafe fn expect_size(n: usize) {
    let _ = n;
}

#[rapx::verify]
pub fn exact_size() {
    unsafe { expect_size(4) }
}

#[rapx::verify]
pub fn wrong_size() {
    unsafe { expect_size(3) }
}

#[rapx::verify]
pub fn guarded_size(n: usize) {
    if n == 4 {
        unsafe { expect_size(n) }
    }
}

#[rapx::requires(Size([u8], 1))]
unsafe fn expect_slice_size() {}

#[rapx::verify]
pub fn missing_metadata() {
    unsafe { expect_slice_size() }
}

#[rapx::verify]
#[rapx::requires(size_of(u32) == n)]
pub unsafe fn assumed_size(n: usize) {
    unsafe { expect_size(n) }
}

#[rapx::requires(p.addr() == 0)]
unsafe fn expect_null(p: *const u8) {
    let _ = p;
}

#[rapx::verify]
pub fn known_null() {
    unsafe { expect_null(core::ptr::null()) }
}

#[rapx::verify]
pub fn known_non_null(x: &u8) {
    unsafe { expect_null(x) }
}

#[rapx::verify]
pub fn unconstrained_ptr(p: *const u8) {
    unsafe { expect_null(p) }
}

#[rapx::verify]
#[rapx::requires(Null(p))]
pub unsafe fn assumed_null(p: *const u8) {
    unsafe { expect_null(p) }
}

#[rapx::verify]
pub fn guarded_null(p: *const u8) {
    if p as usize == 0 {
        unsafe { expect_null(p) }
    }
}

#[rapx::requires::any(p.addr() == 0, p.addr() % align_of(u32) == 0)]
unsafe fn null_or_aligned(p: *const u32) {
    let _ = p;
}

#[rapx::verify]
pub fn nullable_aligned(x: &u32) {
    unsafe {
        null_or_aligned(core::ptr::null());
        null_or_aligned(x);
    }
}

#[rapx::requires(NonNull(p))]
unsafe fn expect_nonnull(p: *const u8) {
    let _ = p;
}

#[rapx::verify]
#[rapx::requires(any(p.addr() == 0, NonNull(p)))]
pub unsafe fn nullable_does_not_imply_nonnull(p: *const u8) {
    unsafe { expect_nonnull(p) }
}

#[rapx::verify]
pub fn neither_null_nor_aligned() {
    unsafe { null_or_aligned(1usize as *const u32) }
}

use std::{alloc::Layout, ptr::NonNull};

#[rapx::verify]
#[rapx::ensures(return.unwrap_if_ok().addr() % layout.align() == 0)]
pub fn aligned_empty(layout: Layout) -> Result<NonNull<[u8]>, ()> {
    Ok(NonNull::slice_from_raw_parts(layout.dangling_ptr(), 0))
}

#[rapx::verify]
#[rapx::ensures(return.unwrap_if_ok().addr() % layout.align() == 0)]
pub fn ignores_alignment(layout: Layout) -> Result<NonNull<[u8]>, ()> {
    let _ = layout;
    Ok(NonNull::slice_from_raw_parts(NonNull::dangling(), 0))
}

#[rapx::verify]
#[rapx::ensures(return % divisor == 0)]
pub fn possibly_zero_divisor(divisor: usize) -> usize {
    divisor
}

#[rapx::verify]
#[rapx::ensures(Align(return.unwrap_if_ok(), layout.align()))]
pub fn dynamic_alignment(layout: Layout) -> Result<NonNull<[u8]>, ()> {
    Ok(NonNull::slice_from_raw_parts(layout.dangling_ptr(), 0))
}

#[rapx::verify]
#[rapx::ensures(Align(return.unwrap_if_ok(), layout.align()))]
pub fn dynamic_misalignment(layout: Layout) -> Result<NonNull<[u8]>, ()> {
    let _ = layout;
    Ok(NonNull::slice_from_raw_parts(NonNull::dangling(), 0))
}

#[rapx::verify]
#[rapx::ensures(layout.size() <= isize::MAX - (layout.align() - 1))]
pub fn layout_size_limit(layout: Layout) {
    let _ = layout;
}

#[rapx::verify]
#[rapx::ensures(layout.align() != 3)]
pub fn excludes_three(layout: Layout) {
    let _ = layout;
}

#[rapx::verify]
#[rapx::ensures(Align(return, 8))]
pub fn literal_alignment() -> *const u8 {
    8usize as *const u8
}
