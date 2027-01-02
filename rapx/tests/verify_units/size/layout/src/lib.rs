#![feature(register_tool, core_intrinsics)]
#![allow(internal_features)]
#![register_tool(rapx)]

#[rapx::requires(Size::<u32>(n))]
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

#[rapx::requires(Size::<[u8]>(1))]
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

#[repr(C, packed)]
pub struct Packed<T>(u8, T);

#[repr(C)]
pub union Overlap<T: Copy> {
    a: T,
    b: T,
}

#[rapx::requires(ValidNum(actual >= minimum))]
unsafe fn at_least(actual: usize, minimum: usize) {
    let _ = (actual, minimum);
}

#[rapx::verify]
pub fn packed_field_alignment<T>(_: &Packed<T>) {
    unsafe { at_least(align_of::<Packed<T>>(), align_of::<T>()) }
}

#[rapx::verify]
pub fn union_field_sum<T: Copy>(_: &Overlap<T>) {
    unsafe { at_least(size_of::<Overlap<T>>(), size_of::<T>() + size_of::<T>()) }
}

#[rapx::verify]
pub fn union_field_bound<T: Copy>(_: &Overlap<T>) {
    unsafe { at_least(size_of::<Overlap<T>>(), size_of::<T>()) }
}

#[rapx::verify]
pub fn array_element_stride(last: u16) {
    // A dynamic final element keeps the aggregate in MIR. Repeated bytes
    // make the expected value independent of the target's byte order.
    let words = [0x0101_u16, 0x0303, 0x0606, last];
    let bytes = unsafe { std::slice::from_raw_parts(words.as_ptr().cast::<u8>(), 8) };
    unsafe { at_least(bytes[3] as usize, 6) }
}

#[rapx::verify]
pub fn tuple_field_read<T: Copy>(pair: &(u8, T)) -> T {
    unsafe { std::ptr::read(&pair.1) }
}

#[rapx::requires(ValidNum(size_of(T) * n < isize::MAX))]
unsafe fn below_limit<T>(n: usize) {
    let _ = n;
}

#[rapx::verify]
pub fn strict_slice_limit(bytes: &[u8]) {
    // The largest valid byte slice can have exactly isize::MAX elements.
    unsafe { below_limit::<u8>(bytes.len()) }
}

// The public wrapper panics for (), before it reaches the intrinsic.
#[rapx::verify]
pub fn public_zst_offset(p: &()) -> isize {
    let p = core::ptr::from_ref(p);
    unsafe { p.offset_from(p) }
}

#[rapx::verify]
pub fn intrinsic_zst_offset(p: &()) -> isize {
    let p = core::ptr::from_ref(p);
    unsafe { core::intrinsics::ptr_offset_from(p, p) }
}

#[rapx::verify]
#[rapx::requires(NonZST::<T>())]
pub unsafe fn intrinsic_non_zst_offset<T>(p: &T) -> isize {
    let p = core::ptr::from_ref(p);
    unsafe { core::intrinsics::ptr_offset_from(p, p) }
}
