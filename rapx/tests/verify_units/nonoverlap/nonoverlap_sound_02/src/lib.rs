#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]
#![allow(dead_code, unused_assignments)]

use std::ptr::NonNull;

#[rapx::verify]
pub fn sound_copy_nonoverlapping_disjoint(data: &mut [u32; 4]) {
    let src = data.as_ptr();
    let dst = unsafe { data.as_mut_ptr().add(2) };
    unsafe {
        std::ptr::copy_nonoverlapping(src, dst, 2);
    }
}

#[rapx::verify]
pub fn sound_zero_copy_same_pointer() {
    let mut value = 1u32;
    let ptr = &mut value as *mut u32;
    unsafe { std::ptr::copy_nonoverlapping(ptr, ptr, 0) };
}

#[rapx::verify]
pub fn sound_symbolic_disjoint_copy(data: &mut [u32; 4], n: usize) {
    if n <= 2 {
        let src = data.as_ptr();
        let dst = unsafe { data.as_mut_ptr().add(2) };
        unsafe { std::ptr::copy_nonoverlapping(src, dst, n) };
    }
}

#[rapx::invariant(NonOverlap::<u16>(first, second.unwrap_if_some(), 1))]
pub struct PointerPair {
    first: *const u8,
    second: Option<NonNull<u8>>,
}

#[rapx::requires(NonOverlap::<u16>(pair.first, pair.second.unwrap_if_some(), bytes / 2))]
unsafe fn check_ranges(pair: &PointerPair, bytes: usize) {
    let _ = (pair, bytes);
}

#[rapx::verify]
pub fn sound_projected_ranges(data: &[u8; 4]) {
    let first = data.as_ptr();
    let second = Some(NonNull::from(&data[2]));
    unsafe { check_ranges(&PointerPair { first, second }, 2) };
}

#[rapx::verify]
pub fn overlapping_projected_ranges(data: &[u8; 4]) {
    let first = data.as_ptr();
    let second = Some(NonNull::from(&data[1]));
    unsafe { check_ranges(&PointerPair { first, second }, 2) };
}

impl PointerPair {
    #[rapx::verify]
    pub fn sound_forward_projected_ranges(&self) {
        unsafe { check_ranges(self, 2) };
    }

    #[rapx::verify]
    pub fn overlapping_replaced_range(&mut self) {
        if let Some(second) = self.second {
            self.first = second.as_ptr();
        }
        unsafe { check_ranges(self, 2) };
    }
}

#[rapx::verify]
#[rapx::requires(NonOverlap::<u16>(first, second, 1))]
pub unsafe fn sound_loop_ranges(
    first: *const u8,
    second: *const u8,
    mut rounds: usize,
) -> (*const u8, *const u8) {
    #[rapx::loops::invariant(NonOverlap::<u16>(first, second, 1))]
    while rounds > 0 {
        rounds -= 1;
    }
    (first, second)
}

#[rapx::verify]
#[rapx::requires(NonOverlap::<u16>(first, second, 1))]
pub unsafe fn overlapping_loop_ranges(
    first: *const u8,
    mut second: *const u8,
    mut rounds: usize,
) -> (*const u8, *const u8) {
    #[rapx::loops::invariant(NonOverlap::<u16>(first, second, 1))]
    while rounds > 0 {
        second = first;
        rounds -= 1;
    }
    (first, second)
}
