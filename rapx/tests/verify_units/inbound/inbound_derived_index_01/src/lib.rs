#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

// SOUND: `index - 1` lies in `[0, len)` when `index >= 1` and the caller
// contract establishes `InBound(data, index)` (i.e. `index < data.len()`).
#[rapx::verify]
#[rapx::requires(InBound(data, index))]
pub unsafe fn derived_index_minus_one(data: &[u32], index: usize) -> u32 {
    if index >= 1 {
        unsafe { *data.get_unchecked(index - 1) }
    } else {
        0
    }
}

#[rapx::requires(InBound::<u32>(iter(xs), 2))]
unsafe fn require_element_bounds(xs: &[*const u32]) {
    let _ = xs;
}

#[rapx::verify]
pub fn unknown_element_bounds(xs: &[*const u32]) {
    unsafe { require_element_bounds(xs) }
}

#[rapx::verify]
pub fn empty_element_bounds(xs: &[*const u32]) {
    if xs.is_empty() {
        unsafe { require_element_bounds(xs) }
    }
}
