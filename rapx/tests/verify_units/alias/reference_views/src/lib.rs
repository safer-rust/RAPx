#![feature(register_tool)]
#![register_tool(rapx)]
use std::slice::{from_raw_parts, from_raw_parts_mut};

#[rapx::verify]
pub fn shared_then_unique(s: &mut [u32; 2]) -> (&[u32], &mut [u32]) {
    let p = s.as_mut_ptr();
    unsafe { (from_raw_parts(p, 1), from_raw_parts_mut(p.add(1), 1)) }
}

#[rapx::verify]
pub fn unique_then_shared(s: &mut [u32; 2]) -> (&mut [u32], &[u32]) {
    let p = s.as_mut_ptr();
    unsafe { (from_raw_parts_mut(p, 1), from_raw_parts(p.add(1), 1)) }
}

#[rapx::verify]
pub fn reborrow_shared(s: &mut [u32; 2]) -> u32 {
    let p = s.as_mut_ptr();
    let parent = unsafe { from_raw_parts_mut(p, 2) };
    let child = unsafe { from_raw_parts(parent.as_ptr(), 1) };
    child[0]
}

#[rapx::verify]
pub fn reborrow_exclusive(s: &mut [u32; 2]) -> u32 {
    let p = s.as_mut_ptr();
    let parent = unsafe { from_raw_parts_mut(p, 2) };
    let child = unsafe { from_raw_parts_mut(parent.as_mut_ptr(), 1) };
    child[0]
}

#[rapx::verify]
pub fn reborrow_use_parent_after_child(s: &mut [u32; 2]) -> u32 {
    let p = s.as_mut_ptr();
    let parent = unsafe { from_raw_parts_mut(p, 2) };
    let child = unsafe { from_raw_parts(parent.as_ptr(), 1) };
    let first = child[0];
    parent[1] = first;
    first
}

#[rapx::verify]
pub fn same_origin(s: &mut [u32; 2]) -> usize {
    let p = s.as_mut_ptr();
    let a = unsafe { from_raw_parts_mut(p, 1) };
    let b = unsafe { from_raw_parts(p, 1) };
    a.len() + b.len()
}

#[rapx::verify]
pub fn shared_cell_to_unique(s: &mut [std::cell::UnsafeCell<u32>; 1]) -> usize {
    let p = s.as_mut_ptr();
    let a = unsafe { from_raw_parts(p, 1) };
    let b = unsafe { from_raw_parts_mut(p, 1) };
    a.len() + b.len()
}

#[rapx::verify]
pub fn exceeds_parent(s: &mut [u32; 2]) -> usize {
    let p = s.as_mut_ptr();
    let parent = unsafe { from_raw_parts_mut(p, 1) };
    let child = unsafe { from_raw_parts(parent.as_ptr(), 2) };
    child.len()
}
