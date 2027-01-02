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

#[rapx::verify]
pub fn null_ref() -> bool {
    unsafe { std::ptr::null::<u32>().as_ref() }.is_none()
}
#[rapx::verify]
pub fn null_mut() -> bool {
    unsafe { std::ptr::null_mut::<u32>().as_mut() }.is_none()
}
#[rapx::verify]
pub fn alias_ref(x: &mut u32) -> u32 {
    let p = x as *mut u32;
    let r = unsafe { p.as_ref() }.unwrap();
    unsafe { *p = 2 };
    *r
}
#[rapx::verify]
pub fn alias_mut(x: &mut u32) -> u32 {
    let p = x as *mut u32;
    let r = unsafe { p.as_mut() }.unwrap();
    let old = unsafe { *p };
    *r = 1;
    old
}
#[rapx::verify]
pub fn valid_mut(x: &mut u32) -> u32 {
    let p = x as *mut u32;
    let r = unsafe { p.as_mut() }.unwrap();
    *r = 1;
    *r
}
#[rapx::requires(ValidPtr(p))]
#[rapx::requires(Init(p))]
#[rapx::requires(Align(p))]
unsafe fn borrow<'a>(p: *const u32) -> &'a u32 {
    unsafe { &*p }
}
#[rapx::verify]
pub fn custom_borrow(x: &mut u32) -> u32 {
    let p = x as *mut u32;
    let r = unsafe { borrow(p) };
    unsafe { *p = 3 };
    *r
}

unsafe extern "C" {
    #[rapx::requires(Ptr2Ref::<u32>(p))]
    fn opaque_borrow(p: *const u32);
}

#[rapx::verify]
pub fn ffi_borrow(x: &u32) {
    unsafe { opaque_borrow(x) };
}

#[inline(never)]
fn second<'a>(_: Option<&'a u32>, other: &'a u32) -> &'a u32 {
    other
}

#[rapx::verify]
pub fn unrelated_return(x: &mut u32, y: &u32) -> u32 {
    let p = x as *mut u32;
    let r = second(unsafe { p.as_ref() }, y);
    unsafe { *p = 2 };
    *r
}

#[rapx::verify]
pub fn replaced_view(x: &mut u32, y: &u32) -> u32 {
    let p = x as *mut u32;
    let mut r = unsafe { p.as_ref() }.unwrap();
    let old = *r;
    r = y;
    unsafe { *p = 2 };
    old ^ *r
}

#[rapx::verify]
pub fn disjoint_branches(x: &mut u32, write: bool) -> u32 {
    let p = x as *mut u32;
    let r = unsafe { p.as_ref() }.unwrap();
    if write {
        unsafe { *p = 2 };
    }
    if write { 0 } else { *r }
}

#[rapx::verify]
pub fn same_branch(x: &mut u32, write: bool) -> u32 {
    let p = x as *mut u32;
    let r = unsafe { p.as_ref() }.unwrap();
    if write {
        unsafe { *p = 2 };
    }
    if write { *r } else { 0 }
}
