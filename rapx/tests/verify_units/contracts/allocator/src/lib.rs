#![feature(register_tool)]
#![register_tool(rapx)]
use std::alloc::{AllocError, Allocator, Layout};
use std::ptr::NonNull;

pub struct Reject;
#[rapx::verify]
unsafe impl Allocator for Reject {
    fn allocate(&self, _: Layout) -> Result<NonNull<[u8]>, AllocError> {
        Err(AllocError)
    }
    unsafe fn deallocate(&self, _: NonNull<u8>, _: Layout) {}
}

pub struct Empty;
#[rapx::verify]
unsafe impl Allocator for Empty {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if layout.size() == 0 {
            Ok(NonNull::slice_from_raw_parts(layout.dangling_ptr(), 0))
        } else {
            Err(AllocError)
        }
    }
    unsafe fn deallocate(&self, _: NonNull<u8>, _: Layout) {}
}

pub struct Short;
#[rapx::verify]
unsafe impl Allocator for Short {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if layout.size() == 0 {
            return Err(AllocError);
        }
        Ok(NonNull::slice_from_raw_parts(layout.dangling_ptr(), 0))
    }
    unsafe fn deallocate(&self, _: NonNull<u8>, _: Layout) {}
}
pub struct One;
#[rapx::verify]
unsafe impl Allocator for One {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if layout.size() == 1 && layout.align() == 1 {
            let p = Box::leak(Box::new(0u8));
            Ok(NonNull::slice_from_raw_parts(NonNull::from(p), 1))
        } else {
            Err(AllocError)
        }
    }
    unsafe fn deallocate(&self, _: NonNull<u8>, _: Layout) {}
}
