#![feature(register_tool)]
#![register_tool(rapx)]

use std::alloc::{GlobalAlloc, Layout, System};

// The bundled contract of `GlobalAlloc::alloc` requires a nonzero size. It
// belongs to the trait, so an implementation in this crate can rely on it.
pub struct Forward;
unsafe impl GlobalAlloc for Forward {
    #[rapx::verify]
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
}

// The inner call uses another layout, whose size is zero.
pub struct WrongLayout;
unsafe impl GlobalAlloc for WrongLayout {
    #[rapx::verify]
    unsafe fn alloc(&self, _layout: Layout) -> *mut u8 {
        unsafe { System.alloc(Layout::new::<()>()) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
}
