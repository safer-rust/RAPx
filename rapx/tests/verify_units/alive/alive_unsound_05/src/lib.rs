#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(unused)]

#[rapx::verify]
#[rapx::requires(ValidPtr::<i32>(ptr, 1))]
#[rapx::requires(Align::<i32>(ptr))]
#[rapx::requires(Init::<i32>(ptr, 1))]
#[rapx::requires(Alive::<'static>(ptr))]
#[rapx::requires(Alias(ptr))]
pub unsafe fn as_ref_mut_static(ptr: *mut i32) -> &'static mut i32 {
    unsafe { &mut *ptr }
}

// UNSOUND: `ptr` is only `Alive::<'a>(ptr)`, but `as_ref_mut_static` requires
// `Alive::<'static>(ptr)` — a lifetime widening, not a use-after-free.
#[rapx::verify]
#[rapx::requires(ValidPtr::<i32>(ptr, 1))]
#[rapx::requires(Align::<i32>(ptr))]
#[rapx::requires(Init::<i32>(ptr, 1))]
#[rapx::requires(Alive::<'a>(ptr))]
#[rapx::requires(Alias(ptr))]
pub unsafe fn widen<'a>(ptr: *mut i32) -> &'a mut i32 {
    let r = unsafe { as_ref_mut_static(ptr) };
    r
}

#[rapx::requires(Alive::<'static>(p))]
unsafe fn requires_static(p: &i32) {}

#[rapx::verify]
pub fn borrowed_reference(p: &i32) {
    unsafe { requires_static(p) }
}

#[rapx::verify]
pub fn static_reference(p: &'static i32) {
    unsafe { requires_static(p) }
}
