#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(unused)]

#[rapx::verify]
#[rapx::requires(ValidPtr::<i32>(ptr, 1))]
#[rapx::requires(Align::<i32>(ptr))]
#[rapx::requires(Init::<i32>(ptr, 1))]
#[rapx::requires(Alive::<'b>(ptr))]
#[rapx::requires(Alias(ptr))]
pub unsafe fn as_ref_mut<'b>(ptr: *mut i32) -> &'b mut i32 {
    unsafe { &mut *ptr }
}

// SOUND: `ptr` is `Alive::<'a>(ptr)` with `'a: 'b` (`'a` outlives `'b`), so the
// longer assumption covers the shorter demand — a lifetime narrowing.
#[rapx::verify]
#[rapx::requires(ValidPtr::<i32>(ptr, 1))]
#[rapx::requires(Align::<i32>(ptr))]
#[rapx::requires(Init::<i32>(ptr, 1))]
#[rapx::requires(Alive::<'a>(ptr))]
#[rapx::requires(Alias(ptr))]
pub unsafe fn narrow<'a: 'b, 'b>(ptr: *mut i32) -> &'b mut i32 {
    let r = unsafe { as_ref_mut(ptr) };
    r
}

// A value parameter and a lifetime can share the same spelling.
#[rapx::verify]
#[rapx::requires(ValidPtr::<i32>(ptr, 1))]
#[rapx::requires(Align::<i32>(ptr))]
#[rapx::requires(Init::<i32>(ptr, 1))]
#[rapx::requires(Alive::<'a>(ptr))]
#[rapx::requires(Alias(ptr))]
pub unsafe fn same_spelling<'a: 'b, 'b>(ptr: *mut i32, a: usize) -> &'b mut i32 {
    unsafe { as_ref_mut(ptr) }
}
