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

// UNSOUND: `ptr` is only `Alive::<'a>(ptr)`, but `as_ref_mut` requires
// `Alive::<'b>(ptr)` with `'b: 'a` (`'b` outlives `'a`, the longer region) — a
// lifetime widening, not a use-after-free.
#[rapx::verify]
#[rapx::requires(ValidPtr::<i32>(ptr, 1))]
#[rapx::requires(Align::<i32>(ptr))]
#[rapx::requires(Init::<i32>(ptr, 1))]
#[rapx::requires(Alive::<'a>(ptr))]
#[rapx::requires(Alias(ptr))]
pub unsafe fn widen<'a, 'b: 'a>(ptr: *mut i32) -> &'b mut i32 {
    let r = unsafe { as_ref_mut(ptr) };
    r
}

// The lifetime is sufficient, but the caller has not promised exclusivity.
#[rapx::verify]
#[rapx::requires(ValidPtr::<i32>(ptr, 1))]
#[rapx::requires(Align::<i32>(ptr))]
#[rapx::requires(Init::<i32>(ptr, 1))]
#[rapx::requires(Alive::<'b>(ptr))]
pub unsafe fn missing_alias<'b>(ptr: *mut i32) -> &'b mut i32 {
    unsafe { as_ref_mut(ptr) }
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<i32>(ptr, 1))]
#[rapx::requires(Align::<i32>(ptr))]
#[rapx::requires(Init::<i32>(ptr, 1))]
#[rapx::requires(Alive::<'b>(ptr))]
#[rapx::requires(Alias(ptr))]
pub unsafe fn two_views<'b>(ptr: *mut i32) -> &'b mut i32 {
    let first = unsafe { as_ref_mut(ptr) };
    let second = unsafe { as_ref_mut(ptr) };
    *first = 0;
    second
}
