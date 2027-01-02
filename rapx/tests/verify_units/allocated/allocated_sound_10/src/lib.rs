#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

pub struct Wrapper<T>(pub T);

#[rapx::requires(Allocated::<U>(_ptr, 1), kind = "precond")]
unsafe fn require_allocated_u<U>(_ptr: *const U) {}

// SOUND: `Box::new` allocates a whole `Wrapper<T>`, whose size is symbolic here.
#[rapx::verify]
pub fn sound_boxed_generic_struct_allocated<T>(x: T) -> *mut Wrapper<T> {
    let p = Box::into_raw(Box::new(Wrapper(x)));
    unsafe { require_allocated_u::<Wrapper<T>>(p) };
    p
}
