#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]
#![deny(unsafe_op_in_unsafe_fn)]

pub struct Wrapper<T>(pub T);

// UNSOUND: nothing says `p` points to a live `Wrapper<T>`. `Wrapper<T>` has no
// known layout here and must not count as a ZST.
#[rapx::verify]
#[rapx::requires(NonNull(p))]
#[rapx::requires(Alias(p))]
pub unsafe fn unsound_any_generic_struct_pointer<'a, T>(p: *const Wrapper<T>) -> &'a Wrapper<T> {
    unsafe { &*p }
}
