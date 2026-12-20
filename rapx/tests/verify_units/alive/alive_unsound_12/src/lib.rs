#![feature(register_tool)]
#![register_tool(rapx)]

use std::marker::PhantomData;

#[rapx::invariant(Align(ptr, u32))]
#[rapx::invariant(Allocated(ptr, u32, 1))]
#[rapx::invariant(InBound(ptr, u32, 1))]
#[rapx::invariant(Init(ptr, u32, 1))]
#[rapx::invariant(Alive(ptr, 'a))]
pub struct Cursor<'a> {
    ptr: *const u32,
    _marker: PhantomData<&'a u32>,
}

#[rapx::requires(Align(ptr, u32))]
#[rapx::requires(Allocated(ptr, u32, 1))]
#[rapx::requires(InBound(ptr, u32, 1))]
#[rapx::requires(Init(ptr, u32, 1))]
#[rapx::requires(Alive(ptr, 'b))]
unsafe fn as_ref<'b>(ptr: *const u32) -> &'b u32 {
    unsafe { &*ptr }
}

impl<'x> Cursor<'x> {
    /// UNSOUND: the invariant says that the value is live for `'a`, which is
    /// `'x` in this impl, not `'static`.
    #[rapx::verify]
    pub fn unsound_get_static(&self) -> &'static u32 {
        unsafe { as_ref(self.ptr) }
    }
}
