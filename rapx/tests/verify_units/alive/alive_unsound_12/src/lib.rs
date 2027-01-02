#![feature(register_tool)]
#![register_tool(rapx)]

use std::marker::PhantomData;

#[rapx::invariant(Align::<u32>(ptr))]
#[rapx::invariant(Allocated::<u32>(ptr, 1))]
#[rapx::invariant(InBound::<u32>(ptr, 1))]
#[rapx::invariant(Init::<u32>(ptr, 1))]
#[rapx::invariant(Alive::<'a>(ptr))]
pub struct Cursor<'a> {
    ptr: *const u32,
    _marker: PhantomData<&'a u32>,
}

#[rapx::requires(Align::<u32>(ptr))]
#[rapx::requires(Allocated::<u32>(ptr, 1))]
#[rapx::requires(InBound::<u32>(ptr, 1))]
#[rapx::requires(Init::<u32>(ptr, 1))]
#[rapx::requires(Alive::<'b>(ptr))]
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
