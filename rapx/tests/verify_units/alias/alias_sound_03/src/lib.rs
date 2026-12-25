#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

// SOUND: ownership is transferred to `Box::from_raw`, and the original pointer is not reused.
#[rapx::verify]
pub fn sound_box_from_raw_consumes_pointer(value: Box<u32>) -> u32 {
    let raw = Box::into_raw(value);
    let boxed = unsafe { Box::from_raw(raw) };
    *boxed
}

/// # Safety
/// Each pointer must come from a separate, still unclaimed Box::into_raw
/// transfer. The caller relinquishes both ownership rights to this function.
#[rapx::verify]
#[rapx::requires(NonNull(p))]
#[rapx::requires(Align(p, T))]
#[rapx::requires(Allocated(p, T))]
#[rapx::requires(Typed(p, T))]
#[rapx::requires(Owning(p))]
#[rapx::requires(NonNull(q))]
#[rapx::requires(Align(q, T))]
#[rapx::requires(Allocated(q, T))]
#[rapx::requires(Typed(q, T))]
#[rapx::requires(Owning(q))]
pub unsafe fn take_pair<T>(p: *mut T, q: *mut T) -> (Box<T>, Box<T>) {
    unsafe { (Box::from_raw(p), Box::from_raw(q)) }
}
