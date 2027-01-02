#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

use std::mem;
use std::slice;

/// UNSOUND: `*mut u16` → `from_raw_parts_mut`, has NonNull/ValidPtr/Init/Alive/Owning
/// but *missing Alias* hazard contract.
#[rapx::verify]
#[rapx::requires(NonNull(ptr))]
#[rapx::requires(ValidPtr::<u8>(ptr, 2))]
#[rapx::requires(Init::<u8>(ptr, 2))]
#[rapx::requires(Alive::<'a>(ptr))]
#[rapx::requires(Owning(ptr))]
pub unsafe fn as_bytes_mut_ptr_missing_alias<'a>(ptr: *mut u16) -> &'a mut [u8] {
    unsafe { slice::from_raw_parts_mut(ptr.cast::<u8>(), mem::size_of::<u16>()) }
}
