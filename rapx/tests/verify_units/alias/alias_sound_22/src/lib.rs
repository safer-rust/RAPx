#![feature(register_tool)]
#![register_tool(rapx)]

use std::ptr::NonNull;

// SOUND: the returned reference keeps the input lifetime. Both the ordinary
// Ptr2Ref obligations and its Alias hazard must be proved.
#[rapx::verify]
pub fn reborrow_nonnull(input: &u32) -> &u32 {
    let ptr = NonNull::from(input);
    unsafe { ptr.as_ref() }
}
