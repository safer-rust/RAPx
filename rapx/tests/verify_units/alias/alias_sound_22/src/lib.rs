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

#[rapx::verify]
pub fn unrelated_return<'a>(input: &mut u32, other: &'a u32) -> &'a u32 {
    let mut ptr = NonNull::from(input);
    unsafe { *ptr.as_mut() = 1 };
    other
}

#[rapx::verify]
pub fn mutable_reborrow<'a: 'b, 'b>(input: &'a mut u32) -> &'b mut u32 {
    let mut ptr = NonNull::from(input);
    unsafe { ptr.as_mut() }
}
