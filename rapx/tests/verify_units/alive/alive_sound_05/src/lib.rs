#![feature(register_tool)]
#![register_tool(rapx)]

// The returned reference points into `s`, which outlives the call.
#[rapx::verify]
pub fn sound_ref_to_param(s: &mut [u32; 4]) -> &mut u32 {
    let p: *mut u32 = s.as_mut_ptr();
    unsafe { &mut *p }
}

// On the empty branch the returned reference is a promoted constant. It was
// not made from a pointer here, so it is live by its type.
#[rapx::verify]
pub fn sound_ref_to_constant(s: &[u32]) -> &u32 {
    if s.is_empty() {
        &0
    } else {
        unsafe { &*s.as_ptr() }
    }
}

// The reference to `local` is only used inside the function.
#[rapx::verify]
pub fn sound_local_ref_not_returned(s: &mut [u32; 4]) -> u32 {
    let mut local = *s;
    let p: *mut u32 = local.as_mut_ptr();
    let r = unsafe { &mut *p };
    *r += 1;
    *r
}
