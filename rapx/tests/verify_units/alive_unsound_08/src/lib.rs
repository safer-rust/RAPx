#![feature(register_tool)]
#![register_tool(rapx)]

// The returned reference points to `local`, which dies when the function
// returns.
#[rapx::verify]
pub fn unsound_ref_to_local(s: &mut [u32; 4]) -> &mut u32 {
    let mut local = *s;
    let p: *mut u32 = local.as_mut_ptr();
    unsafe { &mut *p }
}

// The same with a shared reference.
#[rapx::verify]
pub fn unsound_shared_ref_to_local(s: &[u32; 4]) -> &u32 {
    let local = *s;
    let p: *const u32 = local.as_ptr();
    unsafe { &*p }
}

// The same with the reference returned in a tuple.
#[rapx::verify]
pub fn unsound_ref_to_local_in_tuple(s: &mut [u32; 4]) -> (&mut u32, usize) {
    let mut local = *s;
    let p: *mut u32 = local.as_mut_ptr();
    (unsafe { &mut *p }, 0)
}
