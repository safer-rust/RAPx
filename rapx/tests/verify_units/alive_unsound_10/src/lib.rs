#![feature(register_tool)]
#![register_tool(rapx)]

// The VM does not know which reference the index selects, so it must not take
// the result for a reference that the function received.
#[rapx::verify]
pub fn unsound_selected_ref(r: &u32, i: usize) -> &u32 {
    let local = *r;
    let p: *const u32 = &local;
    [r, unsafe { &*p }][i]
}

// The function may read back the reference that it stored.
#[rapx::verify]
pub fn unsound_stored_ref<'a>(s: &mut [&'a u32], i: usize, j: usize) -> &'a u32 {
    assert!(i < s.len() && j < s.len());
    let local = 1;
    let p: *const u32 = &local;
    unsafe {
        *s.get_unchecked_mut(i) = &*p;
        *s.get_unchecked(j)
    }
}
