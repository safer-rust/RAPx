#![feature(register_tool)]
#![register_tool(rapx)]

// The slices come from a parameter and a constant, so they are valid by their
// types.
#[rapx::verify]
pub fn sound_received_slices<'a>(
    s: &[u32; 4],
    v: (&'a [u32], &'a [u32]),
) -> (&'a [u32], &'a [u32]) {
    if unsafe { *s.as_ptr() } == 0 {
        (v.1, &[1, 2])
    } else {
        v
    }
}

// The reference was in the slice before the call, so it is valid too.
#[rapx::verify]
pub fn sound_received_element<'a>(s: &[&'a u32], i: usize) -> &'a u32 {
    assert!(i < s.len());
    unsafe { *s.get_unchecked(i) }
}

// Likewise an element of a `Vec`.
#[rapx::verify]
pub fn sound_received_vec_element<'a>(s: &[u32; 4], mut v: Vec<&'a u32>) -> &'a u32 {
    assert!(unsafe { *s.as_ptr() } == 0);
    v.pop().unwrap()
}
