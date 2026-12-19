#![feature(register_tool)]
#![register_tool(rapx)]
#![deny(unsafe_op_in_unsafe_fn)]

/// UNSOUND: this borrows twice from the same `&mut` in `s`. The VM does not know
/// where that one points.
#[rapx::verify]
pub fn unsound_reborrow_twice<'a>(
    s: &'a mut [&'a mut u32; 4],
    i: usize,
) -> (&'a mut u32, &'a mut u32) {
    assert!(i < 4);
    let p = s.as_mut_ptr();
    unsafe { (&mut **p.add(i), &mut **p.add(i)) }
}
