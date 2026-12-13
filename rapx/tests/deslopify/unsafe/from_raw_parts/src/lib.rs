#![allow(dead_code)]
use std::slice;
pub fn shared(x: &u32) -> &[u32] {
    unsafe { slice::from_raw_parts(x, 1) }
}
pub fn mutable(x: &mut u32) -> &mut [u32] {
    unsafe { slice::from_raw_parts_mut(x, 1usize) }
}
pub unsafe fn raw<'a>(x: *const u32) -> &'a [u32] {
    unsafe { slice::from_raw_parts(x, 1) }
}
pub fn empty(x: &u32) -> &[u32] {
    unsafe { slice::from_raw_parts(x, 0) }
}
pub fn cast(x: &u32) -> &[u32] {
    unsafe { slice::from_raw_parts(x as *const u32, 1) }
}
pub fn effectful_len<'a>(x: &'a u32, calls: &mut u32) -> &'a [u32] {
    unsafe {
        slice::from_raw_parts(x, {
            *calls += 1;
            1
        })
    }
}
#[test]
fn single_element_slices_share_storage() {
    let x = 7;
    assert_eq!(shared(&x), slice::from_ref(&x));
    assert_eq!(shared(&x).as_ptr(), slice::from_ref(&x).as_ptr());
    let mut value = 7;
    mutable(&mut value)[0] = 9;
    assert_eq!(value, 9);
    let mut other = 7;
    slice::from_mut(&mut other)[0] = 9;
    assert_eq!(value, other);
}
