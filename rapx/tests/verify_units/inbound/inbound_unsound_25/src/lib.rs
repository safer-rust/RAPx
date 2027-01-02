#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code, unused_variables)]

// Like `core::slice::rotate::ptr_rotate`, which rotates `[mid - left, mid + right)`.
// The negative count covers the elements before `mid`.
#[rapx::requires(NonNull(mid), kind = "precond")]
#[rapx::requires(Align::<T>(mid), kind = "precond")]
#[rapx::requires(ValidPtr::<T>(mid, right), kind = "precond")]
#[rapx::requires(InBound::<T>(mid, -left), kind = "precond")]
unsafe fn ptr_rotate<T>(left: usize, mid: *mut T, right: usize) {}

// UNSOUND: `left` is one more than `mid`, so the rotated range starts one
// element before the slice.
#[rapx::verify]
pub fn unsound_left_past_start<T>(s: &mut [T], mid: usize) {
    assert!(mid <= s.len());
    let k = s.len() - mid;
    let p = s.as_mut_ptr();
    unsafe { ptr_rotate(mid + 1, p.add(mid), k) }
}

// SOUND: the body of `<[T]>::rotate_left`. The rotated range is the slice.
#[rapx::verify]
pub fn sound_rotate_left<T>(s: &mut [T], mid: usize) {
    assert!(mid <= s.len());
    let k = s.len() - mid;
    let p = s.as_mut_ptr();
    unsafe { ptr_rotate(mid, p.add(mid), k) }
}
