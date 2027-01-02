#![feature(register_tool)]
#![register_tool(rapx)]
#![deny(unsafe_op_in_unsafe_fn)]

use std::mem::MaybeUninit;
use std::ptr;

// UNSOUND: `s[0]` and `s[1]` are the same value.
#[rapx::verify]
pub fn unsound_copy_over_another_element<T>(s: &mut [T]) {
    if s.len() < 2 {
        return;
    }
    let p = s.as_mut_ptr();
    unsafe { ptr::copy(p, p.add(1), 1) }
}

// UNSOUND: both slices own the values of `b`.
#[rapx::verify]
pub fn unsound_copy_over_another_slice<T>(a: &mut [T], b: &mut [T]) {
    assert!(a.len() == b.len());
    unsafe { ptr::copy_nonoverlapping(b.as_ptr(), a.as_mut_ptr(), a.len()) }
}

// UNSOUND: the value in `buffer` never gets back into `s[1]`.
#[rapx::verify]
pub fn unsound_swap_without_last_copy<T>(s: &mut [T]) {
    if s.len() < 2 {
        return;
    }
    let p = s.as_mut_ptr();
    let mut buffer = MaybeUninit::<T>::uninit();
    unsafe {
        ptr::copy_nonoverlapping(p, buffer.as_mut_ptr(), 1);
        ptr::copy_nonoverlapping(p.add(1), p, 1);
    }
}

// UNSOUND: the last two elements are the same value.
#[rapx::verify]
pub fn unsound_shift_without_restoring<T>(s: &mut [T]) {
    if s.len() < 2 {
        return;
    }
    let p = s.as_mut_ptr();
    unsafe { ptr::copy(p.add(1), p, s.len() - 1) }
}

// UNSOUND: both slices own the values of `b`.
#[rapx::verify]
pub fn unsound_move_elements_in_loop<T>(a: &mut [T], b: &mut [T]) {
    if a.len() != b.len() {
        return;
    }
    let (p, q) = (a.as_mut_ptr(), b.as_mut_ptr());
    for i in 0..a.len() {
        unsafe { ptr::write(p.add(i), ptr::read(q.add(i))) }
    }
}

// UNSOUND: `s[0]` is still there after its value was dropped.
#[rapx::verify]
pub fn unsound_drop_read_value<T>(s: &mut [T]) {
    if s.is_empty() {
        return;
    }
    let _value = unsafe { ptr::read(s.as_ptr()) };
}

// UNSOUND: dropping the box drops the value of `s[0]`.
#[rapx::verify]
pub fn unsound_drop_read_value_in_box<T>(s: &mut [T]) {
    if s.is_empty() {
        return;
    }
    let _value = Box::new(unsafe { ptr::read(s.as_ptr()) });
}

// UNSOUND: both `s[0]` and `out` own the value.
#[rapx::verify]
pub fn unsound_store_read_value_elsewhere<T>(s: &mut [T], out: &mut Option<T>) {
    if s.is_empty() {
        return;
    }
    *out = Some(unsafe { ptr::read(s.as_ptr()) });
}

// UNSOUND: if `f` panics, `value` and `s[0]` are both dropped.
#[rapx::verify]
pub fn unsound_call_before_write_back<T>(s: &mut [T], f: fn()) {
    if s.is_empty() {
        return;
    }
    let p = s.as_mut_ptr();
    unsafe {
        let value = ptr::read(p);
        f();
        ptr::write(p, value);
    }
}

// UNSOUND: two `&mut` point to the same `u32`.
#[rapx::verify]
pub fn unsound_duplicate_mutable_references(s: &mut [&mut u32]) {
    if s.len() < 2 {
        return;
    }
    let p = s.as_mut_ptr();
    unsafe { ptr::copy(p, p.add(1), 1) }
}

// UNSOUND: a `Clone` type can own memory.
#[rapx::verify]
#[rapx::requires(Trait::<T>(Clone))]
pub unsafe fn unsound_copy_with_clone_contract<T>(s: &mut [T]) {
    if s.len() < 2 {
        return;
    }
    let p = s.as_mut_ptr();
    unsafe { ptr::copy(p, p.add(1), 1) }
}
