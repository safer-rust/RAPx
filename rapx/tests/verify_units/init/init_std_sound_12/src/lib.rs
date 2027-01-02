#![feature(register_tool)]
#![register_tool(rapx)]
#![deny(unsafe_op_in_unsafe_fn)]

use std::mem::{self, ManuallyDrop, MaybeUninit};
use std::{ptr, slice};

// SOUND: every value is in one element again.
#[rapx::verify]
pub fn sound_swap_through_read_value<T>(s: &mut [T]) {
    if s.len() < 2 {
        return;
    }
    let p = s.as_mut_ptr();
    unsafe {
        let first = ptr::read(p);
        ptr::copy(p.add(1), p, 1);
        ptr::write(p.add(1), first);
    }
}

// SOUND: the last element gets the value that the shift overwrote.
#[rapx::verify]
pub fn sound_shift_and_restore_first<T>(s: &mut [T]) {
    if s.len() < 2 {
        return;
    }
    let p = s.as_mut_ptr();
    unsafe {
        let first = ptr::read(p);
        ptr::copy(p.add(1), p, s.len() - 1);
        ptr::write(p.add(s.len() - 1), first);
    }
}

// SOUND: only the caller owns the old value.
#[rapx::verify]
pub fn sound_replace_and_return_old<T>(s: &mut [T], new: T) -> Option<T> {
    if s.is_empty() {
        return Some(new);
    }
    Some(unsafe { ptr::replace(s.as_mut_ptr(), new) })
}

// SOUND: the copy is not dropped.
#[rapx::verify]
pub fn sound_forget_read_value<T>(s: &mut [T]) {
    if s.is_empty() {
        return;
    }
    mem::forget(unsafe { ptr::read(s.as_ptr()) });
}

// SOUND: a `MaybeUninit` does not drop its content.
#[rapx::verify]
pub fn sound_unused_buffer_copy<T>(s: &mut [T]) {
    if s.is_empty() {
        return;
    }
    let mut buffer = MaybeUninit::<T>::uninit();
    unsafe { ptr::copy_nonoverlapping(s.as_ptr(), buffer.as_mut_ptr(), 1) }
}

struct WriteBack<T> {
    source: *mut T,
    value: ManuallyDrop<T>,
}

impl<T> Drop for WriteBack<T> {
    fn drop(&mut self) {
        unsafe { ptr::copy_nonoverlapping(&*self.value, self.source, 1) }
    }
}

// SOUND: `guard` does not drop the value, also when `f` panics.
#[rapx::verify]
pub fn sound_guard_writes_value_back<T>(s: &mut [T], f: fn()) {
    if s.is_empty() {
        return;
    }
    let source = s.as_mut_ptr();
    let value = ManuallyDrop::new(unsafe { ptr::read(source) });
    let _guard = WriteBack { source, value };
    f();
}

// SOUND: any number of places can hold a `Copy` value.
#[rapx::verify]
#[rapx::requires(Trait::<T>(Copy))]
pub unsafe fn sound_copy_with_copy_contract<T>(s: &mut [T]) {
    if s.len() < 2 {
        return;
    }
    let p = s.as_mut_ptr();
    unsafe { ptr::copy(p, p.add(1), 1) }
}

// SOUND: the caller accepts that `*src` is still there.
#[rapx::verify]
#[rapx::requires(ValidPtr::<T>(src, 1))]
#[rapx::requires(Align::<T>(src))]
#[rapx::requires(Init::<T>(src, 1))]
#[rapx::requires(Alias(src))]
pub unsafe fn sound_copy_with_alias_contract<T>(s: &mut [T], src: *const T) {
    if s.is_empty() {
        return;
    }
    unsafe { ptr::copy_nonoverlapping(src, s.as_mut_ptr(), 1) }
}

// SOUND: `Iter` is not `Copy`, but it only reads and has nothing to drop.
#[rapx::verify]
pub fn sound_copy_shared_iterators<'a>(s: &mut [slice::Iter<'a, u8>]) {
    if s.len() < 2 {
        return;
    }
    let p = s.as_mut_ptr();
    unsafe { ptr::copy(p, p.add(1), 1) }
}
