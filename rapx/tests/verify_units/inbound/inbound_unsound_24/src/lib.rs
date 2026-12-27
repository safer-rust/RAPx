#![feature(register_tool)]
#![register_tool(rapx)]

use std::mem::offset_of;

#[repr(C)]
pub struct Pair {
    a: u32,
    b: u32,
}

#[repr(C)]
pub struct PairOf<T> {
    a: T,
    b: T,
}

// UNSOUND: `x` points at a valid `u32`, but `sub(1)` goes before it.
#[rapx::verify]
pub fn unsound_sub_from_reference(x: &u32) -> *const u32 {
    unsafe { (x as *const u32).sub(1) }
}

// UNSOUND: `byte_sub` of a field offset goes before the start of `p`.
#[rapx::verify]
pub fn unsound_byte_sub_offset_of(p: &Pair) -> *const Pair {
    unsafe { (p as *const Pair).byte_sub(offset_of!(Pair, b)) }
}

// UNSOUND: `a` is the first field, so `sub(1)` goes before the start of `p`.
// The offset of a field is not known for a generic struct.
#[rapx::verify]
pub fn unsound_generic_field_sub<T>(p: &PairOf<T>) -> *const T {
    let a = unsafe { (p as *const PairOf<T>).byte_add(offset_of!(PairOf<T>, a)) }.cast::<T>();
    unsafe { a.sub(1) }
}

// UNSOUND: `offset(-2)` from `b` goes before the start of `p`.
#[rapx::verify]
pub fn unsound_field_offset_before_start(p: &Pair) -> *const u32 {
    let b = unsafe { (p as *const Pair).byte_add(offset_of!(Pair, b)) }.cast::<u32>();
    unsafe { b.offset(-2) }
}

// SOUND: `b` walks forward by at most one element, to the end of its field.
#[rapx::verify]
pub fn sound_field_add_up_to_one(p: &Pair, n: usize) -> *const u32 {
    let b = unsafe { (p as *const Pair).byte_add(offset_of!(Pair, b)) }.cast::<u32>();
    if n > 1 {
        return b;
    }
    unsafe { b.add(n) }
}

// SOUND: `sub(1)` from `b` leaves the field but reaches the start of `p`.
#[rapx::verify]
pub fn sound_field_sub_to_first(p: &Pair) -> *const u32 {
    let b = unsafe { (p as *const Pair).byte_add(offset_of!(Pair, b)) }.cast::<u32>();
    unsafe { b.sub(1) }
}

// SOUND: `add(2)` from `a` leaves the field but reaches the end of `p`.
#[rapx::verify]
pub fn sound_field_add_to_end(p: &Pair) -> *const u32 {
    let a = unsafe { (p as *const Pair).byte_add(offset_of!(Pair, a)) }.cast::<u32>();
    unsafe { a.add(2) }
}
