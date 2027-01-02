#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

use std::ptr;

/// `p` is null, or it points to an `i32`.
#[rapx::invariant::any(Null(p), (Align(p), ValidPtr(p), Typed(p), Owning(p)))]
pub struct Slot {
    p: *mut i32,
}

/// Both pointers are null, or both point to an `i32`.
#[rapx::invariant::any(
    (Null(a), Null(b)),
    (Align(a), ValidPtr(a), Typed(a), Owning(a), Align(b), ValidPtr(b), Typed(b), Owning(b))
)]
pub struct Pair {
    a: *mut i32,
    b: *mut i32,
}

#[rapx::invariant::any(Null(next), (Align(next), ValidPtr(next), Typed(next), Owning(next)))]
pub struct Node {
    value: i32,
    next: *mut Node,
}

#[rapx::invariant::any(Null(head), (Align(head), ValidPtr(head), Typed(head), Owning(head)))]
pub struct List {
    head: *mut Node,
}

impl Slot {
    // SOUND: `p` is read only when it is not null.
    #[rapx::verify]
    pub fn sound_read_field(&self) -> i32 {
        if self.p.is_null() { 0 } else { unsafe { *self.p } }
    }

    // SOUND: the invariant holds at the exit in both cases.
    #[rapx::verify]
    pub fn sound_keep_field(&mut self) {}
}

// SOUND: `s.p` is read only when it is not null.
#[rapx::verify]
pub fn sound_read_owned(s: Slot) -> i32 {
    if s.p.is_null() { 0 } else { unsafe { *s.p } }
}

// SOUND: `p` is read only when it is not null.
#[rapx::verify]
#[rapx::requires::any(Null(p), (Align(p), ValidPtr(p), Typed(p), Init::<i32>(p, 1)))]
pub unsafe fn sound_read_argument(p: *const i32) -> i32 {
    if p.is_null() { 0 } else { unsafe { *p } }
}

// SOUND: `p` is read only when `T` is not zero-sized.
#[rapx::verify]
#[rapx::requires::any(Size::<T>(0), (Align::<i32>(p), ValidPtr::<i32>(p, 1), Typed::<i32>(p), Init::<i32>(p, 1)))]
pub unsafe fn sound_read_unless_zero_sized<T>(p: *const i32) -> i32 {
    if size_of::<T>() == 0 { 0 } else { unsafe { *p } }
}

impl Pair {
    // SOUND: `b` is not null when `a` is not null.
    #[rapx::verify]
    pub fn sound_read_pair(&self) -> i32 {
        if self.a.is_null() { 0 } else { unsafe { *self.b } }
    }
}

impl List {
    // SOUND: both pointers are checked before the reads.
    #[rapx::verify]
    pub fn sound_read_second(&self) -> i32 {
        if self.head.is_null() {
            return 0;
        }
        unsafe {
            let next = (*self.head).next;
            if next.is_null() { 0 } else { (*next).value }
        }
    }
}

fn second(list: &List) -> *mut Node {
    if list.head.is_null() { ptr::null_mut() } else { unsafe { (*list.head).next } }
}

// SOUND: the pointer that the helper loads is checked before the read.
#[rapx::verify]
pub fn sound_read_second_from_helper(list: &List) -> i32 {
    let next = second(list);
    if next.is_null() { 0 } else { unsafe { (*next).value } }
}

/// The branches make this function too large to be part of its caller's paths,
/// so the VM runs it at the call.
#[rapx::requires(Align(node))]
#[rapx::requires(ValidPtr(node))]
#[rapx::requires(Typed(node))]
#[rapx::requires(Init::<Node>(node, 1))]
unsafe fn next_from_large_function(node: *const Node, k: i32) -> *mut Node {
    let _small = k == 0 || k == 1 || k == 2 || k == 3 || k == 4 || k == 5 || k == 6 || k == 7 || k == 8 ||
        k == 9 || k == 10 || k == 11 || k == 12 || k == 13 || k == 14 || k == 15 || k == 16 || k == 17 ||
        k == 18 || k == 19 || k == 20 || k == 21 || k == 22 || k == 23 || k == 24 || k == 25 || k == 26 ||
        k == 27 || k == 28 || k == 29 || k == 30 || k == 31 || k == 32 || k == 33 || k == 34 || k == 35;
    unsafe { (*node).next }
}

// SOUND: the result is checked before the read.
#[rapx::verify]
#[rapx::requires(Align(node))]
#[rapx::requires(ValidPtr(node))]
#[rapx::requires(Typed(node))]
#[rapx::requires(Init::<Node>(node, 1))]
pub unsafe fn sound_read_from_large_function(node: *const Node, k: i32) -> i32 {
    let next = unsafe { next_from_large_function(node, k) };
    if next.is_null() { 0 } else { unsafe { (*next).value } }
}

pub unsafe trait Find {
    #[rapx::ensures(any(Null(return), (Align(return), ValidPtr(return), Typed(return))))]
    fn find(&self) -> *const i32;
}

#[rapx::requires(NonNull(p))]
#[rapx::requires(Typed(p))]
unsafe fn needs_typed(p: *const i32) {}

// SOUND: the result is used only when it is not null.
#[rapx::verify]
pub fn sound_use_result<F: Find>(f: &F) {
    let p = f.find();
    if !p.is_null() {
        unsafe { needs_typed(p) }
    }
}
