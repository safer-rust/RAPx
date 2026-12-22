#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]
#![allow(dead_code, unused_assignments)]

use std::ptr::NonNull;

#[rapx::verify]
pub fn sound_copy_nonoverlapping_disjoint(data: &mut [u32; 4]) {
    let src = data.as_ptr();
    let dst = unsafe { data.as_mut_ptr().add(2) };
    unsafe {
        std::ptr::copy_nonoverlapping(src, dst, 2);
    }
}

#[rapx::verify]
pub fn sound_zero_copy_same_pointer() {
    let mut value = 1u32;
    let ptr = &mut value as *mut u32;
    unsafe { std::ptr::copy_nonoverlapping(ptr, ptr, 0) };
}

#[rapx::verify]
pub fn sound_symbolic_disjoint_copy(data: &mut [u32; 4], n: usize) {
    if n <= 2 {
        let src = data.as_ptr();
        let dst = unsafe { data.as_mut_ptr().add(2) };
        unsafe { std::ptr::copy_nonoverlapping(src, dst, n) };
    }
}

#[rapx::invariant(NonOverlap(first, second.unwrap_some(), u16, 1))]
pub struct PointerPair {
    first: *const u8,
    second: Option<NonNull<u8>>,
}

#[rapx::requires(NonOverlap(pair.first, pair.second.unwrap_some(), u16, bytes / 2))]
unsafe fn check_ranges(pair: &PointerPair, bytes: usize) {
    let _ = (pair, bytes);
}

#[rapx::verify]
pub fn sound_projected_ranges(data: &[u8; 4]) {
    let first = data.as_ptr();
    let second = Some(NonNull::from(&data[2]));
    unsafe { check_ranges(&PointerPair { first, second }, 2) };
}

#[rapx::verify]
pub fn overlapping_projected_ranges(data: &[u8; 4]) {
    let first = data.as_ptr();
    let second = Some(NonNull::from(&data[1]));
    unsafe { check_ranges(&PointerPair { first, second }, 2) };
}

impl PointerPair {
    #[rapx::verify]
    pub fn sound_forward_projected_ranges(&self) {
        unsafe { check_ranges(self, 2) };
    }

    #[rapx::verify]
    pub fn overlapping_replaced_range(&mut self) {
        if let Some(second) = self.second {
            self.first = second.as_ptr();
        }
        unsafe { check_ranges(self, 2) };
    }
}

#[rapx::verify]
#[rapx::requires(NonOverlap(first, second, u16, 1))]
pub unsafe fn sound_loop_ranges(
    first: *const u8,
    second: *const u8,
    mut rounds: usize,
) -> (*const u8, *const u8) {
    #[rapx::loops::invariant(NonOverlap(first, second, u16, 1))]
    while rounds > 0 {
        rounds -= 1;
    }
    (first, second)
}

#[rapx::verify]
#[rapx::requires(NonOverlap(first, second, u16, 1))]
pub unsafe fn overlapping_loop_ranges(
    first: *const u8,
    mut second: *const u8,
    mut rounds: usize,
) -> (*const u8, *const u8) {
    #[rapx::loops::invariant(NonOverlap(first, second, u16, 1))]
    while rounds > 0 {
        second = first;
        rounds -= 1;
    }
    (first, second)
}

struct Link {
    next: Option<*const Link>,
}

#[rapx::verify]
pub fn sound_loop_next_link(mut rounds: usize) {
    let tail = Link { next: None };
    let head = Link {
        next: Some(&raw const tail),
    };
    let current = Some(&head);
    #[rapx::loops::invariant(NonOverlap(
        current.unwrap_some(), current.unwrap_some().deref().next.unwrap_some(), Link, 1
    ))]
    while rounds > 0 {
        rounds -= 1;
    }
}

#[rapx::verify]
pub fn overlapping_loop_next_link(mut once: bool) {
    let mut head = Link { next: None };
    let current = &raw const head;
    head.next = Some(current);
    #[rapx::loops::invariant(NonOverlap(current, current.deref().next.unwrap_some(), Link, 1))]
    while once {
        once = false;
    }
}

#[rapx::verify]
pub fn overlapping_loop_rebound_next_link(mut once: bool) {
    let tail = Link { next: None };
    let mut head = Link {
        next: Some(&raw const tail),
    };
    let current = &raw const head;
    #[rapx::loops::invariant(NonOverlap(current, current.deref().next.unwrap_some(), Link, 1))]
    while once {
        head.next = Some(current);
        once = false;
    }
}

struct OwnedLink {
    next: Option<NonNull<OwnedLink>>,
}

#[rapx::verify]
pub fn sound_drop_two_nodes() {
    let second =
        unsafe { NonNull::new_unchecked(Box::into_raw(Box::new(OwnedLink { next: None }))) };
    let first = unsafe {
        NonNull::new_unchecked(Box::into_raw(Box::new(OwnedLink { next: Some(second) })))
    };
    let mut current = Some(first);
    #[rapx::loops::invariant(
        OwnedList(current, next),
        NonOverlap(current.unwrap_some(), current.unwrap_some().deref().next.unwrap_some(), OwnedLink, 1),
        Allocated(current.unwrap_some(), OwnedLink, 1),
        Owning(current.unwrap_some())
    )]
    while let Some(node) = current {
        unsafe {
            current = (*node.as_ptr()).next;
            drop(Box::from_raw(node.as_ptr()));
        }
    }
}

struct PayloadLink<T> {
    payload: T,
    next: Option<NonNull<PayloadLink<T>>>,
}

#[rapx::requires(OwnedList(_cursor, next))]
unsafe fn require_owned_list<T>(_cursor: Option<NonNull<PayloadLink<T>>>) {}

#[rapx::verify]
pub fn reject_detached_owned_list_head<T>(payload: T) -> T {
    let first = unsafe {
        NonNull::new_unchecked(Box::into_raw(Box::new(PayloadLink {
            payload,
            next: None,
        })))
    };
    let payload = {
        let node = unsafe { Box::from_raw(first.as_ptr()) };
        let PayloadLink { payload, .. } = *node;
        payload
    };
    // Checking the contract observes the old pointer value without reading its storage.
    unsafe { require_owned_list(Some(first)) };
    payload
}

#[rapx::verify]
pub fn overlapping_two_node_cycle(mut rounds: usize) {
    let mut first = Link { next: None };
    let second = Link {
        next: Some(&raw const first),
    };
    first.next = Some(&raw const second);
    let current = &raw const first;
    let chain = Some(current);
    #[rapx::loops::invariant(
        OwnedList(chain, next),
        NonOverlap(current, current.deref().next.unwrap_some().deref().next.unwrap_some(), Link, 1)
    )]
    while rounds > 0 {
        rounds -= 1;
    }
}
