#![feature(register_tool)]
#![register_tool(rapx)]
#![deny(unsafe_op_in_unsafe_fn)]

use std::slice::from_raw_parts_mut;

/// SOUND: `<[T]>::split_first_chunk_mut`. The second slice starts where the
/// first one ends, and `None` has no references.
#[rapx::verify]
pub fn sound_split_first_chunk_mut<T, const N: usize>(
    s: &mut [T],
) -> Option<(&mut [T; N], &mut [T])> {
    if s.len() < N {
        return None;
    }
    let (p, len) = (s.as_mut_ptr(), s.len());
    unsafe {
        Some((
            &mut *p.cast::<[T; N]>(),
            from_raw_parts_mut(p.add(N), len - N),
        ))
    }
}

pub struct Pair<'a> {
    pub left: &'a mut u32,
    pub right: &'a mut u32,
}

/// SOUND: the fields point to different elements.
#[rapx::verify]
pub fn sound_pair(s: &mut [u32; 4]) -> Pair<'_> {
    let p = s.as_mut_ptr();
    unsafe {
        Pair {
            left: &mut *p,
            right: &mut *p.add(1),
        }
    }
}

/// SOUND: a `Result` is either `Ok` or `Err`, so it holds one reference.
#[rapx::verify]
pub fn sound_either_variant(s: &mut [u32; 4], ok: bool) -> Result<&mut u32, &mut u32> {
    let p = s.as_mut_ptr();
    unsafe { if ok { Ok(&mut *p) } else { Err(&mut *p) } }
}

/// SOUND: only one of the options is `Some`.
#[rapx::verify]
pub fn sound_one_of_two_options(s: &mut [u32; 4], first: bool) -> [Option<&mut u32>; 2] {
    let p = s.as_mut_ptr();
    let reference = Some(unsafe { &mut *p });
    if first {
        [reference, None]
    } else {
        [None, reference]
    }
}

/// SOUND: the borrow checker keeps `a` and `b` apart, although the VM does not
/// know where they point.
#[rapx::verify]
pub fn sound_received_references<'a>(
    s: &[u32; 4],
    a: Option<&'a mut u32>,
    b: &mut Vec<&'a mut u32>,
) -> (Option<&'a mut u32>, Option<&'a mut u32>) {
    assert!(unsafe { *s.as_ptr() } != 0);
    (a, b.pop())
}

/// SOUND: `&mut **a` borrows through received references only, so the borrow
/// checker keeps the results apart.
#[rapx::verify]
pub fn sound_reborrow_through_references<'a>(
    s: &[u32; 4],
    a: &'a mut &'a mut u32,
    b: &'a mut &'a mut u32,
) -> (&'a mut u32, &'a mut u32) {
    assert!(unsafe { *s.as_ptr() } != 0);
    (&mut **a, &mut **b)
}
