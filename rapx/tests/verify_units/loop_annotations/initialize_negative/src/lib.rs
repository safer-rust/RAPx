#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

use std::mem::MaybeUninit;

#[rapx::verify]
pub fn skip_first<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    for (i, slot) in buf.iter_mut().enumerate() {
        if i != 0 {
            slot.write(42);
        }
    }
}

#[rapx::verify]
pub fn write_other<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    let mut other = [MaybeUninit::<u32>::uninit(); N];
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    for (i, _slot) in buf.iter_mut().enumerate() {
        other[i].write(42);
    }
}

#[rapx::verify]
pub fn write_other_ptr<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    let mut other = [MaybeUninit::<u32>::uninit(); N];
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    for (i, _slot) in buf.iter_mut().enumerate() {
        unsafe { other[i].as_mut_ptr().write(42) };
    }
}

#[inline(never)]
fn write_one(ptr: *mut u32) {
    unsafe { ptr.write(42) };
}

#[rapx::verify]
pub fn write_other_wrapper<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    let mut other = [MaybeUninit::<u32>::uninit(); N];
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    for (i, _slot) in buf.iter_mut().enumerate() {
        write_one(other[i].as_mut_ptr());
    }
}

#[inline(never)]
fn write_and_clear(ptr: *mut u32, first: *mut MaybeUninit<u32>, clear: bool) {
    unsafe {
        ptr.write(42);
        if clear {
            first.write(MaybeUninit::uninit());
        }
    }
}

#[rapx::verify]
pub fn clear_earlier_slot<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    let first = buf.as_mut_ptr();
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    for (i, slot) in buf.iter_mut().enumerate() {
        write_and_clear(slot.as_mut_ptr(), first, i != 0);
    }
}

#[inline(never)]
fn write_and_corrupt_prefix(ptr: *mut u32, clear: bool) {
    unsafe {
        ptr.write(42);
        if clear {
            ptr.sub(1)
                .cast::<MaybeUninit<u32>>()
                .write(MaybeUninit::uninit());
        }
    }
}

#[rapx::verify]
pub fn corrupt_prefix<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    for (i, slot) in buf.iter_mut().enumerate() {
        write_and_corrupt_prefix(slot.as_mut_ptr(), i != 0);
    }
}

#[inline(never)]
fn write_then_uninit(ptr: *mut u32) {
    unsafe {
        ptr.write(42);
        ptr.cast::<MaybeUninit<u32>>().write(MaybeUninit::uninit());
    }
}

#[rapx::verify]
pub fn overwrite_with_uninit<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    for (i, slot) in buf.iter_mut().enumerate() {
        write_then_uninit(slot.as_mut_ptr());
    }
}

struct SkipOne<'a>(std::slice::IterMut<'a, MaybeUninit<u32>>);

impl<'a> Iterator for SkipOne<'a> {
    type Item = &'a mut MaybeUninit<u32>;

    fn next(&mut self) -> Option<Self::Item> {
        self.0.next()?;
        self.0.next()
    }
}

#[rapx::verify]
pub fn custom_iterator_skips_slots<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    for (i, slot) in SkipOne(buf.iter_mut()).enumerate() {
        slot.write(42);
    }
}

struct Disabled<'a> {
    enabled: bool,
    iter: std::slice::IterMut<'a, MaybeUninit<u32>>,
}

impl<'a> Iterator for Disabled<'a> {
    type Item = &'a mut MaybeUninit<u32>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.enabled { self.iter.next() } else { None }
    }
}

#[rapx::verify]
pub fn custom_iterator_stops_early<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(_i <= N, Init(buf, u32, _i))]
    for (_i, slot) in (Disabled {
        enabled: false,
        iter: buf.iter_mut(),
    })
    .enumerate()
    {
        slot.write(42);
    }
}

struct Flip<'a> {
    enabled: bool,
    iter: std::slice::IterMut<'a, MaybeUninit<u32>>,
}

impl<'a> Iterator for Flip<'a> {
    type Item = &'a mut MaybeUninit<u32>;

    fn next(&mut self) -> Option<Self::Item> {
        self.enabled = !self.enabled;
        if self.enabled { self.iter.next() } else { None }
    }
}

#[rapx::verify]
pub fn custom_iterator_changes_config<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(_i <= N, Init(buf, u32, _i))]
    for (_i, slot) in (Flip {
        enabled: false,
        iter: buf.iter_mut(),
    })
    .enumerate()
    {
        slot.write(42);
    }
}
