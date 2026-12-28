#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

use std::mem::MaybeUninit;

#[rapx::verify]
pub fn initialize<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    // Each iteration initializes one slot.
    #[rapx::loops::invariant(_i <= N, Init(buf, u32, _i))]
    for (_i, slot) in buf.iter_mut().enumerate() {
        slot.write(42);
    }
}

#[rapx::verify]
pub fn initialize_while<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    let mut i = 0;
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    while i < N {
        buf[i].write(42);
        i += 1;
    }
}

#[rapx::verify]
pub fn initialize_range<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    for i in 0..N {
        buf[i].write(42);
    }
}

#[rapx::requires(Init(buf, u32, N))]
unsafe fn require_initialized<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    let _ = buf;
}

#[rapx::verify]
pub fn initialize_while_then_use<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    let mut i = 0;
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    #[rapx::loops::ensures(Init(buf, u32, N))]
    while i < N {
        buf[i].write(42);
        i += 1;
    }
    unsafe { require_initialized(buf) };
}

#[rapx::verify]
pub fn initialize_range_then_use<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    #[rapx::loops::ensures(Init(buf, u32, N))]
    for i in 0..N {
        buf[i].write(42);
    }
    unsafe { require_initialized(buf) };
}

#[rapx::verify]
pub fn initialize_range_then_use_auto<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    for i in 0..N {
        buf[i].write(42);
    }
    unsafe { require_initialized(buf) };
}

#[rapx::verify]
pub fn initialize_range_manual<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    let mut range = 0..N;
    #[rapx::loops::invariant(range.start <= N, Init(buf, u32, range.start))]
    while let Some(i) = range.next() {
        buf[i].write(42);
    }
    unsafe { require_initialized(buf) };
}

#[rapx::verify]
pub fn initialize_while_assign<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    let mut i = 0;
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    while i < N {
        buf[i] = MaybeUninit::new(42);
        i += 1;
    }
    unsafe { require_initialized(buf) };
}

#[rapx::verify]
pub fn initialize_range_manual_assign<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    let mut range = 0..N;
    #[rapx::loops::invariant(range.start <= N, Init(buf, u32, range.start))]
    while let Some(i) = range.next() {
        buf[i] = MaybeUninit::new(42);
    }
    unsafe { require_initialized(buf) };
}

#[rapx::verify]
pub fn initialize_ptr_write<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(_i <= N, Init(buf, u32, _i))]
    for (_i, slot) in buf.iter_mut().enumerate() {
        unsafe { slot.as_mut_ptr().write(42) };
    }
}

#[inline(never)]
fn write_one(ptr: *mut u32) {
    unsafe { ptr.write(42) };
}

#[rapx::verify]
pub fn initialize_ptr_wrapper<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(_i <= N, Init(buf, u32, _i))]
    for (_i, slot) in buf.iter_mut().enumerate() {
        write_one(slot.as_mut_ptr());
    }
}

struct Forward<'a>(std::slice::IterMut<'a, MaybeUninit<u32>>);

impl<'a> Iterator for Forward<'a> {
    type Item = &'a mut MaybeUninit<u32>;

    fn next(&mut self) -> Option<Self::Item> {
        self.0.next()
    }
}

#[rapx::verify]
pub fn initialize_custom_iterator<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(_i <= N, Init(buf, u32, _i))]
    for (_i, slot) in Forward(buf.iter_mut()).enumerate() {
        slot.write(42);
    }
}

struct ForwardBranch<'a>(std::slice::IterMut<'a, MaybeUninit<u32>>);

impl<'a> Iterator for ForwardBranch<'a> {
    type Item = &'a mut MaybeUninit<u32>;

    fn next(&mut self) -> Option<Self::Item> {
        let next = self.0.next();
        if next.is_none() {
            return None;
        }
        next
    }
}

#[rapx::verify]
pub fn initialize_branch_iterator<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(_i <= N, Init(buf, u32, _i))]
    for (_i, slot) in ForwardBranch(buf.iter_mut()).enumerate() {
        slot.write(42);
    }
}

struct Guarded<'a> {
    enabled: bool,
    iter: std::slice::IterMut<'a, MaybeUninit<u32>>,
}

impl<'a> Iterator for Guarded<'a> {
    type Item = &'a mut MaybeUninit<u32>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.enabled { self.iter.next() } else { None }
    }
}

#[rapx::verify]
pub fn initialize_guarded_iterator<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(_i <= N, Init(buf, u32, _i))]
    for (_i, slot) in (Guarded {
        enabled: true,
        iter: buf.iter_mut(),
    })
    .enumerate()
    {
        slot.write(42);
    }
}

struct Outer<'a>(Guarded<'a>);

impl<'a> Iterator for Outer<'a> {
    type Item = &'a mut MaybeUninit<u32>;

    fn next(&mut self) -> Option<Self::Item> {
        self.0.next()
    }
}

#[rapx::verify]
pub fn initialize_nested_iterator<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(_i <= N, Init(buf, u32, _i))]
    for (_i, slot) in Outer(Guarded {
        enabled: true,
        iter: buf.iter_mut(),
    })
    .enumerate()
    {
        slot.write(42);
    }
}
