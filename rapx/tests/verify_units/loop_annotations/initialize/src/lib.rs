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
pub fn initialize_iter_mut_assign<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(_i <= N, Init(buf, u32, _i))]
    for (_i, slot) in buf.iter_mut().enumerate() {
        *slot = MaybeUninit::new(42);
    }
    unsafe { require_initialized(buf) };
}

#[rapx::verify]
pub fn initialize_iter_mut_write_then_use<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(_i <= N, Init(buf, u32, _i))]
    for (_i, slot) in buf.iter_mut().enumerate() {
        slot.write(42);
    }
    unsafe { require_initialized(buf) };
}

#[rapx::verify]
pub fn initialize_two_buffers<const N: usize>(
    buf: &mut [MaybeUninit<u32>; N],
    other: &mut [MaybeUninit<u32>; N],
) {
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i), Init(other, u32, i))]
    for (i, slot) in buf.iter_mut().enumerate() {
        slot.write(42);
        other[i].write(43);
    }
    unsafe { require_initialized(buf) };
    unsafe { require_initialized(other) };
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

#[rapx::verify]
pub fn initialize_custom_iterator_then_use<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(_i <= N, Init(buf, u32, _i))]
    for (_i, slot) in Forward(buf.iter_mut()).enumerate() {
        slot.write(42);
    }
    unsafe { require_initialized(buf) };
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

#[rapx::verify]
pub fn initialize_branch_iterator_then_use<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(_i <= N, Init(buf, u32, _i))]
    for (_i, slot) in ForwardBranch(buf.iter_mut()).enumerate() {
        slot.write(42);
    }
    unsafe { require_initialized(buf) };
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

#[rapx::verify]
pub fn initialize_guarded_iterator_then_use<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(_i <= N, Init(buf, u32, _i))]
    for (_i, slot) in (Guarded {
        enabled: true,
        iter: buf.iter_mut(),
    })
    .enumerate()
    {
        slot.write(42);
    }
    unsafe { require_initialized(buf) };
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

#[rapx::verify]
pub fn initialize_nested_iterator_then_use<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(_i <= N, Init(buf, u32, _i))]
    for (_i, slot) in Outer(Guarded {
        enabled: true,
        iter: buf.iter_mut(),
    })
    .enumerate()
    {
        slot.write(42);
    }
    unsafe { require_initialized(buf) };
}

macro_rules! wrapper_layer {
    ($name:ident, $inner:ident) => {
        struct $name<'a>($inner<'a>);

        impl<'a> Iterator for $name<'a> {
            type Item = &'a mut MaybeUninit<u32>;

            fn next(&mut self) -> Option<Self::Item> {
                self.0.next()
            }
        }
    };
}

wrapper_layer!(Layer2, Forward);
wrapper_layer!(Layer3, Layer2);
wrapper_layer!(Layer4, Layer3);
wrapper_layer!(Layer5, Layer4);
wrapper_layer!(Layer6, Layer5);
wrapper_layer!(Layer7, Layer6);
wrapper_layer!(Layer8, Layer7);
wrapper_layer!(Layer9, Layer8);
wrapper_layer!(Layer10, Layer9);
wrapper_layer!(Layer11, Layer10);
wrapper_layer!(Layer12, Layer11);
wrapper_layer!(Layer13, Layer12);

#[rapx::verify]
pub fn initialize_nested_wrappers_then_use<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    let iter = Layer13(Layer12(Layer11(Layer10(Layer9(Layer8(Layer7(Layer6(
        Layer5(Layer4(Layer3(Layer2(Forward(buf.iter_mut()))))),
    ))))))));
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    for (i, slot) in iter.enumerate() {
        slot.write(42);
    }
    unsafe { require_initialized(buf) };
}

type Slots<'a> = std::slice::IterMut<'a, MaybeUninit<u32>>;

#[inline(never)]
fn next_leaf<'a>(iter: &mut Slots<'a>) -> Option<&'a mut MaybeUninit<u32>> {
    iter.next()
}

macro_rules! forward_call {
    ($name:ident, $inner:ident) => {
        #[inline(never)]
        fn $name<'a>(iter: &mut Slots<'a>) -> Option<&'a mut MaybeUninit<u32>> {
            $inner(iter)
        }
    };
}

forward_call!(next_1, next_leaf);
forward_call!(next_2, next_1);
forward_call!(next_3, next_2);
forward_call!(next_4, next_3);
forward_call!(next_5, next_4);
forward_call!(next_6, next_5);
forward_call!(next_7, next_6);
forward_call!(next_8, next_7);
forward_call!(next_9, next_8);
forward_call!(next_10, next_9);
forward_call!(next_11, next_10);
forward_call!(next_12, next_11);
forward_call!(next_13, next_12);

// A whole reborrow must not repeat the enclosing field projection.
struct Reborrow<'a>(Slots<'a>);

impl<'a> Iterator for Reborrow<'a> {
    type Item = &'a mut MaybeUninit<u32>;

    fn next(&mut self) -> Option<Self::Item> {
        next_1(&mut self.0)
    }
}

#[rapx::verify]
pub fn initialize_reborrow_then_use<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    for (i, slot) in Reborrow(buf.iter_mut()).enumerate() {
        slot.write(42);
    }
    unsafe { require_initialized(buf) };
}

struct DeepCalls<'a>(Slots<'a>);

impl<'a> Iterator for DeepCalls<'a> {
    type Item = &'a mut MaybeUninit<u32>;

    fn next(&mut self) -> Option<Self::Item> {
        next_13(&mut self.0)
    }
}

#[rapx::verify]
pub fn initialize_deep_calls_then_use<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    for (i, slot) in DeepCalls(buf.iter_mut()).enumerate() {
        slot.write(42);
    }
    unsafe { require_initialized(buf) };
}
