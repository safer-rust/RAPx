#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

use std::mem::MaybeUninit;

#[rapx::requires(Init(buf, u32, N))]
unsafe fn require_initialized<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    let _ = buf;
}

#[rapx::verify]
pub fn early_break_while_then_use<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    let mut i = 0;
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    #[rapx::loops::ensures(Init(buf, u32, N))]
    while i < N {
        if i == 1 {
            break;
        }
        buf[i].write(42);
        i += 1;
    }
    unsafe { require_initialized(buf) };
}

#[rapx::verify]
pub fn early_break_range<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    #[rapx::loops::ensures(Init(buf, u32, N))]
    for i in 0..N {
        if i == 1 {
            break;
        }
        buf[i].write(42);
    }
}

#[rapx::verify]
pub fn skip_range_manual<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    let mut range = 0..N;
    #[rapx::loops::invariant(range.start <= N, Init(buf, u32, range.start))]
    while let Some(i) = range.next() {
        if i != 0 {
            buf[i] = MaybeUninit::new(42);
        }
    }
}

#[rapx::verify]
pub fn early_break_range_manual<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    let mut range = 0..N;
    #[rapx::loops::invariant(range.start <= N, Init(buf, u32, range.start))]
    #[rapx::loops::ensures(Init(buf, u32, N))]
    while let Some(i) = range.next() {
        if i == 1 {
            break;
        }
        buf[i].write(42);
    }
}

#[rapx::verify]
pub fn shorten_range_manual<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    let mut range = 0..N;
    #[rapx::loops::invariant(range.start <= N, Init(buf, u32, range.start))]
    #[rapx::loops::ensures(Init(buf, u32, N))]
    while let Some(i) = range.next() {
        buf[i].write(42);
        range.end = 0;
    }
}

#[rapx::verify]
pub fn uninit_range_manual<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    let mut range = 0..N;
    #[rapx::loops::invariant(range.start <= N, Init(buf, u32, range.start))]
    while let Some(i) = range.next() {
        buf[i] = MaybeUninit::uninit();
    }
}

#[rapx::verify]
pub fn uninit_iter_mut_assign<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    for (i, slot) in buf.iter_mut().enumerate() {
        *slot = MaybeUninit::uninit();
    }
}

#[rapx::verify]
pub fn skip_iter_mut_assign_then_use<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    for (i, slot) in buf.iter_mut().enumerate() {
        if i != 0 {
            *slot = MaybeUninit::new(42);
        }
    }
    unsafe { require_initialized(buf) };
}

#[rapx::verify]
pub fn skip_iter_mut_write_then_use<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    for (i, slot) in buf.iter_mut().enumerate() {
        if i != 0 {
            slot.write(42);
        }
    }
    unsafe { require_initialized(buf) };
}

#[rapx::verify]
#[rapx::requires(Init(other, u32, N))]
pub fn clobber_other_iter_mut_assign<const N: usize>(
    buf: &mut [MaybeUninit<u32>; N],
    other: &mut [MaybeUninit<u32>; N],
) {
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    for (i, slot) in buf.iter_mut().enumerate() {
        *slot = MaybeUninit::new(42);
        other[i] = MaybeUninit::uninit();
    }
    unsafe { require_initialized(other) };
}

#[rapx::verify]
pub fn another_loop_tracks_the_written_buffer<const N: usize>(
    buf: &mut [MaybeUninit<u32>; N],
    other: &mut [MaybeUninit<u32>; N],
) {
    #[rapx::loops::invariant(i <= N, Init(other, u32, 0))]
    for (i, _slot) in other.iter_mut().enumerate() {}

    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    for (i, _slot) in buf.iter_mut().enumerate() {
        other[i].write(42);
    }
    unsafe { require_initialized(buf) };
}

#[rapx::verify]
pub fn two_buffers_skip_second_write<const N: usize>(
    buf: &mut [MaybeUninit<u32>; N],
    other: &mut [MaybeUninit<u32>; N],
) {
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i), Init(other, u32, i))]
    for (i, slot) in buf.iter_mut().enumerate() {
        slot.write(42);
        if i != 0 {
            other[i].write(43);
        }
    }
    unsafe { require_initialized(other) };
}

#[rapx::verify]
pub fn unknown_iter_mut_assign_then_use<const N: usize>(
    buf: &mut [MaybeUninit<u32>; N],
    value: MaybeUninit<u32>,
) {
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    for (i, slot) in buf.iter_mut().enumerate() {
        *slot = value;
    }
    unsafe { require_initialized(buf) };
}

#[rapx::verify]
pub fn unknown_value_range_manual<const N: usize>(
    buf: &mut [MaybeUninit<u32>; N],
    value: MaybeUninit<u32>,
) {
    let mut range = 0..N;
    #[rapx::loops::invariant(range.start <= N, Init(buf, u32, range.start))]
    while let Some(i) = range.next() {
        buf[i] = value;
    }
}

#[rapx::verify]
pub fn skip_while<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    let mut i = 0;
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    while i < N {
        if i != 0 {
            buf[i].write(42);
        }
        i += 1;
    }
}

#[rapx::verify]
pub fn write_other_while<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    let mut other = [MaybeUninit::<u32>::uninit(); N];
    let mut i = 0;
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    while i < N {
        other[i].write(42);
        i += 1;
    }
}

#[rapx::verify]
pub fn first_only_while<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    let mut first = true;
    let mut i = 0;
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    while i < N {
        if first {
            buf[i].write(42);
        }
        first = false;
        i += 1;
    }
}

#[rapx::verify]
pub fn memory_gate_while<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    let mut gate = [0u8; N];
    let mut i = 0;
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    while i < N {
        if i == 0 || gate[i - 1] == 0 {
            buf[i].write(42);
        }
        gate[i] = 1;
        i += 1;
    }
}

#[rapx::verify]
pub fn skip_range<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    for i in 0..N {
        if i != 0 {
            buf[i].write(42);
        }
    }
}

#[rapx::verify]
pub fn first_only_range<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    let mut first = true;
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    for i in 0..N {
        if first {
            buf[i].write(42);
        }
        first = false;
    }
}

#[rapx::verify]
pub fn memory_gate_range<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    let mut gate = [0u8; N];
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    for i in 0..N {
        if i == 0 || gate[i - 1] == 0 {
            buf[i].write(42);
        }
        gate[i] = 1;
    }
}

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

#[rapx::verify]
pub fn custom_iterator_skips_slots_then_use<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    for (i, slot) in SkipOne(buf.iter_mut()).enumerate() {
        slot.write(42);
    }
    unsafe { require_initialized(buf) };
}

type SkipSlots<'a> = std::slice::IterMut<'a, MaybeUninit<u32>>;

#[inline(never)]
fn forwarded_slot<'a>(iter: &mut SkipSlots<'a>) -> Option<&'a mut MaybeUninit<u32>> {
    iter.next()
}

#[inline(never)]
fn forwarded_slot_again<'a>(iter: &mut SkipSlots<'a>) -> Option<&'a mut MaybeUninit<u32>> {
    forwarded_slot(iter)
}

struct SkipForwarded<'a>(SkipSlots<'a>);

impl<'a> Iterator for SkipForwarded<'a> {
    type Item = &'a mut MaybeUninit<u32>;

    fn next(&mut self) -> Option<Self::Item> {
        self.0.next()?;
        forwarded_slot_again(&mut self.0)
    }
}

#[rapx::verify]
pub fn custom_iterator_skips_forwarded_slot<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(i <= N, Init(buf, u32, i))]
    for (i, slot) in SkipForwarded(buf.iter_mut()).enumerate() {
        slot.write(42);
    }
    unsafe { require_initialized(buf) };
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

#[rapx::verify]
pub fn custom_iterator_stops_early_then_use<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    #[rapx::loops::invariant(_i <= N, Init(buf, u32, _i))]
    for (_i, slot) in (Disabled {
        enabled: false,
        iter: buf.iter_mut(),
    })
    .enumerate()
    {
        slot.write(42);
    }
    unsafe { require_initialized(buf) };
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
