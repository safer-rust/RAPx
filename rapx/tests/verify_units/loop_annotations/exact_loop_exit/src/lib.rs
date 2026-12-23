#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

use std::mem::MaybeUninit;

#[rapx::requires(ValidNum(_value <= _limit))]
unsafe fn require_at_most(_value: usize, _limit: usize) {}

#[rapx::verify]
pub fn exact_loop_exit(rounds: usize) {
    let mut i = 0;
    #[rapx::loops::invariant(i <= rounds)]
    #[rapx::loops::ensures(i >= rounds)]
    while i < rounds {
        i += 1;
    }
    unsafe { require_at_most(rounds, i) };
}

#[rapx::verify]
pub fn unproved_loop_exit(rounds: usize) {
    let mut i = 0;
    #[rapx::loops::invariant(i <= rounds)]
    #[rapx::loops::ensures(i < rounds)]
    while i < rounds {
        i += 1;
    }
    unsafe { require_at_most(rounds, i) };
}

#[inline(never)]
fn count_to(rounds: usize) -> usize {
    let mut i = 0;
    #[rapx::loops::invariant(i <= rounds)]
    while i < rounds {
        i += 1;
    }
    i
}

#[inline(never)]
fn nested_count(rounds: usize) -> usize {
    count_to(rounds)
}

#[rapx::verify]
pub fn callee_loop_exit(rounds: usize) {
    let first = nested_count(1);
    let second = nested_count(rounds);
    unsafe {
        require_at_most(first, 1);
        require_at_most(rounds, second);
    }
}

#[inline(never)]
#[rapx::requires(Init(_buf, u32, 4))]
unsafe fn require_initialized(_buf: &[MaybeUninit<u32>; 4]) {}

#[inline(never)]
fn fill_buffer(buf: &mut [MaybeUninit<u32>; 4]) -> usize {
    let mut i = 0;
    #[rapx::loops::invariant(i <= 4, Init(buf, u32, i))]
    while i < 4 {
        buf[i] = MaybeUninit::new(42);
        i += 1;
    }
    i
}

#[rapx::verify]
pub fn callee_loop_initializes_buffer(buf: &mut [MaybeUninit<u32>; 4]) {
    let count = fill_buffer(buf);
    unsafe {
        require_at_most(4, count);
        require_initialized(buf);
    }
}

#[rapx::verify]
pub fn range_runtime_bound(count: core::num::NonZeroUsize) {
    let chunks = count.get();
    #[rapx::loops::invariant(i <= chunks)]
    for i in 0..chunks {
        core::hint::black_box(i);
    }
}

#[rapx::verify]
pub fn range_bound_changes(mut chunks: usize) {
    #[rapx::loops::invariant(i <= chunks)]
    for i in 0..chunks {
        chunks = 0;
        core::hint::black_box(i);
    }
    core::hint::black_box(chunks);
}

#[rapx::requires(ValidNum(_chunks * 8 <= _bytes))]
unsafe fn require_chunk_extent(_chunks: usize, _bytes: usize) {}

#[rapx::verify]
pub fn nonzero_preserves_chunk_count(bytes: usize) {
    let chunks = bytes / 8;
    match core::num::NonZeroUsize::new(chunks) {
        Some(count) => unsafe {
            require_equal(count.get(), chunks);
            require_chunk_extent(count.get(), bytes);
        },
        None => unsafe { require_equal(chunks, 0) },
    }
}

#[inline(never)]
fn exchange_chunk(a: &mut u8, b: &mut u8) {
    let before_a = *a;
    let before_b = *b;
    *a = before_b;
    *b = before_a;
}

#[inline(never)]
fn overwrite_chunk(a: &mut u8, b: &mut u8) {
    *a = *b;
    *b = *a;
}

#[rapx::verify]
#[rapx::requires(NonOverlap(x, y, u8, chunks))]
pub unsafe fn copied_chunks(x: *mut u8, y: *mut u8, chunks: usize) {
    #[rapx::loops::invariant(i <= chunks)]
    #[rapx::loops::invariant(mem(x, 0..i) == mem(y, 0..i)@loop_entry)]
    #[rapx::loops::invariant(mem(y, 0..chunks) == mem(y, 0..chunks)@loop_entry)]
    for i in 0..chunks {
        unsafe { *x.add(i) = *y.add(i) };
    }
}

#[rapx::verify]
#[rapx::requires(NonOverlap(x, y, u8, chunks))]
pub unsafe fn false_entry(x: *mut u8, y: *mut u8, chunks: usize) {
    #[rapx::loops::invariant(i <= chunks)]
    #[rapx::loops::invariant(mem(x, 0..chunks) == mem(y, 0..chunks)@loop_entry)]
    for i in 0..chunks {
        unsafe { *x.add(i) = *y.add(i) };
    }
}

#[rapx::verify]
#[rapx::requires(NonOverlap(x, y, u8, chunks))]
pub unsafe fn exchanged_chunks(x: *mut u8, y: *mut u8, chunks: usize) {
    #[rapx::loops::invariant(i <= chunks)]
    #[rapx::loops::invariant(mem(x, 0..i) == mem(y, 0..i)@loop_entry)]
    #[rapx::loops::invariant(mem(y, 0..i) == mem(x, 0..i)@loop_entry)]
    #[rapx::loops::invariant(mem(x, i..chunks) == mem(x, i..chunks)@loop_entry)]
    #[rapx::loops::invariant(mem(y, i..chunks) == mem(y, i..chunks)@loop_entry)]
    for i in 0..chunks {
        unsafe { exchange_chunk(&mut *x.add(i), &mut *y.add(i)) };
    }
}

#[rapx::verify]
#[rapx::requires(NonOverlap(x, y, u8, chunks))]
pub unsafe fn incomplete_exchange(x: *mut u8, y: *mut u8, chunks: usize) {
    #[rapx::loops::invariant(i <= chunks)]
    #[rapx::loops::invariant(mem(x, 0..i) == mem(y, 0..i)@loop_entry)]
    #[rapx::loops::invariant(mem(y, 0..i) == mem(x, 0..i)@loop_entry)]
    #[rapx::loops::invariant(mem(x, i..chunks) == mem(x, i..chunks)@loop_entry)]
    for i in 0..chunks {
        unsafe { exchange_chunk(&mut *x.add(i), &mut *y.add(i)) };
    }
}

#[rapx::verify]
#[rapx::requires(NonOverlap(x, y, u8, chunks))]
pub unsafe fn overwritten_chunks(x: *mut u8, y: *mut u8, chunks: usize) {
    #[rapx::loops::invariant(i <= chunks)]
    #[rapx::loops::invariant(mem(x, 0..i) == mem(y, 0..i)@loop_entry)]
    #[rapx::loops::invariant(mem(y, 0..i) == mem(x, 0..i)@loop_entry)]
    #[rapx::loops::invariant(mem(x, i..chunks) == mem(x, i..chunks)@loop_entry)]
    #[rapx::loops::invariant(mem(y, i..chunks) == mem(y, i..chunks)@loop_entry)]
    for i in 0..chunks {
        unsafe { overwrite_chunk(&mut *x.add(i), &mut *y.add(i)) };
    }
}

#[rapx::verify]
#[rapx::requires(ValidNum(chunks <= 16))]
pub unsafe fn potentially_overlapping_chunks(x: *mut u8, y: *mut u8, chunks: usize) {
    #[rapx::loops::invariant(i <= chunks)]
    #[rapx::loops::invariant(mem(x, 0..i) == mem(y, 0..i)@loop_entry)]
    #[rapx::loops::invariant(mem(y, 0..i) == mem(x, 0..i)@loop_entry)]
    #[rapx::loops::invariant(mem(x, i..chunks) == mem(x, i..chunks)@loop_entry)]
    #[rapx::loops::invariant(mem(y, i..chunks) == mem(y, i..chunks)@loop_entry)]
    for i in 0..chunks {
        unsafe { exchange_chunk(&mut *x.add(i), &mut *y.add(i)) };
    }
}

#[inline(never)]
#[rapx::requires(NonOverlap(x, y, u8, chunks))]
unsafe fn contextual_exchange(x: *mut u8, y: *mut u8, chunks: usize) {
    #[rapx::loops::invariant(i <= chunks)]
    #[rapx::loops::invariant(mem(x, 0..i) == mem(y, 0..i)@loop_entry)]
    #[rapx::loops::invariant(mem(y, 0..i) == mem(x, 0..i)@loop_entry)]
    #[rapx::loops::invariant(mem(x, i..chunks) == mem(x, i..chunks)@loop_entry)]
    #[rapx::loops::invariant(mem(y, i..chunks) == mem(y, i..chunks)@loop_entry)]
    for i in 0..chunks {
        unsafe { exchange_chunk(&mut *x.add(i), &mut *y.add(i)) };
    }
}

#[rapx::requires(Init(_x, u8, _count))]
unsafe fn require_initialized_bytes(_x: &[u8], _count: usize) {}

#[rapx::verify]
pub fn caller_exchanges_bytes(x: &mut [u8], y: &mut [u8]) {
    let count = x.len();
    if count != y.len() {
        return;
    }
    let args = (x.as_mut_ptr(), y.as_mut_ptr(), count);
    unsafe {
        contextual_exchange(args.0, args.1, args.2);
        require_initialized_bytes(x, count);
        require_initialized_bytes(y, count);
    }
}

#[inline(never)]
#[rapx::requires(NonOverlap(x, y, u8, count))]
#[rapx::requires(ValidNum(count > 0))]
unsafe fn exchange_prefix_and_last(x: *mut u8, y: *mut u8, count: usize, overwrite: bool) {
    let tail = count % 2;
    let prefix = count - tail;
    unsafe {
        contextual_exchange(x, y, prefix);
        if overwrite {
            *x = 0;
        }
        if tail != 0 {
            exchange_chunk(&mut *x.add(prefix), &mut *y.add(prefix));
        }
    }
}

#[rapx::verify]
pub fn caller_exchanges_prefix_and_last(x: &mut [u8], y: &mut [u8]) {
    let count = x.len();
    if count == 0 || count != y.len() {
        return;
    }
    unsafe {
        exchange_prefix_and_last(x.as_mut_ptr(), y.as_mut_ptr(), count, false);
        require_initialized_bytes(x, count);
        require_initialized_bytes(y, count);
    }
}

#[rapx::verify]
pub fn caller_overwrites_between_exchanges(x: &mut [u8], y: &mut [u8]) {
    let count = x.len();
    if count < 2 || count != y.len() {
        return;
    }
    unsafe {
        exchange_prefix_and_last(x.as_mut_ptr(), y.as_mut_ptr(), count, true);
        require_initialized_bytes(x, count);
        require_initialized_bytes(y, count);
    }
}

#[rapx::verify]
pub fn distinct_loop_exits(rounds: usize, choose: u8) {
    let mut i = 0;
    #[rapx::loops::invariant(i <= rounds)]
    #[rapx::loops::ensures(i == rounds)]
    while i < rounds {
        if choose == 1 {
            i = 0;
            #[rapx::loops::exit(i == 0)]
            break;
        }
        if choose == 2 {
            i = 1;
            #[rapx::loops::exit(i == 1)]
            break;
        }
        if choose == 3 {
            #[rapx::loops::exit()]
            break;
        }
        i += 1;
    }
    unsafe { require_at_most(i, rounds) };
}

#[rapx::verify]
pub fn incorrect_break_exit(rounds: usize, stop: bool) {
    let mut i = 0;
    #[rapx::loops::invariant(i <= rounds)]
    #[rapx::loops::ensures(i == rounds)]
    while i < rounds {
        if stop {
            i = 0;
            #[rapx::loops::exit(i == 1)]
            break;
        }
        i += 1;
    }
    unsafe { require_at_most(i, rounds) };
}

#[rapx::verify]
pub fn use_distinct_loop_exits(choose: u8) {
    let mut i = 0;
    #[rapx::loops::invariant(i <= 4)]
    #[rapx::loops::ensures(i == 4)]
    while i < 4 {
        if choose == 1 {
            i = 1;
            #[rapx::loops::exit(i == 1)]
            break;
        }
        if choose == 2 {
            i = 2;
            #[rapx::loops::exit(i == 2)]
            break;
        }
        i += 1;
    }
    unsafe { require_at_most(i, 4) };
}

#[rapx::verify]
pub fn iterator_break_or_exhaustion(limit: usize, stop: bool) {
    let mut value = 0;
    #[rapx::loops::invariant(value == 0)]
    #[rapx::loops::ensures(value == 0)]
    for _ in 0..limit {
        if stop {
            value = 1;
            #[rapx::loops::exit(value == 1)]
            break;
        }
    }
    unsafe { require_at_most(value, 1) };
}

#[rapx::requires(ValidNum(_value < _limit))]
unsafe fn require_before(_value: usize, _limit: usize) {}

#[rapx::requires(ValidNum(_value == _limit))]
unsafe fn require_equal(_value: usize, _limit: usize) {}

#[rapx::verify]
pub fn break_returns_option(limit: usize, stop: bool) {
    let mut index = 0;
    let found = {
        #[rapx::loops::invariant(index <= limit)]
        loop {
            if index >= limit {
                #[rapx::loops::exit(index == limit)]
                break None;
            }
            if stop {
                #[rapx::loops::exit(index < limit)]
                break Some(index);
            }
            index += 1;
        }
    };
    if let Some(found) = found {
        unsafe { require_before(found, limit) };
    } else {
        unsafe { require_equal(index, limit) };
    }
}

#[rapx::verify]
pub fn break_returns_scalar(limit: usize, stop: bool) {
    let mut index = 0;
    let result = {
        #[rapx::loops::invariant(index <= limit)]
        loop {
            if index >= limit {
                #[rapx::loops::exit(index == limit)]
                break index;
            }
            if stop {
                #[rapx::loops::exit(index < limit)]
                break index;
            }
            index += 1;
        }
    };
    unsafe { require_at_most(result, limit) };
}
