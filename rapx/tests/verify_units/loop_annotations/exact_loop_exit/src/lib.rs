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
#[rapx::requires(Init::<u32>(_buf, 4))]
unsafe fn require_initialized(_buf: &[MaybeUninit<u32>; 4]) {}

#[inline(never)]
fn fill_buffer(buf: &mut [MaybeUninit<u32>; 4]) -> usize {
    let mut i = 0;
    #[rapx::loops::invariant(i <= 4, Init::<u32>(buf, i))]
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
#[rapx::requires(NonOverlap::<u8>(x, y, chunks))]
pub unsafe fn copied_chunks(x: *mut u8, y: *mut u8, chunks: usize) {
    #[rapx::loops::invariant(i <= chunks)]
    #[rapx::loops::invariant(mem(x, 0..i) == mem(y, 0..i)@loop_entry)]
    #[rapx::loops::invariant(mem(y, 0..chunks) == mem(y, 0..chunks)@loop_entry)]
    for i in 0..chunks {
        unsafe { *x.add(i) = *y.add(i) };
    }
}

#[rapx::verify]
#[rapx::requires(NonOverlap::<u8>(x, y, chunks))]
pub unsafe fn false_entry(x: *mut u8, y: *mut u8, chunks: usize) {
    #[rapx::loops::invariant(i <= chunks)]
    #[rapx::loops::invariant(mem(x, 0..chunks) == mem(y, 0..chunks)@loop_entry)]
    for i in 0..chunks {
        unsafe { *x.add(i) = *y.add(i) };
    }
}

#[rapx::verify]
#[rapx::requires(NonOverlap::<u8>(x, y, chunks))]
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
#[rapx::requires(NonOverlap::<u8>(x, y, chunks))]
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
#[rapx::requires(NonOverlap::<u8>(x, y, chunks))]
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
#[rapx::requires(NonOverlap::<u8>(x, y, chunks))]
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

#[rapx::requires(Init::<u8>(_x, _count))]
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
#[rapx::requires(NonOverlap::<u8>(x, y, count))]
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

#[inline(never)]
fn tail_count(rounds: usize) {
    let mut i = 0;
    #[rapx::loops::invariant(i <= rounds)]
    while i < rounds {
        i += 1;
    }
}

#[inline(never)]
fn tail_count_statement(rounds: usize) {
    let mut i = 0;
    #[rapx::loops::invariant(i <= rounds)]
    while i < rounds {
        i += 1;
    };
}

#[rapx::verify]
pub fn callee_tail_count(rounds: usize) {
    tail_count(rounds);
    tail_count_statement(rounds);
    unsafe { require_at_most(0, rounds) };
}

#[inline(never)]
fn tail_count_early_return(rounds: usize, stop: bool) {
    let mut i = 0;
    #[rapx::loops::invariant(i <= rounds)]
    while i < rounds {
        if stop {
            return;
        }
        i += 1;
    }
}

#[rapx::verify]
pub fn callee_early_return(rounds: usize, stop: bool) {
    tail_count_early_return(rounds, stop);
    unsafe { require_at_most(0, rounds) };
}

#[inline(never)]
fn swap_prefixes<T>(a: &mut [T], b: &mut [T], n: usize) {
    let (a, _) = a.split_at_mut(n);
    let (b, _) = b.split_at_mut(n);
    let mut i = 0;
    #[rapx::loops::invariant(i <= n)]
    while i < n {
        std::mem::swap(&mut a[i], &mut b[n - 1 - i]);
        i += 1;
    }
}

#[rapx::verify]
pub fn permute_prefixes(a: &mut [u32], b: &mut [u32], n: usize) {
    swap_prefixes(a, b, n);
    unsafe { require_at_most(0, n) };
}

#[inline(never)]
fn swap_and_store(a: &mut [u32], b: &mut [u32], n: usize, extra: &mut usize) {
    let mut i = 0;
    #[rapx::loops::invariant(i <= n)]
    while i < n {
        std::mem::swap(&mut a[i], &mut b[i]);
        *extra = i;
        i += 1;
    }
}

#[rapx::verify]
pub fn permutation_extra_store(a: &mut [u32], b: &mut [u32], n: usize, extra: &mut usize) {
    swap_and_store(a, b, n, extra);
    unsafe { require_at_most(0, n) };
}

#[rapx::verify]
pub fn permutation_invalidates_values(a: &mut [u32], b: &mut [u32], n: usize) {
    a[0] = 0;
    b[0] = 1;
    swap_prefixes(a, b, n);
    unsafe { require_at_most(a[0] as usize, 0) };
}

#[rapx::verify]
pub fn cursor_after_backedge(rounds: usize) {
    let mut read = 1;
    let mut write = 1;
    while read < rounds {
        if read != write {
            unsafe { require_at_most(write, read) };
        }
        if read > 1 {
            write += 1;
        }
        read += 1;
    }
}

#[rapx::verify]
pub fn enclosed_loop_exit(rounds: usize) {
    let mut i = 0;
    {
        #[rapx::loops::invariant(rounds <= usize::MAX)]
        #[rapx::loops::invariant(i <= rounds)]
        #[rapx::loops::ensures(i >= rounds)]
        while i < rounds {
            i += 1;
        }
    }
    unsafe { require_at_most(rounds, i) };
}

#[rapx::verify]
pub fn compact_by<T, F: FnMut(&mut T, &mut T) -> bool>(items: &mut [T], mut equal: F) -> (&mut [T], &mut [T]) {
    let end = items.len();
    if end <= 1 {
        return (items, &mut []);
    }
    let base = items.as_mut_ptr();
    let mut read = 1;
    let mut write = 1;
    unsafe {
        #[rapx::loops::invariant(write >= 1)]
        #[rapx::loops::invariant(write <= read)]
        #[rapx::loops::invariant(read <= end)]
        while read < end {
            let from = base.add(read);
            let last = base.add(write - 1);
            if !equal(&mut *from, &mut *last) {
                if read != write {
                    let to = last.add(1);
                    std::mem::swap(&mut *from, &mut *to);
                }
                write += 1;
            }
            read += 1;
        }
    }
    items.split_at_mut(write)
}

#[rapx::verify]
pub fn cursor_with_element_store(items: &mut [usize]) {
    let end = items.len();
    let base = items.as_mut_ptr();
    let mut i = 0;
    #[rapx::loops::invariant(i <= end)]
    while i < end {
        unsafe { *base.add(i) = i };
        i += 1;
    }
}

#[rapx::verify]
pub fn nested_scalar_bounds(n: usize) {
    let mut end = 0;
    #[rapx::loops::invariant(end <= n)]
    while end < n {
        end += 1;
    }
    let mut row = 0;
    #[rapx::loops::invariant(row <= end)]
    #[rapx::loops::invariant(end == n)]
    while row < end {
        let mut col = row;
        #[rapx::loops::invariant(col <= n)]
        while col < n {
            col += 1;
        }
        row += 1;
    }
}

#[rapx::verify]
pub fn nested_scalar_changed(n: usize) {
    let mut row = 0;
    #[rapx::loops::invariant(row <= n)]
    while row < n {
        let mut col = 0;
        #[rapx::loops::invariant(col <= n)]
        while col < n {
            row = n;
            col += 1;
        }
        // An inner iteration can invalidate the outer guard.
        row += 1;
    }
}

#[inline(never)]
fn split_cursors(left: usize, right: usize) -> usize {
    let mut i = 0;
    #[rapx::loops::invariant(i <= left)]
    #[rapx::loops::invariant(left + right <= usize::MAX)]
    while i < left {
        i += 1;
    }
    let mut j = 0;
    #[rapx::loops::invariant(j <= right)]
    #[rapx::loops::invariant(i == left)]
    while j < right {
        j += 1;
    }
    i + j
}

#[inline(never)]
fn pass_split(a: usize, b: usize) -> usize {
    split_cursors(a, b)
}

#[rapx::verify]
pub fn split_at_checked_sum(len: usize, mid: usize) {
    if mid > len { return; }
    let n = pass_split(mid, len - mid);
    unsafe { require_at_most(n, len) };
}

#[rapx::verify]
pub fn split_at_unknown_sum(len: usize, mid: usize, alternate: bool) {
    if mid > len { return; }
    let count = if alternate { len } else { len - mid };
    let n = pass_split(mid, count);
    unsafe { require_at_most(n, len) };
}

#[rapx::verify]
pub fn split_at_distinct_sites(len: usize, mid: usize, checked: bool) {
    if mid > len { return; }
    let n = if checked {
        pass_split(mid, len - mid)
    } else {
        pass_split(mid, len)
    };
    unsafe { require_at_most(n, len) };
}

#[inline(never)]
fn advance_between(low: i32, start: i32, end: i32) -> usize {
    let mut pos = start;
    #[rapx::loops::invariant(low <= pos)]
    #[rapx::loops::invariant(pos <= end)]
    while pos < end {
        pos += 1;
    }
    (pos != end) as usize
}

#[rapx::verify]
pub fn ordered_arguments(low: i32, start: i32, end: i32) {
    if low > start || start > end {
        return;
    }
    let n = advance_between(low, start, end);
    unsafe { require_at_most(n, 0) };
}

#[rapx::verify]
pub fn unordered_arguments(low: i32, start: i32, end: i32) {
    if start > end {
        return;
    }
    let n = advance_between(low, start, end);
    unsafe { require_at_most(n, 0) };
}

#[inline(never)]
fn countdown(mut n: u32) -> usize {
    #[rapx::loops::invariant(n <= 17)]
    while n > 0 {
        n -= 1;
    }
    n as usize
}

#[rapx::verify]
pub fn bounded_count(n: u32) {
    if n > 17 {
        return;
    }
    let remaining = countdown(n);
    unsafe { require_at_most(remaining, 0) };
}

#[inline(never)]
fn growing_count(mut n: u32) -> usize {
    #[rapx::loops::invariant(n <= 17)]
    while n < 20 {
        n += 1;
    }
    n as usize
}

#[rapx::verify]
pub fn invalidated_bound(n: u32) {
    if n > 17 {
        return;
    }
    let end = growing_count(n);
    unsafe { require_at_most(end, 20) };
}

#[inline(never)]
fn cycle_prefixes(a: &mut [u32], b: &mut [u32], c: &mut [u32], n: usize) {
    let mut i = 0;
    #[rapx::loops::invariant(i <= n)]
    while i < n {
        std::mem::swap(&mut a[i], &mut b[i]);
        std::mem::swap(&mut b[i], &mut c[i]);
        i += 1;
    }
}

#[rapx::verify]
pub fn permute_three(a: &mut [u32], b: &mut [u32], c: &mut [u32], n: usize) {
    cycle_prefixes(a, b, c, n);
    unsafe { require_at_most(0, n) };
}

#[rapx::verify]
pub fn third_input_changes(a: &mut [u32], b: &mut [u32], c: &mut [u32], n: usize) {
    a[0] = 1;
    c[0] = 0;
    cycle_prefixes(a, b, c, n);
    unsafe { require_at_most(c[0] as usize, 0) };
}

#[rapx::verify]
pub fn visit_if<T, F: FnMut(&mut T) -> bool>(items: &mut [T], mut f: F, skip: usize) {
    let end = items.len();
    let base = items.as_mut_ptr();
    let mut i = 0;
    #[rapx::loops::invariant(i <= end)]
    while i < end {
        if i >= skip {
            unsafe {
                f(&mut *base.add(i));
            }
        }
        i += 1;
    }
}

#[rapx::verify]
pub fn swap_matching<T>(a: &mut [T], b: &mut [T]) {
    let n = a.len();
    if n > b.len() {
        return;
    }
    let pa = a.as_mut_ptr();
    let pb = b.as_mut_ptr();
    let mut i = 0;
    #[rapx::loops::invariant(i <= n)]
    while i < n {
        unsafe { std::mem::swap(&mut *pa.add(i), &mut *pb.add(i)) };
        i += 1;
    }
}

#[rapx::verify]
pub fn carried_pointer<T, F: FnMut(&mut T) -> bool>(items: &mut [T], mut f: F) {
    let n = items.len();
    let mut p = items.as_mut_ptr();
    let mut i = 0;
    #[rapx::loops::invariant(i <= n)]
    while i < n {
        unsafe {
            f(&mut *p);
            p = p.add(1);
        }
        i += 1;
    }
}

#[rapx::verify]
pub fn mixed_callback_origins<T, F: FnMut(&mut T, &mut T) -> bool>(
    items: &mut [T],
    mut extra: T,
    mut f: F,
) {
    let n = items.len();
    let base = items.as_mut_ptr();
    let mut i = 0;
    #[rapx::loops::invariant(i <= n)]
    while i < n {
        // Same reference type, but the second borrow has no slice origin.
        unsafe {
            f(&mut *base.add(i), &mut extra);
        }
        i += 1;
    }
}

#[inline(never)]
unsafe fn exchange_blocks<T>(mut p: *mut T, width: usize, mut remaining: usize) {
    #[rapx::loops::invariant(remaining >= width)]
    #[rapx::loops::invariant(width > 0)]
    loop {
        unsafe {
            std::ptr::swap_nonoverlapping(p.sub(width), p, width);
            p = p.sub(width);
        }
        remaining -= width;
        if remaining < width {
            return;
        }
    }
}

#[rapx::verify]
pub fn check_blocks(items: &mut [u32], width: usize) {
    if width == 0 || width > items.len() / 2 {
        return;
    }
    unsafe {
        let remaining = items.len() - width;
        exchange_blocks(items.as_mut_ptr().add(remaining), width, remaining);
        require_at_most(0, width);
    }
}

#[inline(never)]
unsafe fn exchange_overlap(mut p: *mut u32, width: usize, mut remaining: usize) {
    #[rapx::loops::invariant(remaining >= width)]
    #[rapx::loops::invariant(width > 0)]
    loop {
        unsafe {
            std::ptr::swap_nonoverlapping(p, p, width);
            p = p.sub(width);
        }
        remaining -= width;
        if remaining < width {
            return;
        }
    }
}

#[rapx::verify]
pub fn check_overlap(items: &mut [u32], width: usize) {
    if width == 0 || width > items.len() / 2 {
        return;
    }
    unsafe {
        let remaining = items.len() - width;
        exchange_overlap(items.as_mut_ptr().add(remaining), width, remaining);
        require_at_most(0, width);
    }
}

#[inline(never)]
unsafe fn exchange_expanding(mut p: *mut u32, width: usize, mut remaining: usize) {
    #[rapx::loops::invariant(remaining >= width)]
    #[rapx::loops::invariant(width > 0)]
    loop {
        unsafe {
            std::ptr::swap_nonoverlapping(p.sub(width), p, width);
            p = p.add(width);
        }
        remaining -= width;
        if remaining < width {
            return;
        }
    }
}

#[rapx::verify]
pub fn check_expanding(items: &mut [u32], width: usize) {
    if width == 0 || width > items.len() / 2 {
        return;
    }
    unsafe {
        let remaining = items.len() - width;
        exchange_expanding(items.as_mut_ptr().add(remaining), width, remaining);
        require_at_most(0, width);
    }
}

// The view uses two words per original element. Only the first call
// preserves boundaries of whole elements on every iteration.
#[rapx::verify]
pub fn check_whole_words(items: &mut [u64]) {
    if items.len() < 2 {
        return;
    }
    let n = items.len() - 1;
    unsafe {
        let p = items.as_mut_ptr().add(n).cast::<MaybeUninit<u32>>();
        exchange_blocks(p, 2, n * 2);
        require_at_most(0, n);
    }
}

#[rapx::verify]
pub fn check_partial_words(items: &mut [u64]) {
    if items.len() < 2 {
        return;
    }
    let n = items.len() - 1;
    unsafe {
        let p = items.as_mut_ptr().add(n).cast::<MaybeUninit<u32>>();
        exchange_blocks(p, 1, n * 2);
        require_at_most(0, n);
    }
}

#[inline(never)]
unsafe fn cycle_restore<T>(p: *mut T, n: usize) {
    let mut tmp = unsafe { p.read() };
    let mut i = 1;
    #[rapx::loops::invariant(i >= 1)]
    #[rapx::loops::invariant(i <= n)]
    while i < n {
        tmp = unsafe { p.add(i).replace(tmp) };
        i += 1;
    }
    unsafe { p.write(tmp) };
}

#[rapx::verify]
pub fn check_cycle_restore<T>(items: &mut [T]) {
    let n = items.len();
    if n < 2 {
        return;
    }
    unsafe {
        cycle_restore(items.as_mut_ptr(), n);
        require_at_most(1, n);
    }
}

#[inline(never)]
unsafe fn cycle_empty_replace<T>(p: *mut T, n: usize) {
    let mut tmp = unsafe { p.read() };
    let mut i = 1;
    #[rapx::loops::invariant(i >= 1)]
    #[rapx::loops::invariant(i <= n)]
    while i < n {
        tmp = unsafe { p.replace(tmp) };
        i += 1;
    }
    unsafe { p.write(tmp) };
}

#[rapx::verify]
pub fn check_cycle_empty_replace<T>(items: &mut [T]) {
    let n = items.len();
    if n < 2 {
        return;
    }
    unsafe {
        cycle_empty_replace(items.as_mut_ptr(), n);
        require_at_most(1, n);
    }
}

#[inline(never)]
unsafe fn cycle_wrong_slot<T>(p: *mut T, n: usize) {
    let mut tmp = unsafe { p.read() };
    let mut i = 1;
    #[rapx::loops::invariant(i >= 1)]
    #[rapx::loops::invariant(i <= n)]
    while i < n {
        tmp = unsafe { p.add(i).replace(tmp) };
        i += 1;
    }
    unsafe { p.add(1).write(tmp) };
}

#[rapx::verify]
pub fn check_cycle_wrong_slot<T>(items: &mut [T]) {
    let n = items.len();
    if n < 2 {
        return;
    }
    unsafe {
        cycle_wrong_slot(items.as_mut_ptr(), n);
        require_at_most(1, n);
    }
}

#[inline(never)]
unsafe fn cycle_unfilled<T>(p: *mut T, n: usize) {
    let mut tmp = unsafe { p.read() };
    let mut i = 1;
    #[rapx::loops::invariant(i >= 1)]
    #[rapx::loops::invariant(i <= n)]
    while i < n {
        tmp = unsafe { p.add(i).replace(tmp) };
        i += 1;
    }
    unsafe {
        if n > 2 {
            return;
        }
        p.write(tmp)
    };
}

#[rapx::verify]
pub fn check_cycle_unfilled<T>(items: &mut [T]) {
    let n = items.len();
    if n < 2 {
        return;
    }
    unsafe {
        cycle_unfilled(items.as_mut_ptr(), n);
        require_at_most(1, n);
    }
}

#[inline(never)]
#[rapx::requires(ValidPtr::<T>(p, n))]
#[rapx::requires(Align::<T>(p))]
#[rapx::requires(Init::<T>(p, n))]
unsafe fn cycle_nested<T>(p: *mut T, n: usize) {
    let mut start = 0;
    #[rapx::loops::invariant(start <= n)]
    while start < n {
        let mut tmp = unsafe { p.add(start).read() };
        let mut i = start + 1;
        #[rapx::loops::invariant(i > start)]
        #[rapx::loops::invariant(i <= n)]
        while i < n {
            tmp = unsafe { p.add(i).replace(tmp) };
            i += 1;
        }
        unsafe { p.add(start).write(tmp) };
        start += 1;
    }
}

#[rapx::verify]
pub fn check_cycle_nested<T>(items: &mut [T]) {
    let n = items.len();
    unsafe {
        cycle_nested(items.as_mut_ptr(), n);
        require_at_most(0, n);
    }
}

#[rapx::verify]
pub fn excluded_countdown(n: u32, other: u32) {
    if other > 12 || n > other {
        return;
    }
    let v = if n > 15 { countdown(n) } else { 0 };
    unsafe { require_at_most(v, 0) };
}

#[rapx::verify]
pub fn mixed_countdown(n: u32, other: u32, select: bool) {
    if other > 12 || n > other {
        return;
    }
    let k = if select { n } else { 16 };
    let v = if k > 15 { countdown(k - 15) + 1 } else { 0 };
    unsafe { require_at_most(v, 0) };
}

#[rapx::verify]
pub fn copy_whole_words(items: &mut [u64]) {
    if items.len() < 2 {
        return;
    }
    let p = items.as_mut_ptr().cast::<MaybeUninit<u32>>();
    unsafe {
        std::ptr::copy(p, p.add(2), 2);
        require_at_most(0, items.len());
    }
}

#[rapx::verify]
pub fn copy_partial_words(items: &mut [u64]) {
    if items.len() < 2 {
        return;
    }
    let p = items.as_mut_ptr().cast::<MaybeUninit<u32>>();
    unsafe {
        std::ptr::copy(p, p.add(2), 1);
        require_at_most(0, items.len());
    }
}

#[rapx::verify]
pub fn copy_shifted_words(items: &mut [u64]) {
    if items.len() < 2 {
        return;
    }
    let p = items.as_mut_ptr().cast::<MaybeUninit<u32>>();
    unsafe {
        std::ptr::copy(p, p.add(1), 2);
        require_at_most(0, items.len());
    }
}

#[rapx::verify]
pub fn copy_generic_words<T: Copy>(items: &mut [T]) {
    let stride = std::mem::size_of::<T>();
    if stride == 0 || stride % 4 != 0 || std::mem::align_of::<T>() < 4 || items.len() < 2 {
        return;
    }
    let words = stride / 4;
    unsafe {
        let second = items.as_mut_ptr().add(1).cast::<MaybeUninit<u32>>();
        std::ptr::copy(second, second.sub(words), words);
        require_at_most(0, items.len());
    }
}

#[rapx::verify]
pub fn copy_words_via_scratch(items: &mut [u64]) {
    if items.len() < 2 {
        return;
    }
    let mut buf = MaybeUninit::<[u32; 2]>::uninit();
    let temp = buf.as_mut_ptr().cast::<MaybeUninit<u32>>();
    let p = items.as_mut_ptr().cast::<MaybeUninit<u32>>();
    unsafe {
        std::ptr::copy_nonoverlapping(p, temp, 2);
        std::ptr::copy_nonoverlapping(temp, p.add(2), 2);
        require_at_most(0, items.len());
    }
}
