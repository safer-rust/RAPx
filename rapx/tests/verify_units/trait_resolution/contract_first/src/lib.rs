#![feature(register_tool, slice_range)]
#![register_tool(rapx)]
#![allow(dead_code, unused_variables)]

#[rapx::requires(NonNull(p))]
unsafe fn require_ptr(p: *const u8) {}

#[rapx::requires(ValidNum(n == 7))]
unsafe fn require_seven(n: usize) {}

pub unsafe trait Source {
    #[rapx::ensures(NonNull(return))]
    fn ptr(&self) -> *const u8;

    #[rapx::ensures(ValidNum(return > 0))]
    fn number(&self) -> usize;

    #[rapx::ensures(NonNull(return) if ValidNum(n > 0))]
    fn guarded(&self, n: usize) -> *const u8;
}

struct Known;

unsafe impl Source for Known {
    fn ptr(&self) -> *const u8 {
        &1
    }
    fn number(&self) -> usize {
        7
    }
    fn guarded(&self, n: usize) -> *const u8 {
        if n > 0 { self.ptr() } else { std::ptr::null() }
    }
}

#[rapx::verify]
pub fn generic<S: Source>(s: &S) {
    unsafe { require_ptr(s.ptr()) }
}

#[rapx::verify]
pub fn dynamic(s: &dyn Source) {
    unsafe { require_ptr(s.ptr()) }
}

#[rapx::verify]
pub fn guarded<S: Source>(s: &S, n: usize) {
    if n > 0 {
        unsafe { require_ptr(s.guarded(n)) }
    }
}

#[rapx::verify]
pub fn missing_guard<S: Source>(s: &S, n: usize) {
    unsafe { require_ptr(s.guarded(n)) }
}

#[rapx::verify]
pub fn insufficient<S: Source>(s: &S) {
    unsafe { require_seven(s.number()) }
}

#[rapx::requires(ValidNum(n > 0))]
unsafe fn positive(n: usize) {}

#[rapx::verify]
pub fn numeric<S: Source>(s: &S) {
    unsafe { positive(s.number()) }
}

#[rapx::verify]
pub fn dynamic_fallback(s: &dyn Source) {
    unsafe { require_seven(s.number()) }
}

pub unsafe trait Change {
    #[rapx::ensures(NonNull(return))]
    fn change(&self, out: &mut usize) -> *const u8;
}

unsafe impl Change for Known {
    fn change(&self, out: &mut usize) -> *const u8 {
        *out = 0;
        self.ptr()
    }
}

#[rapx::verify]
pub fn mutable_input<S: Change>(s: &S) {
    let mut n = 7;
    let ptr = s.change(&mut n);
    unsafe {
        require_ptr(ptr);
        require_seven(n)
    }
}

pub unsafe trait NoImpl {
    #[rapx::ensures(NonNull(return))]
    fn source(&self) -> *const u8;
}

#[rapx::verify]
pub fn abstract_ptr<S: NoImpl>(s: &S) {
    unsafe { require_ptr(s.source()) }
}

#[rapx::verify]
pub fn with_array<S: Source, const N: usize>(s: &S, values: [u8; N]) {
    if !values.is_empty() {
        unsafe { require_ptr(s.ptr()) }
    }
}

#[rapx::verify]
pub fn array_fallback<S: Source, const N: usize>(s: &S, _values: [u8; N]) {
    unsafe { require_seven(s.number()) }
}

// Safe implementations can violate a functional promise without unsafe code.
pub trait Open {
    #[rapx::ensures(NonNull(return))]
    fn untrusted(&self) -> *const u8;

    #[rapx::ensures(NonNull(return) if ValidNum(n > 0))]
    unsafe fn conditional(&self, n: usize) -> *const u8;
}

impl Open for Known {
    fn untrusted(&self) -> *const u8 {
        std::ptr::null()
    }

    unsafe fn conditional(&self, n: usize) -> *const u8 {
        std::ptr::null()
    }
}

#[rapx::verify]
pub fn open_generic<S: Open>(s: &S) {
    unsafe { require_ptr(s.untrusted()) }
}

#[rapx::verify]
pub fn open_dynamic(s: &dyn Open) {
    unsafe { require_ptr(s.untrusted()) }
}

#[rapx::verify]
pub fn open_concrete() {
    unsafe { require_ptr(Known.conditional(1)) }
}

#[rapx::verify]
pub fn open_checked<S: Open>(s: &S) {
    let p = s.untrusted();
    if !p.is_null() {
        unsafe { require_ptr(p) }
    }
}

#[rapx::verify]
pub fn clone_opaque<T: Clone>(value: &T) {
    let _copy = value.clone();
    unsafe { require_seven(7) }
}

#[rapx::verify]
pub fn clone_may_change<T: Clone + Open>(value: &T) {
    let copy = value.clone();
    unsafe { require_ptr(copy.untrusted()) }
}

pub trait Adjust {
    fn adjust(&self, n: &mut usize);
    fn touch(&self, n: &std::cell::Cell<usize>);
}

#[rapx::verify]
pub fn possible_write<S: Adjust>(s: &S) {
    let mut n = 7;
    s.adjust(&mut n);
    unsafe { require_seven(n) }
}

#[rapx::requires(ValidNum(a <= b))]
unsafe fn ordered(a: usize, b: usize) {}

// Bounds can be arbitrary. On normal return the library checked both ends.
#[rapx::verify]
pub fn range_endpoints<R: std::ops::RangeBounds<usize>>(r: R, len: usize) {
    let range = std::slice::range(r, ..len);
    unsafe {
        ordered(range.start, range.end);
        ordered(range.end, len);
    }
}

#[rapx::verify]
pub fn checked_write<S: Adjust>(s: &S) {
    let mut n = 7;
    s.adjust(&mut n);
    if n == 7 {
        unsafe { require_seven(n) }
    }
}

pub trait Bounds {
    fn endpoint(&self) -> std::ops::Bound<usize>;
    fn byte(&self) -> &u8;
}

#[rapx::verify]
pub fn guarded_bound<B: Bounds>(bounds: &B, len: usize) {
    use std::ops::Bound::*;
    let end = match bounds.endpoint() {
        Included(x) if x >= len => return,
        Included(x) => x + 1,
        Excluded(x) if x > len => return,
        Excluded(x) => x,
        Unbounded => len,
    };
    unsafe { ordered(end, len) }
}

#[rapx::verify]
pub fn unchecked_bound<B: Bounds>(bounds: &B, len: usize) {
    if let std::ops::Bound::Excluded(x) = bounds.endpoint() {
        unsafe { ordered(x, len) }
    }
}

#[rapx::verify]
pub fn reference_result<B: Bounds>(bounds: &B) {
    unsafe { require_ptr(bounds.byte()) }
}

#[rapx::verify]
pub fn interior_write<S: Adjust>(s: &S) {
    let n = std::cell::Cell::new(7);
    s.touch(&n);
    unsafe { require_seven(n.get()) }
}

pub unsafe trait Check {
    #[rapx::ensures(ValidNum(n == 7) if return)]
    fn accepts(&self, n: usize) -> bool;

    #[rapx::ensures(ValidNum(n == 7) if !return)]
    fn rejects(&self, n: usize) -> bool;

    #[rapx::ensures(ValidNum(n == 7) if return == true)]
    fn accepts_explicit(&self, n: usize) -> bool;

    #[rapx::ensures(ValidNum(n == 7) if return == false)]
    fn rejects_explicit(&self, n: usize) -> bool;
}

#[rapx::verify]
pub fn accepted<S: Check>(s: &S, n: usize) {
    if s.accepts(n) {
        unsafe { require_seven(n) }
    }
}

#[rapx::verify]
pub fn not_rejected<S: Check>(s: &S, n: usize) {
    if !s.rejects(n) {
        unsafe { require_seven(n) }
    }
}

#[rapx::verify]
pub fn wrong_branch<S: Check>(s: &S, n: usize) {
    if !s.accepts(n) {
        unsafe { require_seven(n) }
    }
}

#[rapx::verify]
pub fn explicit_guards<S: Check>(s: &S, n: usize) {
    if s.accepts_explicit(n) || !s.rejects_explicit(n) {
        unsafe { require_seven(n) }
    }
}
