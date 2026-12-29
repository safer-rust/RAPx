#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

use safety_tags::tag;

#[rapx::invariant(self.valid())]
struct Buffer {
    len: usize,
    cap: usize,
}
impl Buffer {
    fn valid(&self) -> bool {
        self.len <= self.cap
    }

    #[rapx::verify]
    fn new(n: usize) -> Self {
        Self { len: n, cap: n }
    }
    #[rapx::verify]
    fn invalid() -> Self {
        Self { len: 2, cap: 1 }
    }
    #[rapx::verify]
    fn reset(&mut self) {
        self.len = 0;
    }
    #[rapx::verify]
    fn break_bound(&mut self) {
        self.len = 2;
        self.cap = 1;
    }
    #[rapx::verify]
    fn unchanged(&self) -> usize {
        self.len
    }
}

#[rapx::rust_invariant(nonempty)]
struct Count {
    n: usize,
}
fn nonempty(c: &Count) -> bool {
    c.n > 0
}
impl Count {
    #[rapx::verify]
    fn zero() -> Self {
        Self { n: 0 }
    }
    #[rapx::verify]
    fn one() -> Self {
        Self { n: 1 }
    }
}

// The induction step must be checked even if it is not a verification target.
impl Count {
    fn accept(&mut self, value: u8) {
        self.n = (value as usize) + 1;
    }

    fn reject(&mut self, _: u8) {
        self.n = 0;
    }

    #[rapx::verify]
    fn build(values: Vec<u8>) -> Self {
        let mut result = Self::one();
        for value in values {
            result.accept(value);
        }
        result
    }

    #[rapx::verify]
    fn bad_step(values: Vec<u8>) -> Self {
        let mut result = Self::one();
        for value in values {
            result.reject(value);
        }
        result
    }

    #[rapx::verify]
    fn bad_entry(values: Vec<u8>) -> Self {
        let mut result = Self::zero();
        for value in values {
            result.accept(value);
        }
        result
    }
}

#[rapx::rust_invariant(impossible)]
struct Never {
    n: usize,
}
impl Never {
    fn impossible(&self) -> bool {
        false
    }
    #[rapx::verify]
    fn new() -> Self {
        Self { n: 0 }
    }
}

#[rapx::invariant(self.missing())]
struct Missing {
    n: usize,
}
impl Missing {
    #[rapx::verify]
    fn new() -> Self {
        Self { n: 0 }
    }
}

#[rapx::rust_invariant(check)]
struct Bad {
    n: usize,
}
impl Bad {
    fn check(&mut self) -> bool {
        self.n = 0;
        true
    }
    #[rapx::verify]
    fn new() -> Self {
        Self { n: 0 }
    }
}

#[rapx::invariant(Acyclic(head))]
struct List {
    head: *mut Link,
    len: usize,
}
struct Link {
    next: *mut Link,
}

tag!(Acyclic(head: *mut Link) -> bool {
    use std::collections::HashSet;
    fn visit(node: *mut Link, seen: &mut HashSet<*mut Link>) -> bool {
        if node.is_null() {
            return true;
        }
        if !seen.insert(node) {
            return false;
        }
        visit(unsafe { (*node).next }, seen)
    }
    visit(head, &mut HashSet::new())
});

impl List {
    #[rapx::verify]
    fn new() -> Self {
        Self {
            head: std::ptr::null_mut(),
            len: 0,
        }
    }

    #[rapx::verify]
    fn singleton() -> Self {
        let head = Box::into_raw(Box::new(Link {
            next: std::ptr::null_mut(),
        }));
        Self { head, len: 1 }
    }

    #[rapx::verify]
    fn cyclic() -> Self {
        let head = Box::into_raw(Box::new(Link {
            next: std::ptr::null_mut(),
        }));
        unsafe {
            (*head).next = head;
        }
        Self { head, len: 1 }
    }

    #[rapx::verify]
    fn from_raw(head: *mut Link) -> Self {
        Self { head, len: 1 }
    }

    #[rapx::verify]
    fn len(&self) -> usize {
        self.len
    }

    #[rapx::verify]
    fn replace(&mut self, head: *mut Link) {
        self.head = head;
    }

    #[rapx::verify]
    #[rapx::requires(ValidPtr(self.head))]
    #[rapx::requires(Align(self.head))]
    fn advance(&mut self) {
        self.head = unsafe { (*self.head).next };
    }

    // A shared receiver still permits a write through a raw link.
    #[rapx::verify]
    fn close_cycle(&self) {
        if !self.head.is_null() {
            unsafe { (*self.head).next = self.head };
        }
    }
}

#[rapx::rust_invariant(123)]
struct Malformed {
    n: usize,
}
impl Malformed {
    #[rapx::verify]
    fn new() -> Self {
        Self { n: 1 }
    }
}

// A different project rule using the same set operations without a traversal.
#[rapx::invariant(Distinct(self))]
struct Pair {
    left: *mut Link,
    right: *mut Link,
}

impl Pair {
    tag!(Distinct(&self) -> bool {
        let mut keys = std::collections::HashSet::new();
        keys.insert(self.left);
        keys.insert(self.right)
    });

    #[rapx::verify]
    fn right_is_null(&mut self) -> bool {
        self.right.is_null()
    }

    #[rapx::verify]
    fn overwrite(&mut self) {
        self.left = self.right;
    }

    #[rapx::verify]
    fn duplicate(ptr: *mut Link) -> Self {
        Self {
            left: ptr,
            right: ptr,
        }
    }
}

#[rapx::invariant(Positive(value))]
struct Counter {
    value: usize,
}

tag!(Positive(value: usize) -> bool {
    value > 0
});

impl Counter {
    #[rapx::verify]
    fn zero() -> Self {
        Self { value: 0 }
    }

    #[rapx::verify]
    fn one() -> Self {
        Self { value: 1 }
    }
}

#[rapx::invariant(positive(value))]
struct Lowercase {
    value: usize,
}

impl Lowercase {
    #[rapx::tag(positive)]
    fn positive(value: usize) -> bool {
        value > 0
    }

    #[rapx::verify]
    fn one() -> Self {
        Self { value: 1 }
    }
}

// A recursive call with a new set does not make progress on a self-loop.
tag!(ResetHistory(start: *mut Link) -> bool {
    use std::collections::HashSet;
    fn check(p: *mut Link, seen: &mut HashSet<*mut Link>) -> bool {
        if p.is_null() {
            return true;
        }
        if !seen.insert(p) {
            return false;
        }
        check(unsafe { (*p).next }, &mut HashSet::new())
    }
    check(start, &mut HashSet::new())
});

#[rapx::invariant(ResetHistory(start))]
struct Reset {
    start: *mut Link,
}

impl Reset {
    #[rapx::verify]
    fn from_raw(start: *mut Link) -> Self {
        Self { start }
    }
}

// The same recursion with different base cases must keep its own meaning.
tag!(Repeats(start: *mut Link) -> bool {
    use std::collections::HashSet;
    fn walk(p: *mut Link, seen: &mut HashSet<*mut Link>) -> bool {
        if p.is_null() {
            return false;
        }
        if !seen.insert(p) {
            return true;
        }
        walk(unsafe { (*p).next }, seen)
    }
    walk(start, &mut HashSet::new())
});

#[rapx::invariant(Repeats(start))]
struct Ring {
    start: *mut Link,
}

impl Ring {
    #[rapx::verify]
    fn empty() -> Self {
        Self {
            start: std::ptr::null_mut(),
        }
    }

    #[rapx::verify]
    fn cyclic() -> Self {
        let start = Box::into_raw(Box::new(Link {
            next: std::ptr::null_mut(),
        }));
        unsafe {
            (*start).next = start;
        }
        Self { start }
    }

    #[rapx::verify]
    fn clear(&mut self) {
        self.start = std::ptr::null_mut();
    }
}

struct Step {
    forward: *mut Step,
    back: *mut Step,
}

#[rapx::invariant(NoRepeats(first))]
#[rapx::invariant(Connected(last, first))]
struct Path {
    last: *mut Step,
    first: *mut Step,
}

impl Path {
    tag!(NoRepeats(first: *mut Step) -> bool {
        let mut seen = std::collections::HashSet::new();
        let mut p = first;
        while !p.is_null() {
            if !seen.insert(p) {
                return false;
            }
            p = unsafe { (*p).forward };
        }
        true
    });

    // Put the traversal root second to exercise argument binding and provenance.
    tag!(Connected(last: *mut Step, first: *mut Step) -> bool {
        let mut prior = std::ptr::null_mut();
        let mut p = first;
        while !p.is_null() {
            if unsafe { (*p).back } != prior {
                return false;
            }
            prior = p;
            p = unsafe { (*p).forward };
        }
        prior == last
    });

    #[rapx::verify]
    fn singleton() -> Self {
        let first = Box::into_raw(Box::new(Step {
            forward: std::ptr::null_mut(),
            back: std::ptr::null_mut(),
        }));
        Self { first, last: first }
    }

    #[rapx::verify]
    fn reset(&mut self) {
        self.first = std::ptr::null_mut();
        self.last = std::ptr::null_mut();
    }

    #[rapx::verify]
    fn broken() -> Self {
        let last = Box::into_raw(Box::new(Step {
            forward: std::ptr::null_mut(),
            back: std::ptr::null_mut(),
        }));
        let first = Box::into_raw(Box::new(Step {
            forward: last,
            back: std::ptr::null_mut(),
        }));
        unsafe { (*last).back = last };
        Self { first, last }
    }

    #[rapx::verify]
    fn forget_tail(&mut self) {
        self.last = std::ptr::null_mut();
    }
}

tag!(Ordered(lo: usize, value: usize, hi: usize) -> bool {
    lo <= value && value <= hi
});

#[rapx::invariant(Ordered(lo, value, hi))]
struct Range {
    hi: usize,
    lo: usize,
    value: usize,
}

impl Range {
    #[rapx::verify]
    fn good() -> Self {
        Self {
            lo: 1,
            value: 2,
            hi: 3,
        }
    }

    #[rapx::verify]
    fn bad() -> Self {
        Self {
            lo: 2,
            value: 1,
            hi: 3,
        }
    }

    #[rapx::verify]
    fn shrink(&mut self) {
        self.hi = 0;
    }
}

#[rapx::invariant(Ordered(lo, hi))]
struct WrongArity {
    lo: usize,
    hi: usize,
}

impl WrongArity {
    #[rapx::verify]
    fn new() -> Self {
        Self { lo: 1, hi: 2 }
    }
}

#[rapx::invariant(Ordered(lo, lo, enabled))]
struct WrongType {
    lo: usize,
    enabled: bool,
}

impl WrongType {
    #[rapx::verify]
    fn new() -> Self {
        Self {
            lo: 1,
            enabled: true,
        }
    }
}

tag!(EmptyMatches(ptr: *mut Step, len: usize) -> bool {
    ptr.is_null() == (len == 0)
});

#[rapx::invariant(EmptyMatches(ptr, len))]
struct Chain {
    ptr: *mut Step,
    len: usize,
}

impl Chain {
    #[rapx::verify]
    fn empty() -> Self {
        Self {
            ptr: std::ptr::null_mut(),
            len: 0,
        }
    }

    #[rapx::verify]
    fn bad_len() -> Self {
        Self {
            ptr: std::ptr::null_mut(),
            len: 1,
        }
    }
}

tag!(BothNull<Element>(left: *mut Element, right: *mut Element) -> bool {
    left.is_null() && right.is_null()
});

#[rapx::invariant(BothNull(left, right))]
struct Ends {
    left: *mut Step,
    right: *mut Step,
}

impl Ends {
    #[rapx::verify]
    fn empty() -> Self {
        Self {
            left: std::ptr::null_mut(),
            right: std::ptr::null_mut(),
        }
    }

    #[rapx::verify]
    fn bad() -> Self {
        Self {
            left: Box::into_raw(Box::new(Step {
                forward: std::ptr::null_mut(),
                back: std::ptr::null_mut(),
            })),
            right: std::ptr::null_mut(),
        }
    }
}

#[rapx::invariant(BothNull(left, right))]
struct MixedEnds {
    left: *mut Step,
    right: *mut Link,
}

impl MixedEnds {
    #[rapx::verify]
    fn empty() -> Self {
        Self {
            left: std::ptr::null_mut(),
            right: std::ptr::null_mut(),
        }
    }
}

tag!(Unbound<T>(n: usize) -> bool {
    n == 0
});

#[rapx::invariant(Unbound(n))]
struct UnusedType {
    n: usize,
}

impl UnusedType {
    #[rapx::verify]
    fn zero() -> Self {
        Self { n: 0 }
    }
}

tag!(NeedsCopy<T: Copy>(ptr: *mut T) -> bool {
    ptr.is_null()
});

#[rapx::invariant(NeedsCopy(ptr))]
struct NonCopyNode {
    ptr: *mut Step,
}

impl NonCopyNode {
    #[rapx::verify]
    fn empty() -> Self {
        Self {
            ptr: std::ptr::null_mut(),
        }
    }
}

struct Entry<T> {
    value: T,
    next: *mut Entry<T>,
}

tag!(NoRepeat<T>(start: *mut Entry<T>) -> bool {
    let mut seen = std::collections::HashSet::new();
    let mut current = start;
    while !current.is_null() {
        if !seen.insert(current) {
            return false;
        }
        current = unsafe { (*current).next };
    }
    true
});

#[rapx::invariant(NoRepeat(start))]
#[rapx::invariant::any(Null(start), (Align(start), ValidPtr(start), Typed(start), Owning(start)))]
struct Prefix<T> {
    start: *mut Entry<T>,
    other: *mut Entry<T>,
    len: usize,
}

impl<T> Prefix<T> {
    #[rapx::verify]
    fn prepend(&mut self, value: T) {
        self.start = Box::into_raw(Box::new(Entry {
            value,
            next: self.start,
        }));
        self.len += 1;
    }

    #[rapx::verify]
    fn wrong_root(&mut self, value: T) {
        self.start = Box::into_raw(Box::new(Entry {
            value,
            next: self.other,
        }));
        self.len += 1;
    }

    #[rapx::verify]
    fn close_cycle(&mut self, value: T) {
        let fresh = Box::into_raw(Box::new(Entry {
            value,
            next: self.start,
        }));
        if !self.start.is_null() {
            unsafe { (*self.start).next = fresh };
        }
        self.start = fresh;
        self.len += 1;
    }
}
