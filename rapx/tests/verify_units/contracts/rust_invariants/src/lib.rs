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
    let mut visited = std::collections::HashSet::new();
    let mut current = head;
    while !current.is_null() {
        if !visited.insert(current) {
            return false;
        }
        current = unsafe { (*current).next };
    }
    true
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
