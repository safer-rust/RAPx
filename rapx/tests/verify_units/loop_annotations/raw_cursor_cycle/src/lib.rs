#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]
#![allow(unused)]

#[rapx::invariant::any(Null(next), (Align(next), ValidPtr(next), Typed(next), Owning(next)))]
struct Link<T> {
    value: T,
    next: *mut Link<T>,
}

#[rapx::invariant::any(Null(head), (Align(head), ValidPtr(head), Typed(head), Owning(head)))]
struct Chain<T> {
    head: *mut Link<T>,
    len: usize,
}

impl<T> Chain<T> {
    fn push(&mut self, value: T) {
        let node = Box::into_raw(Box::new(Link {
            value,
            next: std::ptr::null_mut(),
        }));
        if self.head.is_null() {
            self.head = node;
        } else {
            unsafe { (*self.head).next = node };
        }
        self.len += 1;
    }

    // The same field invariants hold locally, but the successor can be
    // the allocation being released. Its address survives, its storage does not.
    fn make_cycle(&mut self) {
        if !self.head.is_null() {
            unsafe { (*self.head).next = self.head };
        }
    }
}

impl<T> Drop for Chain<T> {
    #[rapx::verify]
    fn drop(&mut self) {
        let mut current = self.head;
        unsafe {
            #[rapx::loops::invariant::any(
                Null(current),
                (Align(current), ValidPtr(current), Typed(current), Owning(current))
            )]
            while !current.is_null() {
                let next = (*current).next;
                drop(Box::from_raw(current));
                current = next;
            }
        }
    }
}
