#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]
#![allow(unused)]

#[rapx::verify]
pub fn switch_branch() -> usize {
    let mut i = 0;
    #[rapx::loops::invariant::any(i == 0, (i >= 1, i <= 3))]
    while i < 3 {
        i += 1;
    }
    i
}

#[rapx::verify]
pub fn neither_branch() -> usize {
    let mut i = 0;
    #[rapx::loops::invariant(any(i == 1, (i == 0, i > 2)))]
    while i < 3 {
        i += 1;
    }
    i
}

#[rapx::invariant::any(Null(next), (Align(next), ValidPtr(next), Typed(next), Owning(next)))]
struct Link<T> {
    value: T,
    next: *mut Link<T>,
}

// Keep the test focused on disjunctions: dropping the payload must preserve the suffix.
#[rapx::invariant::any(Null(head), (Align(head), ValidPtr(head), Typed(head), Owning(head)))]
struct Chain<T: Copy> {
    head: *mut Link<T>,
    len: usize,
}

impl<T: Copy> Chain<T> {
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

    #[rapx::verify]
    fn changed_cursor(&mut self) {
        let mut current = self.head;
        unsafe {
            #[rapx::loops::invariant::any(
                Null(current),
                (Align(current), ValidPtr(current), Typed(current), Owning(current))
            )]
            while !current.is_null() {
                let next = (*current).next;
                drop(Box::from_raw(current));
                current = self.head;
            }
        }
    }

    #[rapx::verify]
    fn excessive_extent(&mut self) {
        let mut current = self.head;
        unsafe {
            #[rapx::loops::invariant::any(
                Null(current),
                (Align(current), ValidPtr::<_>(current, 2), Typed(current), Owning(current))
            )]
            while !current.is_null() {
                let next = (*current).next;
                drop(Box::from_raw(current));
                current = next;
            }
        }
    }
}

impl<T: Copy> Drop for Chain<T> {
    #[rapx::verify]
    fn drop(&mut self) {
        let mut current = self.head;
        unsafe {
            // Both branch order and conjunction order may differ from the field contract.
            #[rapx::loops::invariant::any(
                (Owning(current), Typed(current), ValidPtr(current), Align(current)),
                Null(current)
            )]
            while !current.is_null() {
                let next = (*current).next;
                drop(Box::from_raw(current));
                current = next;
            }
        }
    }
}
