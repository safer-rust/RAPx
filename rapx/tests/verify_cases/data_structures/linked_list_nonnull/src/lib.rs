#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]
#![allow(unused)]

use std::ptr::NonNull;
use std::marker::PhantomData;

#[rapx::invariant(Align(prev.unwrap_some(), Node))]
#[rapx::invariant(Allocated(prev.unwrap_some(), Node, 1))]
#[rapx::invariant(Typed(prev.unwrap_some(), Node))]
#[rapx::invariant(Owning(prev.unwrap_some()))]
#[rapx::invariant(Alias(prev.unwrap_some()))]
#[rapx::invariant(Align(next.unwrap_some(), Node))]
#[rapx::invariant(Allocated(next.unwrap_some(), Node, 1))]
#[rapx::invariant(Typed(next.unwrap_some(), Node))]
#[rapx::invariant(Owning(next.unwrap_some()))]
#[rapx::invariant(Alias(next.unwrap_some()))]
struct Node<T> {
    value: T,
    prev: Option<NonNull<Node<T>>>,
    next: Option<NonNull<Node<T>>>,
}

#[rapx::invariant(Align(head.unwrap_some(), Node))]
#[rapx::invariant(Allocated(head.unwrap_some(), Node, 1))]
#[rapx::invariant(Typed(head.unwrap_some(), Node))]
#[rapx::invariant(Owning(head.unwrap_some()))]
#[rapx::invariant(Alias(head.unwrap_some()))]
#[rapx::invariant(Align(tail.unwrap_some(), Node))]
#[rapx::invariant(Allocated(tail.unwrap_some(), Node, 1))]
#[rapx::invariant(Typed(tail.unwrap_some(), Node))]
#[rapx::invariant(Owning(tail.unwrap_some()))]
#[rapx::invariant(Alias(tail.unwrap_some()))]
struct LinkedList<T> {
    head: Option<NonNull<Node<T>>>,
    tail: Option<NonNull<Node<T>>>,
    len: usize,
    _marker: PhantomData<Box<Node<T>>>,
}

impl<T> LinkedList<T> {
    #[rapx::verify]
    pub fn new() -> Self { LinkedList { head: None, tail: None, len: 0, _marker: PhantomData } }

    #[rapx::verify]
    pub fn len(&self) -> usize { self.len }

    #[rapx::verify]
    pub fn is_empty(&self) -> bool { self.len == 0 }

    #[rapx::verify]
    pub fn push_back(&mut self, value: T) {
        let node = Box::new(Node { value, prev: self.tail, next: None });
        let mut node = NonNull::from(Box::leak(node));
        unsafe { match self.tail { None => { self.head = Some(node); self.tail = Some(node); } Some(mut tail) => { tail.as_mut().next = Some(node); self.tail = Some(node); } } }
        self.len += 1;
    }

    #[rapx::verify]
    pub fn pop_front(&mut self) -> Option<T> {
        let head = match self.head {
            Some(h) => h,
            None => return None,
        };
        let boxed = unsafe { Box::from_raw(head.as_ptr()) };
        let Node { value, next, .. } = *boxed;
        self.head = next;
        if let Some(mut next_node) = next {
            unsafe { next_node.as_mut().prev = None; }
        } else {
            self.tail = None;
        }
        self.len -= 1;
        Some(value)
    }

    #[rapx::verify]
    pub fn pop_back(&mut self) -> Option<T> {
        let tail = match self.tail {
            Some(t) => t,
            None => return None,
        };
        let boxed = unsafe { Box::from_raw(tail.as_ptr()) };
        let Node { value, prev, .. } = *boxed;
        self.tail = prev;
        if let Some(mut prev_node) = prev {
            unsafe { prev_node.as_mut().next = None; }
        } else {
            self.head = None;
        }
        self.len -= 1;
        Some(value)
    }

    #[rapx::verify]
    pub fn clear(&mut self) {
        let initial_len = self.len;
        let mut remaining = initial_len;
        // Unlink each node before its value's destructor can panic.
        #[rapx::loops::invariant(remaining <= initial_len)]
        while let Some(value) = self.pop_front() {
            remaining = self.len;
            drop(value);
        }
    }

    #[rapx::verify]
    pub fn from_vec(values: Vec<T>) -> Self {
        let input_len = values.len();
        let mut list = Self::new();
        let mut inserted = 0;
        #[rapx::loops::invariant(inserted <= input_len)]
        for value in values {
            list.push_back(value);
            inserted = list.len;
        }
        list
    }
}

impl<T: Copy> LinkedList<T> {
    // SOUND under T: Copy — ptr::read of a Copy type is safe.
    #[rapx::verify]
    pub fn front_copy(&self) -> Option<T> {
        match self.head {
            Some(node) => unsafe {
                Some(std::ptr::read(&node.as_ref().value))
            },
            None => None,
        }
    }

    #[rapx::verify]
    pub fn back_copy(&self) -> Option<T> {
        match self.tail {
            Some(node) => unsafe {
                Some(std::ptr::read(&node.as_ref().value))
            },
            None => None,
        }
    }

    // With T: Copy, returning &mut T from a pointer is still UB.
    // Use ptr::read to return by value instead, which is safe for Copy types.
    #[rapx::verify]
    pub fn front_mut_copy(&mut self) -> Option<T> {
        match self.head {
            Some(node) => unsafe {
                Some(std::ptr::read(&node.as_ref().value))
            },
            None => None,
        }
    }

    #[rapx::verify]
    pub fn back_mut_copy(&mut self) -> Option<T> {
        match self.tail {
            Some(node) => unsafe {
                Some(std::ptr::read(&node.as_ref().value))
            },
            None => None,
        }
    }
}

impl<T> Drop for LinkedList<T> {
    #[rapx::verify]
    fn drop(&mut self) {
        let mut current = self.head;
        let initial_len = self.len;
        let mut remaining = initial_len;
        unsafe {
            #[rapx::loops::invariant(remaining <= initial_len)]
            while let Some(node) = current {
                current = node.as_ref().next;
                drop(Box::from_raw(node.as_ptr()));
                remaining = remaining.saturating_sub(1);
            }
        }
    }
}
