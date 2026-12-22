#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]
#![allow(unused)]

use std::ptr::NonNull;
use std::marker::PhantomData;

#[rapx::invariant(Align(UnwrapIfSome(prev), Node))]
#[rapx::invariant(Allocated(UnwrapIfSome(prev), Node, 1))]
#[rapx::invariant(Typed(UnwrapIfSome(prev), Node))]
#[rapx::invariant(Owning(UnwrapIfSome(prev)))]
#[rapx::invariant(Align(UnwrapIfSome(next), Node))]
#[rapx::invariant(Allocated(UnwrapIfSome(next), Node, 1))]
#[rapx::invariant(Typed(UnwrapIfSome(next), Node))]
#[rapx::invariant(Owning(UnwrapIfSome(next)))]
struct Node<T> {
    value: T,
    prev: Option<NonNull<Node<T>>>,
    next: Option<NonNull<Node<T>>>,
}

#[rapx::invariant(Align(UnwrapIfSome(head), Node))]
#[rapx::invariant(Allocated(UnwrapIfSome(head), Node, 1))]
#[rapx::invariant(Typed(UnwrapIfSome(head), Node))]
#[rapx::invariant(Owning(UnwrapIfSome(head)))]
#[rapx::invariant(Align(UnwrapIfSome(tail), Node))]
#[rapx::invariant(Allocated(UnwrapIfSome(tail), Node, 1))]
#[rapx::invariant(Typed(UnwrapIfSome(tail), Node))]
#[rapx::invariant(Owning(UnwrapIfSome(tail)))]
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
        // Unlink each node before its value's destructor can panic.
        #[rapx::loops::invariant(ValueBeforeLoop(self.len) == self.len + LoopCount())]
        while let Some(value) = self.pop_front() {
            drop(value);
        }
    }

    #[rapx::verify]
    pub fn from_vec(values: Vec<T>) -> Self {
        let mut list = Self::new();
        #[rapx::loops::invariant(list.len == LoopCount())]
        for value in values {
            list.push_back(value);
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
        unsafe {
            #[rapx::loops::invariant()]
            while let Some(node) = current {
                current = node.as_ref().next;
                Box::from_raw(node.as_ptr());
            }
        }
    }
}
