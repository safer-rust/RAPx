#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]
#![allow(unused)]

// Separate clauses establish the successor's facts. The weak edge lacks ownership.
#[rapx::invariant::any(Null(next), (Typed(next), Align(next)))]
#[rapx::invariant::any(Null(next), (Owning(next), ValidPtr(next)))]
#[rapx::invariant::any(Null(weak), (Align(weak), ValidPtr(weak), Typed(weak)))]
struct Node {
    next: *mut Node,
    weak: *mut Node,
}

safety_tags::tag!(Distinct(start: *mut Node) -> bool {
    let mut seen = std::collections::HashSet::new();
    let mut p = start;
    while !p.is_null() {
        if !seen.insert(p) {
            return false;
        }
        p = unsafe { (*p).next };
    }
    true
});

safety_tags::tag!(WeakDistinct(start: *mut Node) -> bool {
    let mut seen = std::collections::HashSet::new();
    let mut p = start;
    while !p.is_null() {
        if !seen.insert(p) {
            return false;
        }
        p = unsafe { (*p).weak };
    }
    true
});

// No allocation history is available. Only the predicate can exclude cycles.
#[rapx::invariant::any(Null(root), (Align(root), ValidPtr(root), Typed(root), Owning(root)))]
#[rapx::invariant(Distinct(root))]
struct Chain {
    root: *mut Node,
}

impl Drop for Chain {
    #[rapx::verify]
    fn drop(&mut self) {
        let mut current = self.root;
        unsafe {
            while !current.is_null() {
                let next = (*current).next;
                drop(Box::from_raw(current));
                current = next;
            }
        }
    }
}

#[rapx::invariant::any(Null(root), (Align(root), ValidPtr(root), Typed(root), Owning(root)))]
#[rapx::invariant(WeakDistinct(root))]
struct Weak {
    root: *mut Node,
}

impl Drop for Weak {
    #[rapx::verify]
    fn drop(&mut self) {
        let mut current = self.root;
        unsafe {
            while !current.is_null() {
                let next = (*current).weak;
                drop(Box::from_raw(current));
                current = next;
            }
        }
    }
}

// Acyclicity of the weak edge says nothing about next.
#[rapx::invariant::any(Null(root), (Align(root), ValidPtr(root), Typed(root), Owning(root)))]
#[rapx::invariant(WeakDistinct(root))]
struct WrongEdge {
    root: *mut Node,
}

impl Drop for WrongEdge {
    #[rapx::verify]
    fn drop(&mut self) {
        let mut current = self.root;
        unsafe {
            while !current.is_null() {
                let next = (*current).next;
                drop(Box::from_raw(current));
                current = next;
            }
        }
    }
}

// Even a distinct successor can be released by a node destructor.
#[rapx::invariant::any(Null(next), (Align(next), ValidPtr(next), Typed(next), Owning(next)))]
struct ReleasingNode {
    next: *mut ReleasingNode,
}

impl Drop for ReleasingNode {
    fn drop(&mut self) {
        if !self.next.is_null() {
            unsafe { drop(Box::from_raw(self.next)) };
        }
    }
}

safety_tags::tag!(Finite(start: *mut ReleasingNode) -> bool {
    let mut seen = std::collections::HashSet::new();
    let mut p = start;
    while !p.is_null() {
        if !seen.insert(p) {
            return false;
        }
        p = unsafe { (*p).next };
    }
    true
});

#[rapx::invariant::any(Null(root), (Align(root), ValidPtr(root), Typed(root), Owning(root)))]
#[rapx::invariant(Finite(root))]
struct Releasing {
    root: *mut ReleasingNode,
}

impl Drop for Releasing {
    #[rapx::verify]
    fn drop(&mut self) {
        let mut current = self.root;
        unsafe {
            while !current.is_null() {
                let next = (*current).next;
                drop(Box::from_raw(current));
                current = next;
            }
        }
    }
}

#[rapx::invariant::any(Null(root), (Align(root), ValidPtr(root), Typed(root), Owning(root)))]
#[rapx::invariant(Distinct(root))]
struct Declared {
    root: *mut Node,
}

impl Drop for Declared {
    #[rapx::verify]
    fn drop(&mut self) {
        let mut current = self.root;
        unsafe {
            #[rapx::loops::invariant(Distinct(current))]
            while !current.is_null() {
                let next = (*current).next;
                drop(Box::from_raw(current));
                current = next;
            }
        }
    }
}

#[rapx::invariant::any(Null(root), (Align(root), ValidPtr(root), Typed(root), Owning(root)))]
#[rapx::invariant(Distinct(root))]
struct WrongGoal {
    root: *mut Node,
}

impl Drop for WrongGoal {
    #[rapx::verify]
    fn drop(&mut self) {
        let mut current = self.root;
        unsafe {
            #[rapx::loops::invariant(WeakDistinct(current))]
            while !current.is_null() {
                let next = (*current).next;
                drop(Box::from_raw(current));
                current = next;
            }
        }
    }
}

#[rapx::invariant::any(Null(root), (Align(root), ValidPtr(root), Typed(root), Owning(root)))]
#[rapx::invariant(Distinct(root))]
struct Rewired {
    root: *mut Node,
}

impl Drop for Rewired {
    #[rapx::verify]
    fn drop(&mut self) {
        let mut current = self.root;
        unsafe {
            #[rapx::loops::invariant(Distinct(current))]
            while !current.is_null() {
                (*current).next = current;
                let next = (*current).next;
                drop(Box::from_raw(current));
                current = next;
            }
        }
    }
}
