#![allow(dead_code, unused_assignments, unused_variables)]

struct Fields {
    read: usize,
    write_only: usize,
    unused: usize,
}

fn use_fields(mut value: Fields) -> usize {
    value.write_only = 1;
    value.read
}

struct ClosureField {
    value: usize,
}
fn read_in_closure(value: ClosureField) -> impl Fn() -> usize {
    move || value.value
}

struct BranchFields {
    selected: usize,
    kept: usize,
}
fn write_in_both_branches(mut value: BranchFields, choose: bool) -> usize {
    if choose {
        value.selected = 1;
    } else {
        value.selected = 2;
    }
    value.kept
}

struct Inner {
    write_only: usize,
    used: usize,
}
struct Outer {
    inner: Inner,
    used: usize,
}
fn nested_write(mut value: Outer) -> usize {
    value.inner.write_only = 3;
    value.inner.used + value.used
}

struct BorrowedFields {
    write_only: usize,
    read_via_ref: usize,
}
fn use_mut_refs(mut value: BorrowedFields) -> usize {
    let write = &mut value.write_only;
    *write = 7;
    let read = &mut value.read_via_ref;
    *read
}

struct RefField<'a> {
    target: &'a mut usize,
}
fn write_through_ref_field(value: RefField<'_>) {
    *value.target = 1;
}

macro_rules! generated_struct {
    () => {
        struct Generated {
            private_marker: (),
        }
    };
}
generated_struct!();

struct PrivatePublicField {
    pub unused: usize,
}

struct LifetimeMarker<'a> {
    marker: std::marker::PhantomData<&'a ()>,
}

struct PinMarker {
    pin: std::marker::PhantomPinned,
}

#[repr(C)]
struct StableLayout {
    unused: usize,
}

struct Session<'a> {
    _guard: std::sync::MutexGuard<'a, ()>,
    stale: u32,
}

fn start_session(lock: &std::sync::Mutex<()>) -> Session<'_> {
    Session {
        _guard: lock.lock().unwrap(),
        stale: 0,
    }
}

struct OwnedData {
    label: String,
    bytes: Vec<u8>,
    nested: Option<Box<Vec<String>>>,
}

mod custom {
    pub struct Vec;
    impl Drop for Vec {
        fn drop(&mut self) {}
    }
}

struct Resources<'a, T> {
    guard: std::sync::MutexGuard<'a, ()>,
    guards: Option<Box<Vec<std::sync::MutexGuard<'a, ()>>>>,
    owner: std::sync::Arc<u8>,
    owners: Vec<std::rc::Rc<u8>>,
    user_defined: custom::Vec,
    unknown: Vec<T>,
    allocated_vec: Vec<u8, std::alloc::System>,
    allocated_box: Box<u8, std::alloc::System>,
}
