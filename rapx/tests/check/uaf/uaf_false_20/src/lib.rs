pub fn call(p: *mut u8) -> *mut u8 {
    let pair = ({
        let inner = (p, String::from("inner"));
        inner.0
    }, String::from("outer")) else { panic!() };
    pair.0
}

pub fn call_without_else(p: *mut u8) -> *mut u8 {
    let pair = ({
        let inner = (p, String::from("inner"));
        inner.0
    }, String::from("outer"));
    pair.0
}

pub fn call_with_move(p: *mut u8) -> *mut u8 {
    let pair = ({
        let inner = (p, String::from("inner"));
        inner.0
    }, String::from("outer"));
    let moved = pair;
    moved.0
}

pub struct Borrowed<'a> {
    inner: &'a mut u32,
}

impl Drop for Borrowed<'_> {
    fn drop(&mut self) {
        *self.inner = 0;
    }
}

pub fn take_borrowed(value: Borrowed<'_>) -> &mut u32 {
    let value = std::mem::ManuallyDrop::new(value);
    unsafe { std::ptr::read(&raw const value.inner) }
}

pub fn take_known_borrow(value: &mut u32) -> &mut u32 {
    let wrapper = std::mem::ManuallyDrop::new(Borrowed { inner: value });
    unsafe { std::ptr::read(&raw const wrapper.inner) }
}

pub struct Buffer<'a, T> {
    pointer: std::ptr::NonNull<T>,
    len: usize,
    marker: std::marker::PhantomData<&'a mut [T]>,
}

impl<T> Buffer<'_, T> {
    fn as_mut_ptr(&mut self) -> *mut T {
        self.pointer.as_ptr()
    }
}

pub struct BorrowedVec<'a, T> {
    buffer: Buffer<'a, T>,
}

impl<'a, T> BorrowedVec<'a, T> {
    pub fn into_slice(self) -> &'a mut [T] {
        let mut wrapper = std::mem::ManuallyDrop::new(self);
        let pointer = wrapper.buffer.as_mut_ptr();
        unsafe { std::slice::from_raw_parts_mut(pointer, wrapper.buffer.len) }
    }
}
