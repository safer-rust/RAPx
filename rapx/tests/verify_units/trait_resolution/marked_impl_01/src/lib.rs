#![feature(register_tool)]
#![register_tool(rapx)]

/// # Safety
/// `first` must return a non-null pointer.
pub unsafe trait First {
    #[rapx::ensures(NonNull(return))]
    fn first(&self) -> *const u32;
}

// The mark on the impl checks the result of `first` and the call in its body.
pub struct Checked<'a>(pub &'a [u32]);
#[rapx::verify]
unsafe impl First for Checked<'_> {
    fn first(&self) -> *const u32 {
        if self.0.is_empty() {
            self.0.as_ptr()
        } else {
            unsafe { self.0.get_unchecked(0) }
        }
    }
}

// The result is never null, but an empty slice has no element 0.
pub struct Unchecked<'a>(pub &'a [u32]);
#[rapx::verify]
unsafe impl First for Unchecked<'_> {
    fn first(&self) -> *const u32 {
        unsafe { self.0.get_unchecked(0) }
    }
}
