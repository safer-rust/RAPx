#![feature(register_tool)]
#![register_tool(rapx)]

use std::mem::{align_of, size_of};

#[rapx::requires(Align::<T>(_ptr), kind = "precond")]
unsafe fn require_align<T>(_ptr: *const T) {}

#[rapx::verify]
pub fn cast_words<T>(words: &[u64]) {
    const { assert!(align_of::<T>() <= align_of::<u64>() && size_of::<T>() != 0) };
    unsafe { require_align(words.as_ptr().cast::<T>()) }
}

#[rapx::verify]
pub fn cast_words_mut<T>(words: &mut [u64]) {
    const {
        let storage = align_of::<u64>();
        let required = align_of::<T>();
        assert!(storage >= required && size_of::<T>() != 0);
    }
    unsafe { require_align(words.as_mut_ptr().cast::<T>()) }
}
