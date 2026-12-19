#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]
#![deny(unsafe_op_in_unsafe_fn)]

// UNSOUND: the chunks start one byte into `s`, so they are misaligned for
// `[T; N]` whenever `align_of::<T>() > 1`. One chunk fewer keeps the range
// inside `s`. `[T; N]` has no known layout here and must not count as a ZST.
#[rapx::verify]
#[rapx::requires(ValidNum(N, "[1,)"))]
pub unsafe fn unsound_misaligned_array_chunks<T, const N: usize>(s: &[T]) -> &[[T; N]] {
    let p = s.as_ptr().cast::<u8>().wrapping_add(1).cast::<[T; N]>();
    unsafe { std::slice::from_raw_parts(p, (s.len() / N).saturating_sub(1)) }
}
