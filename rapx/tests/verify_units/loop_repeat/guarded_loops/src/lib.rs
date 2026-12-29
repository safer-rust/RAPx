#![feature(register_tool)]
#![register_tool(rapx)]

#[inline(never)]
fn guarded(run: bool, mut n: usize) {
    if run {
        while n > 0 {
            std::hint::black_box(n);
            n -= 1;
        }
    }
}

#[rapx::verify]
pub fn disabled(n: usize) {
    guarded(false, n);
    let mut value = n;
    let _ = unsafe { std::ptr::NonNull::new_unchecked(&raw mut value) };
}

#[rapx::verify]
pub fn enabled(n: usize) {
    guarded(true, n);
    let mut value = n;
    let _ = unsafe { std::ptr::NonNull::new_unchecked(&raw mut value) };
}

#[rapx::verify]
pub fn conditional(run: bool, n: usize) {
    guarded(run, n);
    let mut value = n;
    let _ = unsafe { std::ptr::NonNull::new_unchecked(&raw mut value) };
}

#[rapx::verify]
pub fn mixed(n: usize) {
    guarded(false, n);
    guarded(true, n);
    let mut value = n;
    let _ = unsafe { std::ptr::NonNull::new_unchecked(&raw mut value) };
}

#[rapx::verify]
pub fn local_guard(mut n: usize) {
    if n == n.wrapping_add(1) {
        while n > 0 {
            std::hint::black_box(n);
            n -= 1;
        }
    }
    let mut value = n;
    let _ = unsafe { std::ptr::NonNull::new_unchecked(&raw mut value) };
}
