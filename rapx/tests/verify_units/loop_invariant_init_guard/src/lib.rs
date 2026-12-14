#![feature(register_tool, stmt_expr_attributes, try_trait_v2)]
#![register_tool(rapx)]

use core::mem::{self, MaybeUninit};
use core::ops::{ControlFlow, Try};

struct Guard<'a, T> {
    array_mut: &'a mut [MaybeUninit<T>],
    initialized: usize,
}

impl<T> Guard<'_, T> {
    /// The next slot must be in bounds.
    unsafe fn push_unchecked(&mut self, item: T) {
        // SAFETY: initialized < len, so the write is in bounds and adding one fits.
        unsafe {
            self.array_mut
                .get_unchecked_mut(self.initialized)
                .write(item);
            self.initialized = self.initialized.unchecked_add(1);
        }
    }
}

impl<T> Drop for Guard<'_, T> {
    fn drop(&mut self) {
        // SAFETY: each successful push wrote one T before advancing initialized.
        unsafe {
            self.array_mut
                .get_unchecked_mut(..self.initialized)
                .assume_init_drop()
        };
    }
}

// Adapted from core::array::try_from_fn_erased (nightly-2026-11-19).
// On Continue the caller owns every constructed element. On Break or unwind
// the guard drops just the elements constructed by previous iterations.
pub fn try_from_fn_erased<R: Try>(
    buffer: &mut [MaybeUninit<R::Output>],
    mut generator: impl FnMut(usize) -> R,
) -> ControlFlow<R::Residual> {
    let mut guard = Guard {
        array_mut: buffer,
        initialized: 0,
    };
    #[rapx::loop_invariant(
        guard.initialized <= guard.array_mut.len(),
        Init(guard.array_mut.as_ptr(), R::Output, guard.initialized)
    )]
    while guard.initialized < guard.array_mut.len() {
        let item = generator(guard.initialized).branch()?;
        // SAFETY: the guard owns the slice, and its check above leaves room for one item.
        unsafe { guard.push_unchecked(item) };
    }
    mem::forget(guard);
    ControlFlow::Continue(())
}

// Negative control for the memory clause alone. With two uninitialized slots,
// reaching i == 2 leaves slot 1 unwritten. The function only writes memory.
pub fn fill_every_other_slot(buffer: &mut [MaybeUninit<u8>]) {
    let mut i = 0usize;
    #[rapx::loop_invariant(Init(buffer.as_ptr(), u8, i))]
    while i < buffer.len() {
        if i % 2 == 0 {
            buffer[i].write(7);
        }
        i += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::RefCell;
    use std::panic::{AssertUnwindSafe, catch_unwind};

    struct Tracked<'a>(usize, &'a RefCell<Vec<usize>>);

    impl Drop for Tracked<'_> {
        fn drop(&mut self) {
            self.1.borrow_mut().push(self.0);
        }
    }

    #[test]
    fn empty_skips_generator() {
        let result = try_from_fn_erased::<Result<u8, ()>>(&mut [], |_| panic!("empty slice"));
        assert_eq!(result, ControlFlow::Continue(()));
    }

    #[test]
    fn success_transfers_all_elements() {
        let dropped = RefCell::new(Vec::new());
        let mut buffer = [const { MaybeUninit::uninit() }; 3];
        let result = try_from_fn_erased(&mut buffer, |i| Ok::<_, ()>(Tracked(i, &dropped)));
        assert_eq!(result, ControlFlow::Continue(()));
        assert!(dropped.borrow().is_empty());
        for (i, slot) in buffer.into_iter().enumerate() {
            // SAFETY: Continue means the loop wrote all slots and disarmed the guard.
            let item = unsafe { slot.assume_init() };
            assert_eq!(item.0, i);
        }
        assert_eq!(*dropped.borrow(), [0, 1, 2]);
    }

    #[test]
    fn generator_error_drops_only_the_constructed_prefix() {
        for stop in [0, 2] {
            let mut calls = Vec::new();
            let dropped = RefCell::new(Vec::new());
            let mut buffer = [const { MaybeUninit::uninit() }; 4];
            let result = try_from_fn_erased(&mut buffer, |i| {
                calls.push(i);
                if i == stop {
                    Err(i)
                } else {
                    Ok(Tracked(i, &dropped))
                }
            });
            assert_eq!(result, ControlFlow::Break(Err(stop)));
            assert_eq!(calls, (0..=stop).collect::<Vec<_>>());
            assert_eq!(*dropped.borrow(), (0..stop).collect::<Vec<_>>());
        }
    }

    #[test]
    fn generator_panic_drops_only_the_constructed_prefix() {
        let dropped = RefCell::new(Vec::new());
        let mut buffer = [const { MaybeUninit::uninit() }; 4];
        let result = catch_unwind(AssertUnwindSafe(|| {
            try_from_fn_erased(&mut buffer, |i| {
                assert_ne!(i, 2, "generator panic");
                Ok::<_, ()>(Tracked(i, &dropped))
            })
        }));
        assert!(result.is_err());
        assert_eq!(*dropped.borrow(), [0, 1]);
    }
}
