#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

/// Needs only a non-null pointer: `assert_unchecked` is UB when `p` is null.
#[rapx::requires(NonNull(p))]
unsafe fn use_nonnull(p: *const u32) {
    unsafe { core::hint::assert_unchecked(!p.is_null()) }
}

unsafe trait Locate {
    /// The result is non-null when `p` is non-null.
    #[rapx::requires(Align(p, u32))]
    #[rapx::ensures(NonNull(return), when = NonNull(p))]
    unsafe fn locate(self, p: *const u32) -> *const u32;
}

pub struct Same;
pub struct Nulled;

#[rapx::verify]
unsafe impl Locate for Same {
    // Non-null only because `p` is: this needs the `when` premise.
    unsafe fn locate(self, p: *const u32) -> *const u32 {
        p
    }
}

#[rapx::verify]
unsafe impl Locate for Nulled {
    unsafe fn locate(self, _: *const u32) -> *const u32 {
        core::ptr::null()
    }
}

// Callers rely on the trait contract, not on the body. `Nulled` breaks the
// contract and its impl check reports it, so a caller result changes only
// with the premise: the promised `NonNull` makes the null result unreachable.

#[rapx::verify]
#[rapx::requires(NonNull(p))]
#[rapx::requires(Align(p, u32))]
pub unsafe fn caller_premise(p: *const u32) {
    let q = unsafe { Nulled.locate(p) };
    unsafe { use_nonnull(q) };
}

#[rapx::verify]
pub fn caller_from_ref(r: &u32) {
    let q = unsafe { Nulled.locate(r) };
    unsafe { use_nonnull(q) };
}

#[rapx::verify]
#[rapx::requires(Align(p, u32))]
pub unsafe fn caller_no_premise(p: *const u32) {
    let q = unsafe { Nulled.locate(p) };
    unsafe { use_nonnull(q) };
}

#[rapx::verify]
#[rapx::requires(NonNull(p))]
#[rapx::requires(Align(p, u32))]
pub unsafe fn caller_generic<I: Locate>(index: I, p: *const u32) {
    let q = unsafe { index.locate(p) };
    unsafe { use_nonnull(q) };
}

fn locate_inner(p: *const u32) -> *const u32 {
    unsafe { Nulled.locate(p) }
}

#[rapx::verify]
#[rapx::requires(NonNull(p))]
#[rapx::requires(Align(p, u32))]
pub unsafe fn caller_in_callee(p: *const u32) {
    let q = locate_inner(p);
    unsafe { use_nonnull(q) };
}

unsafe trait LocateAlways {
    #[rapx::requires(Align(p, u32))]
    #[rapx::ensures(NonNull(return))]
    unsafe fn locate(self, p: *const u32) -> *const u32;
}

pub struct SameAlways;

#[rapx::verify]
unsafe impl LocateAlways for SameAlways {
    // Without a premise, `p` may be null.
    unsafe fn locate(self, p: *const u32) -> *const u32 {
        p
    }
}

unsafe trait ReturnInWhen {
    #[rapx::requires(Align(p, u32))]
    #[rapx::ensures(NonNull(return), when = NonNull(return))]
    unsafe fn locate(self, p: *const u32) -> *const u32;
}

#[rapx::verify]
unsafe impl ReturnInWhen for Same {
    unsafe fn locate(self, p: *const u32) -> *const u32 {
        p
    }
}

#[rapx::verify]
#[rapx::requires(NonNull(p), when = NonNull(p))]
pub unsafe fn when_in_requires(p: *const u32) {
    unsafe { use_nonnull(p) };
}

unsafe trait View<T: ?Sized> {
    type Output: ?Sized;
    /// Like `SliceIndex::get_unchecked`: a safe reference gives a safe reference.
    #[rapx::requires(NonNull(slice))]
    #[rapx::ensures(Ptr2Ref(return, Self::Output), when = Ptr2Ref(slice, T))]
    unsafe fn view(self, slice: *const T) -> *const Self::Output;
}

pub struct Whole;

// `T` of the trait is `[U]` here, not the `U` of the impl.
#[rapx::verify]
unsafe impl<U> View<[U]> for Whole {
    type Output = [U];
    unsafe fn view(self, slice: *const [U]) -> *const [U] {
        slice
    }
}

// The aliasing part of `Ptr2Ref` is not a fact after the call: a `&mut`
// view made while a shared view of the same slice is live is still rejected.
#[rapx::verify]
pub fn mut_while_shared(v: &mut [u32]) -> u32 {
    let p = v as *mut [u32];
    let s: &[u32] = unsafe { &*p };
    let q = unsafe { Whole.view(p) } as *mut [u32];
    let m = unsafe { &mut *q };
    m[0] = 1;
    s[0]
}
