#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

#[rapx::requires(NonNull(_ptr), kind = "precond")]
unsafe fn require_nonnull(_ptr: *const u8) {}

// A single-implementor trait: its only impl returns a provably non-null pointer.
pub trait SingleSource {
    fn ptr(&self) -> *const u8;
}

struct Dangling;

impl SingleSource for Dangling {
    fn ptr(&self) -> *const u8 {
        std::ptr::NonNull::<u8>::dangling().as_ptr()
    }
}

// An open trait with both null and non-null implementations.
pub trait MultiSource {
    fn ptr(&self) -> *const u8;
}

struct Da;
struct Db;
struct Dc;
struct Dd;

impl MultiSource for Da {
    fn ptr(&self) -> *const u8 {
        std::ptr::NonNull::<u8>::dangling().as_ptr()
    }
}

impl MultiSource for Db {
    fn ptr(&self) -> *const u8 {
        std::ptr::NonNull::<u8>::dangling().as_ptr()
    }
}

impl MultiSource for Dc {
    fn ptr(&self) -> *const u8 {
        std::ptr::NonNull::<u8>::dangling().as_ptr()
    }
}

impl MultiSource for Dd {
    fn ptr(&self) -> *const u8 {
        std::ptr::null()
    }
}

// The sole known implementation cannot establish a generic guarantee.
#[rapx::verify]
pub fn single_impl(x: &dyn SingleSource) {
    let p = x.ptr();
    unsafe {
        require_nonnull(p);
    }
}

#[rapx::verify]
pub fn multi_impl(x: &dyn MultiSource) {
    let p = x.ptr();
    unsafe {
        require_nonnull(p);
    }
}

pub trait TypedSource<T> {
    fn ptr(&self) -> *const u8;
}

struct Typed;

impl TypedSource<u8> for Typed {
    fn ptr(&self) -> *const u8 {
        std::ptr::NonNull::<u8>::dangling().as_ptr()
    }
}

impl TypedSource<u16> for Typed {
    fn ptr(&self) -> *const u8 {
        std::ptr::null()
    }
}

#[rapx::verify]
pub fn typed_trait_argument(x: &dyn TypedSource<u8>) {
    unsafe { require_nonnull(x.ptr()) }
}

pub trait DefaultSource {
    fn ptr(&self) -> *const u8 {
        std::ptr::NonNull::<u8>::dangling().as_ptr()
    }
}

struct DefaultImpl;
impl DefaultSource for DefaultImpl {}

#[rapx::verify]
pub fn default_method_dispatch(x: &dyn DefaultSource) {
    unsafe { require_nonnull(x.ptr()) }
}

pub trait UnresolvedDefault {
    fn ptr(&self) -> *const u8 {
        std::ptr::NonNull::<u8>::dangling().as_ptr()
    }
}

#[rapx::verify]
pub fn unresolved_default_dispatch<T: UnresolvedDefault>(x: &T) {
    unsafe { require_nonnull(x.ptr()) }
}
