#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(unused_variables)]

#[rapx::verify]
#[rapx::requires(InBound(s, i))]
pub unsafe fn index(s: &[u8], i: usize) {}

#[rapx::verify]
#[rapx::requires(InBound::<T>(p))]
pub unsafe fn ptr<T>(p: *const T) {}

#[rapx::verify]
#[rapx::requires(Allocated::<u32>(p, allocator = Global))]
pub unsafe fn alloc(p: *const u32) {}

// T is visible in both the type and value namespaces.
#[allow(non_snake_case)]
#[rapx::verify]
#[rapx::requires(InBound::<T>(s))]
pub unsafe fn ambiguous<T>(s: &[u8], T: usize) {}

#[rapx::verify]
#[rapx::requires(raw.addr() != 0)]
#[rapx::requires(raw.addr() % align_of(u16) == 0)]
#[rapx::requires(n <= 42)]
#[rapx::requires(NonNull(mem(slot)))]
pub unsafe fn inline(raw: *const u16, n: usize, slot: *const *const u16) {}
