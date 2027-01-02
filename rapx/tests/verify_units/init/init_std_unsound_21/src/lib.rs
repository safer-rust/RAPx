#![feature(register_tool)]
#![register_tool(rapx)]

use std::mem::MaybeUninit;

// The allocation covers index 4, but the input guarantees only three initialized elements.
#[rapx::verify]
pub fn param_spare_read(v: Vec<u32>) -> u32 {
    assert!(v.len() == 3);
    assert!(v.capacity() >= 5);
    unsafe { core::ptr::read(v.as_ptr().add(4)) }
}

// String also has allocated spare capacity beyond its initialized byte prefix.
#[rapx::verify]
pub fn string_spare_read(s: String) -> u8 {
    assert!(s.len() == 3);
    assert!(s.capacity() >= 5);
    unsafe { core::ptr::read(s.as_ptr().add(4)) }
}

#[rapx::verify]
pub fn mut_vec_spare_read(v: &mut Vec<u32>) -> u32 {
    assert!(v.len() == 3);
    assert!(v.capacity() >= 5);
    unsafe { core::ptr::read(v.as_ptr().add(4)) }
}

#[rapx::verify]
pub fn mut_string_spare_read(s: &mut String) -> u8 {
    assert!(s.len() == 3);
    assert!(s.capacity() >= 5);
    unsafe { core::ptr::read(s.as_ptr().add(4)) }
}

#[rapx::verify]
pub fn shared_vec_spare_read(v: &Vec<u32>) -> u32 {
    assert!(v.len() == 3);
    assert!(v.capacity() >= 5);
    unsafe { core::ptr::read(v.as_ptr().add(4)) }
}

#[rapx::verify]
pub fn shared_string_spare_read(s: &String) -> u8 {
    assert!(s.len() == 3);
    assert!(s.capacity() >= 5);
    unsafe { core::ptr::read(s.as_ptr().add(4)) }
}

// Deliberately declare Init before Allocated; their order must not change the result.
#[rapx::invariant(NonNull(ptr))]
#[rapx::invariant(Init::<u32>(ptr, len))]
#[rapx::invariant(Allocated::<u32>(ptr, cap))]
#[rapx::invariant(Align::<u32>(ptr))]
#[rapx::invariant(Owning(ptr))]
pub struct MyVec {
    ptr: *const u32,
    len: usize,
    cap: usize,
}

#[rapx::verify]
pub fn my_vec_spare_read(v: MyVec) -> u32 {
    assert!(v.len == 3);
    assert!(v.cap >= 5);
    unsafe { core::ptr::read(v.ptr.add(4)) }
}

#[rapx::verify]
pub fn my_vec_mut_ref_spare_read(v: &mut MyVec) -> u32 {
    assert!(v.len == 3);
    assert!(v.cap >= 5);
    unsafe { core::ptr::read(v.ptr.add(4)) }
}

#[rapx::verify]
pub fn my_vec_shared_ref_spare_read(v: &MyVec) -> u32 {
    assert!(v.len == 3);
    assert!(v.cap >= 5);
    unsafe { core::ptr::read(v.ptr.add(4)) }
}

pub struct MyVecHolder {
    inner: MyVec,
}

#[rapx::verify]
pub fn nested_my_vec_spare_read(holder: MyVecHolder) -> u32 {
    assert!(holder.inner.len == 3);
    assert!(holder.inner.cap >= 5);
    unsafe { core::ptr::read(holder.inner.ptr.add(4)) }
}

#[rapx::verify]
pub fn referenced_holder_spare_read(holder: &MyVecHolder) -> u32 {
    assert!(holder.inner.len == 3);
    assert!(holder.inner.cap >= 5);
    unsafe { core::ptr::read(holder.inner.ptr.add(4)) }
}

#[rapx::verify]
pub fn boxed_holder_spare_read(holder: Box<MyVecHolder>) -> u32 {
    assert!(holder.inner.len == 3);
    assert!(holder.inner.cap >= 5);
    unsafe { core::ptr::read(holder.inner.ptr.add(4)) }
}

#[rapx::verify]
pub fn boxed_my_vec_spare_read(v: Box<MyVec>) -> u32 {
    assert!(v.len == 3);
    assert!(v.cap >= 5);
    unsafe { core::ptr::read(v.ptr.add(4)) }
}

#[rapx::invariant(Init::<u8>(data, used))]
#[rapx::invariant(Allocated::<u8>(data, slots))]
#[rapx::invariant(NonNull(data))]
#[rapx::invariant(Align::<u8>(data))]
pub struct PacketBuffer {
    slots: usize,
    data: *const u8,
    used: usize,
}

#[rapx::verify]
pub fn boxed_packet_spare_read(v: Box<PacketBuffer>) -> u8 {
    assert!(v.used == 2);
    assert!(v.slots >= 4);
    unsafe { core::ptr::read(v.data.add(3)) }
}

#[rapx::verify]
pub fn nonnull_packet_without_contract(v: core::ptr::NonNull<PacketBuffer>) -> u8 {
    let buffer = unsafe { v.as_ref() };
    assert!(buffer.used == 2);
    assert!(buffer.slots >= 4);
    unsafe { core::ptr::read(buffer.data.add(3)) }
}

#[rapx::verify]
pub fn my_vec_initialized_read(v: MyVec) -> u32 {
    assert!(v.len == 3);
    assert!(v.cap >= 5);
    unsafe { core::ptr::read(v.ptr.add(2)) }
}

#[rapx::verify]
pub fn my_vec_full_capacity_read(v: MyVec) -> u32 {
    assert!(v.len == 5);
    assert!(v.cap == 5);
    unsafe { core::ptr::read(v.ptr.add(4)) }
}

#[rapx::verify]
#[rapx::requires(Init::<u32>(p, 1))]
#[rapx::requires(ValidPtr::<u32>(p, 2))]
#[rapx::requires(Align::<u32>(p))]
pub unsafe fn init_before_range(p: *const u32) -> u32 {
    unsafe { core::ptr::read(p.add(1)) }
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 2))]
#[rapx::requires(Align::<u32>(p))]
#[rapx::requires(Init::<u32>(p, 1))]
pub unsafe fn init_after_range(p: *const u32) -> u32 {
    unsafe { core::ptr::read(p.add(1)) }
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 2))]
#[rapx::requires(Align::<u32>(p))]
#[rapx::requires(Owning(p))]
pub unsafe fn ownership_without_init(p: *mut u32) -> u32 {
    unsafe { core::ptr::read(p.add(1)) }
}

#[rapx::verify]
pub fn read_partial() {
    let mut a = [0u32; 2];
    unsafe {
        let p = a.as_mut_ptr();
        let s = MaybeUninit::<u32>::uninit();
        std::ptr::copy(s.as_ptr(), p, 1);
        std::ptr::read(p.add(1));
    }
}
#[rapx::verify]
pub fn read_changed() {
    let mut a = [0u32; 2];
    unsafe {
        let p = a.as_mut_ptr();
        let s = MaybeUninit::<u32>::uninit();
        std::ptr::copy(s.as_ptr(), p, 1);
        std::ptr::read(p);
    }
}

#[rapx::verify]
pub fn restored() {
    let mut values = [1u32; 2];
    unsafe {
        let ptr = values.as_mut_ptr();
        let empty = MaybeUninit::<u32>::uninit();
        std::ptr::copy(empty.as_ptr(), ptr, 1);
        ptr.write(7);
        std::ptr::read(ptr);
    }
}
#[rapx::verify]
pub fn partial_restore() {
    let mut values = [1u32; 2];
    unsafe {
        let ptr = values.as_mut_ptr();
        let empty = MaybeUninit::<u32>::uninit();
        std::ptr::copy(empty.as_ptr(), ptr, 1);
        ptr.cast::<u8>().write(7);
        std::ptr::read(ptr);
    }
}
#[rapx::verify]
pub fn symbolic_unaffected(i: usize) {
    if i < 3 {
        let mut values = [1u32; 4];
        unsafe {
            let ptr = values.as_mut_ptr();
            let empty = MaybeUninit::<u32>::uninit();
            std::ptr::copy(empty.as_ptr(), ptr.add(i), 1);
            std::ptr::read(ptr.add(3));
        }
    }
}
