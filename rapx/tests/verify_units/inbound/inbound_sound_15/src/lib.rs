#![feature(register_tool, core_intrinsics)]
#![register_tool(rapx)]
#![allow(internal_features)]

use std::mem::MaybeUninit;

// Called from a generic function, this runs on its generic body, so the types
// of the cast are `Src` and `Dst`. Core's own `assume_init` casts in such a
// callee.
#[rapx::requires(Init::<Dst>(src))]
unsafe fn cast<Src, Dst>(src: Src) -> Dst {
    unsafe { core::intrinsics::transmute_unchecked(src) }
}

// The pointers are written into a `MaybeUninit` array one by one, the way
// `get_disjoint_unchecked_mut` writes its references. `assume_init` keeps the
// written elements, so `a[1]` is still `p + 1` and may move 3 more elements.
#[rapx::verify]
pub fn sound_written_pointer_array(s: &mut [u32; 4]) -> *mut u32 {
    let p: *mut u32 = s.as_mut_ptr();
    let mut arr: MaybeUninit<[*mut u32; 2]> = MaybeUninit::uninit();
    let q = arr.as_mut_ptr().cast::<*mut u32>();
    unsafe {
        q.write(p);
        q.add(1).write(p.add(1));
        let a = arr.assume_init();
        a[1].add(3)
    }
}

// The same in a generic function, with the cast in a generic callee.
#[rapx::verify]
pub fn sound_pointer_array_cast_in_callee<T>(s: &mut [T; 4]) -> *mut T {
    let p: *mut T = s.as_mut_ptr();
    let mut arr: MaybeUninit<[*mut T; 2]> = MaybeUninit::uninit();
    let q = arr.as_mut_ptr().cast::<*mut T>();
    unsafe {
        q.write(p);
        q.add(1).write(p.add(1));
        let a: [*mut T; 2] = cast(arr);
        a[1].add(3)
    }
}
