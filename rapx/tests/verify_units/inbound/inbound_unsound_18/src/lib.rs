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

// `a[1]` is `p + 1`, so 4 more elements end past the array.
#[rapx::verify]
pub fn unsound_written_pointer_array(s: &mut [u32; 4]) -> *mut u32 {
    let p: *mut u32 = s.as_mut_ptr();
    let mut arr: MaybeUninit<[*mut u32; 2]> = MaybeUninit::uninit();
    let q = arr.as_mut_ptr().cast::<*mut u32>();
    unsafe {
        q.write(p);
        q.add(1).write(p.add(1));
        let a = arr.assume_init();
        a[1].add(4)
    }
}

// The same in a generic function, with the cast in a generic callee.
#[rapx::verify]
pub fn unsound_pointer_array_cast_in_callee<T>(s: &mut [T; 4]) -> *mut T {
    let p: *mut T = s.as_mut_ptr();
    let mut arr: MaybeUninit<[*mut T; 2]> = MaybeUninit::uninit();
    let q = arr.as_mut_ptr().cast::<*mut T>();
    unsafe {
        q.write(p);
        q.add(1).write(p.add(1));
        let a: [*mut T; 2] = cast(arr);
        a[1].add(4)
    }
}
