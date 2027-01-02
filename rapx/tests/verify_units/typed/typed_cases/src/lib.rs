#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

use core::mem::MaybeUninit;

#[repr(C)]
pub struct Pair {
    head: u32,
    tail: u64,
}

#[repr(u8)]
pub enum Tiny {
    Zero = 0,
    One = 1,
}

#[rapx::requires(Typed::<u32>(_ptr), kind = "precond")]
unsafe fn require_typed_u32(_ptr: *const u32) {}

#[rapx::requires(Typed::<bool>(_ptr), kind = "precond")]
unsafe fn require_typed_bool(_ptr: *const bool) {}

#[rapx::requires(Typed::<char>(_ptr), kind = "precond")]
unsafe fn require_typed_char(_ptr: *const char) {}

#[rapx::requires(Typed::<T>(_ptr), kind = "precond")]
unsafe fn require_typed_t<T>(_ptr: *const T) {}

#[rapx::requires(Typed::<Tiny>(_ptr), kind = "precond")]
unsafe fn require_typed_tiny(_ptr: *const Tiny) {}

// SOUND: a raw pointer derived from `&u32` keeps the original pointee type.
#[rapx::verify]
pub fn sound_reference_source(value: &u32) {
    let ptr = value as *const u32;
    unsafe {
        require_typed_u32(ptr);
    }
}

// SOUND: an in-bounds element pointer from `&[u32]` preserves the element type.
#[rapx::verify]
pub fn sound_slice_element_source(data: &[u32], index: usize) {
    if index < data.len() {
        let ptr = unsafe { data.as_ptr().add(index) };
        unsafe {
            require_typed_u32(ptr);
        }
    }
}

// SOUND: a `repr(C)` field pointer has the field's declared type.
#[rapx::verify]
pub fn sound_repr_c_field_source(pair: &Pair) {
    let ptr = &pair.head as *const u32;
    unsafe {
        require_typed_u32(ptr);
    }
}

// SOUND: generic typed provenance should instantiate `T` at the callsite.
#[rapx::verify]
pub fn sound_generic_reference_source<T>(value: &T) {
    let ptr = value as *const T;
    unsafe {
        require_typed_t::<T>(ptr);
    }
}

// SOUND: every branch selects a pointer to initialized `u32` storage.
#[rapx::verify]
pub fn sound_branch_all_sources_typed(left: &u32, right: &u32, choose_left: bool) {
    let ptr = if choose_left {
        left as *const u32
    } else {
        right as *const u32
    };
    unsafe {
        require_typed_u32(ptr);
    }
}

// SOUND: the SCC changes the source pointer, but all loop-carried sources are `u32`.
#[rapx::verify]
pub fn sound_scc_preserves_typed_source(left: &u32, right: &u32, mut rounds: usize) {
    let mut ptr = left as *const u32;
    while rounds > 0 {
        ptr = if rounds % 2 == 0 {
            left as *const u32
        } else {
            right as *const u32
        };
        rounds -= 1;
    }
    unsafe {
        require_typed_u32(ptr);
    }
}

// SOUND: after a write, the `MaybeUninit<u32>` storage contains a `u32` value.
#[rapx::verify]
pub fn sound_maybeuninit_after_write(value: u32) {
    let mut slot = MaybeUninit::<u32>::uninit();
    let ptr = slot.as_mut_ptr();
    unsafe {
        ptr.write(value);
        require_typed_u32(ptr);
    }
}

// SOUND: `new` initializes the inner `u32`; `as_ptr` only exposes its address.
#[rapx::verify]
pub fn sound_maybeuninit_new_as_ptr(value: u32) {
    let slot = MaybeUninit::new(value);
    unsafe { require_typed_u32(slot.as_ptr()) }
}

// SOUND: `align_to::<u32>` keeps the middle view typed as `u32` when source and target match.
#[rapx::verify]
pub fn sound_align_to_same_type(data: &[u32]) -> usize {
    let (_, middle, _) = unsafe { data.align_to::<u32>() };
    middle.len()
}

// UNSOUND: arbitrary `u8` bytes are not typed as `u32` merely because they are cast.
#[rapx::verify]
pub fn unsound_u8_bytes_as_u32(bytes: &[u8; 4]) {
    let ptr = bytes.as_ptr() as *const u32;
    unsafe {
        require_typed_u32(ptr);
    }
}

// UNSOUND: a `u16` slice cannot be reinterpreted as `u32` without a typed transmute proof.
#[rapx::verify]
pub fn unsound_u16_slice_as_u32(data: &[u16]) {
    if !data.is_empty() {
        let ptr = data.as_ptr() as *const u32;
        unsafe {
            require_typed_u32(ptr);
        }
    }
}

// UNSOUND: uninitialized storage is not a typed `u32` value yet.
#[rapx::verify]
pub fn unsound_uninit_memory_as_u32() {
    let slot = MaybeUninit::<u32>::uninit();
    let ptr = slot.as_ptr();
    unsafe {
        require_typed_u32(ptr);
    }
}

// UNSOUND: the byte value `2` is not a valid `bool`.
#[rapx::verify]
pub fn unsound_invalid_bool_bits() {
    let byte = 2_u8;
    let ptr = &byte as *const u8 as *const bool;
    unsafe {
        require_typed_bool(ptr);
    }
}

// UNSOUND: surrogate code point bits are not a valid Rust `char`.
#[rapx::verify]
pub fn unsound_invalid_char_bits() {
    let raw = 0xD800_u32;
    let ptr = &raw as *const u32 as *const char;
    unsafe {
        require_typed_char(ptr);
    }
}

// UNSOUND: `3_u8` is not a valid discriminant for `Tiny`.
#[rapx::verify]
pub fn unsound_invalid_enum_discriminant() {
    let byte = 3_u8;
    let ptr = &byte as *const u8 as *const Tiny;
    unsafe {
        require_typed_tiny(ptr);
    }
}

// UNSOUND: one branch can select storage whose dynamic type is only bytes.
#[rapx::verify]
pub fn unsound_branch_selects_untyped_source(good: &u32, bytes: &[u8; 4], choose_good: bool) {
    let ptr = if choose_good {
        good as *const u32
    } else {
        bytes.as_ptr() as *const u32
    };
    unsafe {
        require_typed_u32(ptr);
    }
}

// UNSOUND: the SCC may overwrite a typed source with byte storage.
#[rapx::verify]
pub fn unsound_scc_overwrites_with_untyped_source(good: &u32, bytes: &[u8; 4], mut rounds: usize) {
    let mut ptr = good as *const u32;
    while rounds > 0 {
        ptr = if rounds % 2 == 0 {
            good as *const u32
        } else {
            bytes.as_ptr() as *const u32
        };
        rounds -= 1;
    }
    unsafe {
        require_typed_u32(ptr);
    }
}

// Use byte pointers so a cast to the expected type cannot supply layout evidence.
#[rapx::requires(Typed::<char>(_ptr), kind = "precond")]
unsafe fn require_char_field(_ptr: *const u8) {}

#[repr(C)]
pub struct Padded {
    tag: u8,
    value: char,
    next: u32,
}

pub struct Reordered {
    value: char,
    tag: u64,
}

#[repr(C)]
pub struct WithZst {
    prefix: u32,
    marker: (),
    value: char,
}

#[rapx::verify]
pub fn padded_field(value: &Padded) {
    let ptr = (&raw const value.value).cast::<u8>();
    unsafe { require_char_field(ptr) }
}

#[rapx::verify]
pub fn reordered_field(value: &Reordered) {
    let ptr = (&raw const value.value).cast::<u8>();
    unsafe { require_char_field(ptr) }
}

#[rapx::verify]
pub fn field_after_zst(value: &WithZst) {
    let ptr = (&raw const value.value).cast::<u8>();
    unsafe { require_char_field(ptr) }
}

#[rapx::requires(Typed::<char>(_ptr, 2), kind = "precond")]
unsafe fn require_two_chars(_ptr: *const u8) {}

#[rapx::verify]
pub fn padded_range(value: &Padded) {
    // The second element fits in the allocation but may be an invalid char.
    let ptr = (&raw const value.value).cast::<u8>();
    unsafe { require_two_chars(ptr) }
}

#[rapx::verify]
pub fn char_array_range(values: &[char; 2]) {
    unsafe { require_two_chars(values.as_ptr().cast()) }
}

#[repr(C)]
pub union Choice {
    flag: bool,
    tag: u8,
}

#[rapx::requires(Typed::<bool>(_ptr), kind = "precond")]
unsafe fn require_bool_field(_ptr: *const u8) {}

#[rapx::verify]
pub fn union_view(choice: &Choice) {
    // Both fields start at offset zero. The tag may contain any byte.
    unsafe { require_bool_field((choice as *const Choice).cast()) }
}

#[repr(C)]
pub struct Adjacent {
    first: char,
    second: char,
}

#[rapx::verify]
pub fn adjacent_chars(value: &Adjacent) {
    unsafe { require_two_chars((&raw const value.first).cast()) }
}

#[rapx::requires(Typed::<bool>(_ptr, 2), kind = "precond")]
unsafe fn require_two_bools(_ptr: *const u8) {}

#[rapx::verify]
pub fn single_write_for_pair(bytes: &mut [u8; 2], flag: bool) {
    let ptr = bytes.as_mut_ptr();
    unsafe {
        ptr.cast::<bool>().write(flag);
        require_two_bools(ptr);
    }
}

#[rapx::requires(Typed::<bool>(_ptr, n), kind = "precond")]
unsafe fn require_bools(_ptr: *const u8, n: usize) {
    let _ = n;
}

#[rapx::verify]
pub fn empty_range(bytes: &[u8; 2]) {
    unsafe { require_bools(bytes.as_ptr(), 0) }
}

#[rapx::verify]
pub fn constrained_empty(bytes: &[u8; 2], n: usize) {
    if n == 0 {
        unsafe { require_bools(bytes.as_ptr(), n) }
    }
}

#[repr(C)]
pub struct Flag {
    first: bool,
    tag: u8,
}

#[rapx::verify]
pub fn constrained_field(pair: &Flag, n: usize) {
    if n == 1 {
        unsafe { require_bools((&raw const pair.first).cast(), n) }
    }
}

#[rapx::verify]
pub fn constrained_write(bytes: &mut [u8; 2], flag: bool, n: usize) {
    if n == 1 {
        let ptr = bytes.as_mut_ptr();
        unsafe {
            ptr.cast::<bool>().write(flag);
            require_bools(ptr, n);
        }
    }
}

#[rapx::verify]
pub fn unknown_range(pair: &Flag, n: usize) {
    if n <= 2 {
        unsafe { require_bools((&raw const pair.first).cast(), n) }
    }
}

#[rapx::requires(Typed::<char>(_ptr, n), kind = "precond")]
unsafe fn require_chars(_ptr: *const u8, n: usize) {
    let _ = n;
}

#[rapx::verify]
pub fn constrained_adjacent(pair: &Adjacent, n: usize) {
    if n == 2 {
        unsafe { require_chars((&raw const pair.first).cast(), n) }
    }
}

#[rapx::verify]
pub fn literal_overflow(value: &bool) {
    unsafe { require_two_bools((value as *const bool).cast()) }
}

#[rapx::verify]
pub fn constrained_overflow(value: &bool, n: usize) {
    if n == 2 {
        unsafe { require_bools((value as *const bool).cast(), n) }
    }
}

#[rapx::verify]
pub fn lower_bound_overflow(value: &bool, n: usize) {
    if n >= 2 {
        unsafe { require_bools((value as *const bool).cast(), n) }
    }
}

#[rapx::verify]
pub fn ambiguous_extent(value: &bool, n: usize) {
    unsafe { require_bools((value as *const bool).cast(), n) }
}

#[rapx::verify]
pub fn bounded_extent(values: &[bool; 2], n: usize) {
    if n <= 2 {
        unsafe { require_bools(values.as_ptr().cast(), n) }
    }
}

#[rapx::verify]
pub fn array_overflow(values: &[bool; 2]) {
    unsafe { require_bools(values.as_ptr().cast(), 3) }
}

#[repr(C)]
pub struct WrappedFlags {
    first: core::mem::ManuallyDrop<bool>,
    second: core::cell::UnsafeCell<bool>,
}

#[rapx::verify]
pub fn manually_drop_field(flags: &WrappedFlags) {
    unsafe { require_bool_field((&raw const flags.first).cast()) }
}

#[rapx::verify]
pub fn unsafe_cell_field(flags: &WrappedFlags) {
    unsafe { require_bool_field((&raw const flags.second).cast()) }
}

#[rapx::verify]
pub fn wrapped_range(flags: &WrappedFlags) {
    unsafe { require_two_bools((&raw const flags.first).cast()) }
}
