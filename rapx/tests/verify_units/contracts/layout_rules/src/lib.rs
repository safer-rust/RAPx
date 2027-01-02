#![feature(register_tool)]
#![register_tool(rapx)]

#[rapx::requires(ValidTransmute::<T, U>())]
unsafe fn expect_transmute<T, U>() {}

#[rapx::verify]
pub fn same_width() {
    unsafe { expect_transmute::<u32, f32>() }
}

#[rapx::verify]
pub fn wrong_width() {
    unsafe { expect_transmute::<u8, u32>() }
}

#[rapx::verify]
pub fn from_zst() {
    unsafe { expect_transmute::<(), u32>() }
}

#[rapx::verify]
pub fn unknown_width<T>() {
    unsafe { expect_transmute::<T, u32>() }
}

#[rapx::verify]
pub fn invalid_bits() {
    unsafe { expect_transmute::<u8, bool>() }
}

#[rapx::requires(NoPadding::<T>())]
unsafe fn expect_dense<T>() {}

#[repr(C)]
struct Padded(u8, u32);

#[rapx::verify]
pub fn empty_array() {
    unsafe { expect_dense::<[Padded; 0]>() }
}

#[rapx::verify]
pub fn nested_padding() {
    unsafe { expect_dense::<(Padded, u32)>() }
}

#[rapx::requires(Size::<[u16; 3]>(6))]
unsafe fn expect_array_size() {}

#[rapx::verify]
pub fn literal_array_size() {
    unsafe { expect_array_size() }
}

#[rapx::requires(Size::<[u16; 3]>(0))]
unsafe fn expect_zero_size() {}

#[rapx::verify]
pub fn wrong_array_size() {
    unsafe { expect_zero_size() }
}

#[rapx::requires(Size::<[T; N]>(6))]
unsafe fn expect_generic_size<T, const N: usize>() {}

#[rapx::verify]
pub fn generic_array_size() {
    unsafe { expect_generic_size::<u16, 3>() }
}

#[rapx::verify]
pub fn wrong_generic_array_size() {
    unsafe { expect_generic_size::<u16, 2>() }
}

// Only the prefix has a static layout. The full size depends on tail metadata.
#[repr(C)]
struct WithTail<T: ?Sized> {
    prefix: u32,
    tail: T,
}

#[rapx::requires(SubsliceTransmute::<[T], [u8]>())]
unsafe fn expect_split<T: ?Sized>() {}

#[rapx::verify]
pub fn unsized_tail() {
    unsafe { expect_split::<WithTail<[u8]>>() }
}

#[rapx::verify]
pub fn sized_tail() {
    unsafe { expect_split::<WithTail<[u8; 4]>>() }
}
