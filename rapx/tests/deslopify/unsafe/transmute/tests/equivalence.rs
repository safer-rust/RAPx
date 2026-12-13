use deslopify_unsafe_transmute::*;

#[test]
fn integer_bytes_preserve_native_representation() {
    macro_rules! check {
        ($ty:ty, $from:ident, $to:ident) => {
            for value in [0 as $ty, 1 as $ty, <$ty>::MIN, <$ty>::MAX] {
                let bytes = <$ty>::to_ne_bytes(value);
                assert_eq!($to(value), bytes);
                assert_eq!($from(bytes), <$ty>::from_ne_bytes(bytes));
            }
        };
    }
    check!(u8, u8_from_bytes, u8_to_bytes);
    check!(i8, i8_from_bytes, i8_to_bytes);
    check!(u16, u16_from_bytes, u16_to_bytes);
    check!(i16, i16_from_bytes, i16_to_bytes);
    check!(u32, u32_from_bytes, u32_to_bytes);
    check!(i32, i32_from_bytes, i32_to_bytes);
    check!(u64, u64_from_bytes, u64_to_bytes);
    check!(i64, i64_from_bytes, i64_to_bytes);
    check!(u128, u128_from_bytes, u128_to_bytes);
    check!(i128, i128_from_bytes, i128_to_bytes);
    check!(usize, usize_from_bytes, usize_to_bytes);
    check!(isize, isize_from_bytes, isize_to_bytes);
}

#[test]
fn float_bits_preserve_nan_payloads_and_signed_zero() {
    for bits in [
        0,
        1,
        0x80000000,
        0x3f800000,
        0x7f800000,
        0x7fc00001,
        0xffa12345,
        u32::MAX,
    ] {
        let value = f32::from_bits(bits);
        assert_eq!(f32_to_u32(value), f32::to_bits(value));
        assert_eq!(u32_to_f32(bits).to_bits(), bits);
        assert_eq!(f32_to_bytes(value), f32::to_ne_bytes(value));
        let bytes = bits.to_ne_bytes();
        assert_eq!(
            f32_from_bytes(bytes).to_bits(),
            f32::from_ne_bytes(bytes).to_bits()
        );
    }
    for bits in [
        0,
        1,
        0x8000000000000000,
        0x3ff0000000000000,
        0x7ff0000000000000,
        0x7ff8000000000001,
        0xfff123456789abcd,
        u64::MAX,
    ] {
        let value = f64::from_bits(bits);
        assert_eq!(f64_to_u64(value), f64::to_bits(value));
        assert_eq!(u64_to_f64(bits).to_bits(), bits);
        assert_eq!(f64_to_bytes(value), f64::to_ne_bytes(value));
        let bytes = bits.to_ne_bytes();
        assert_eq!(
            f64_from_bytes(bytes).to_bits(),
            f64::from_ne_bytes(bytes).to_bits()
        );
    }
}

#[test]
fn qualified_calls_preserve_type_context() {
    const SAFE_BITS: u32 = ::core::primitive::f32::to_bits(1.0);
    assert_eq!(literal(), ::core::primitive::f32::to_bits(1.0));
    assert_eq!(CONST_BITS, SAFE_BITS);
    assert_eq!(alias(-0.0), ::core::primitive::f64::to_bits(-0.0));
    assert_eq!(closure(-0.0), ::core::primitive::f32::to_bits(-0.0));
}
