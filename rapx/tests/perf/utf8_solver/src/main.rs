//! Byte values in the comments are hexadecimal. For example, `E4 B8 AD` encodes U+4E2D in UTF-8.
//! The boolean examples return `true` when the input passes UTF-8 validation.

#![allow(invalid_from_utf8)]

/// The ASCII bytes `41 42` decode to `"AB"`.
pub fn ascii() -> bool {
    let bytes = [b'A', b'B'];
    std::str::from_utf8(&bytes).is_ok()
}

/// The nine bytes encode three characters of different widths. The cent sign uses
/// `C2 A2`, U+4E2D uses `E4 B8 AD`, and the grinning face uses `F0 9F 98 80`.
pub fn multibyte() -> bool {
    let bytes = [0xc2, 0xa2, 0xe4, 0xb8, 0xad, 0xf0, 0x9f, 0x98, 0x80];
    std::str::from_utf8(&bytes).is_ok()
}

/// An empty byte slice decodes to the empty string.
pub fn empty() -> bool {
    let bytes: [u8; 0] = [];
    std::str::from_utf8(&bytes).is_ok()
}

/// The first eight bytes are ASCII, but the ninth byte (`FF`) makes the slice invalid.
/// This catches validators that examine only the first eight bytes.
pub fn ninth_byte_invalid() -> bool {
    let bytes = [b'A', b'A', b'A', b'A', b'A', b'A', b'A', b'A', 0xff];
    std::str::from_utf8(&bytes).is_ok()
}

/// The lead byte `E4` requires two continuation bytes. Only `B8` follows it,
/// so the sequence is incomplete. Appending `AD` would complete U+4E2D.
pub fn truncated() -> bool {
    let bytes = [0xe4, 0xb8];
    std::str::from_utf8(&bytes).is_ok()
}

/// `E0 80 80` is an overlong encoding of U+0000, which must be encoded as `00`.
/// The byte immediately following `E0` must be in `A0..=BF`.
pub fn overlong() -> bool {
    let bytes = [0xe0, 0x80, 0x80];
    std::str::from_utf8(&bytes).is_ok()
}

/// `ED A0 80` would encode U+D800, a surrogate code point forbidden in UTF-8.
/// After `ED`, the next byte must be in `80..=9F`.
pub fn surrogate() -> bool {
    let bytes = [0xed, 0xa0, 0x80];
    std::str::from_utf8(&bytes).is_ok()
}

/// `F4 90 80 80` would encode U+110000, beyond the Unicode limit of U+10FFFF.
/// The highest valid sequence is `F4 8F BF BF`.
pub fn out_of_unicode_range() -> bool {
    let bytes = [0xf4, 0x90, 0x80, 0x80];
    std::str::from_utf8(&bytes).is_ok()
}

/// The pointer `p` aliases `bytes[0]`. Writing `FF` through it replaces `41`,
/// so `from_utf8` reads an invalid byte.
pub fn alias_write() -> bool {
    let mut bytes = [b'A'];
    let p = bytes.as_mut_ptr();
    unsafe {
        *p = 0xff;
    }
    std::str::from_utf8(&bytes).is_ok()
}

/// Copying `a` into `b` gives each array its own storage. Setting `b[0]` to `FF`
/// leaves `a` unchanged, so it still decodes to `"A"`.
pub fn copied_array() -> bool {
    let a = [b'A'];
    let mut b = a;
    b[0] = 0xff;
    std::hint::black_box(b);
    std::str::from_utf8(&a).is_ok()
}

/// The slice shares storage with `bytes`. Writing `FF` to `slice[0]` also changes
/// `bytes[0]`, so validation of the original array fails.
pub fn write_through_slice_view() -> bool {
    let mut bytes = [b'A'];
    let p = bytes.as_mut_ptr();
    let slice = unsafe { std::slice::from_raw_parts_mut(p, 1) };
    slice[0] = 0xff;
    std::str::from_utf8(&bytes).is_ok()
}

/// Clearing the high bit with `x & 0x7F` maps every `u8` into the ASCII range
/// `00..=7F`. For example, `C1` becomes `41` (`A`).
pub fn symbolic_ascii(x: u8) -> bool {
    let bytes = [x & 0x7f];
    std::str::from_utf8(&bytes).is_ok()
}

/// Clearing only the low bit with `x & 0xFE` can yield either result.
/// For example, `41` becomes `40` (`@`), while `FF` becomes the invalid byte `FE`.
pub fn symbolic_mixed(x: u8) -> bool {
    let bytes = [x & 0xfe];
    std::str::from_utf8(&bytes).is_ok()
}

/// The caller supplies both the bytes and the length. A slice containing `41 42`
/// decodes to `"AB"`, while a slice containing only `FF` fails validation.
pub fn unknown_length(bytes: &[u8]) -> bool {
    std::str::from_utf8(bytes).is_ok()
}

/// The slice `bytes[..1]` contains only `41` (`A`). The trailing `FF` lies
/// outside the slice and does not affect validation.
pub fn prefix_slice() -> bool {
    let bytes = [b'A', 0xff];
    std::str::from_utf8(&bytes[..1]).is_ok()
}

/// All 257 bytes are ASCII, so validation succeeds at runtime.
/// A solver with a 256-byte limit reports `Unknown` for this input.
pub fn too_long() -> bool {
    let bytes = [b'A'; 257];
    std::str::from_utf8(&bytes).is_ok()
}

/// When `flag` is false, the byte stays `41` (`A`) and validation succeeds.
/// When `flag` is true, the write replaces it with `FF` and validation fails.
pub fn branched(flag: bool) -> bool {
    let mut bytes = [b'A'];
    if flag {
        bytes[0] = 0xff;
    }
    std::str::from_utf8(&bytes).is_ok()
}

/// Both paths produce one ASCII byte, so the call is valid for either flag.
pub fn branched_valid(flag: bool) -> bool {
    let mut bytes = [b'A'];
    if flag {
        bytes[0] = b'B';
    }
    std::str::from_utf8(&bytes).is_ok()
}

/// `String::from_utf8` takes ownership of the vector. The bytes `C2 A2` decode
/// to the cent sign, while a vector containing only `FF` fails validation.
pub fn owned_vec(bytes: Vec<u8>) -> bool {
    String::from_utf8(bytes).is_ok()
}

/// Writes ASCII digits from right to left in the given base, then appends the suffix to `output`.
fn foo_1(mut n: u128, base: usize, output: &mut String) {
    const BASE_64: &[u8; 64] = b"0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ@$";
    let mut s = [0u8; 128];
    let mut index = s.len();
    let base = base as u128;
    loop {
        index -= 1;
        s[index] = BASE_64[(n % base) as usize];
        n /= base;
        if n == 0 {
            break;
        }
    }
    output.push_str(std::str::from_utf8(&s[index..]).unwrap());
}

/// Like `foo_1`, with `0xFF` in place of `$` at index 63 of the lookup table.
/// For `n = 63` and `base = 64`, the first write stores `FF`, so `from_utf8` returns `Err`.
#[allow(dead_code)]
fn foo_1_1(mut n: u128, base: usize, output: &mut String) {
    const BASE_64: &[u8; 64] =
        b"0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ@\xFF";
    let mut s = [0u8; 128];
    let mut index = s.len();
    let base = base as u128;
    loop {
        index -= 1;
        s[index] = BASE_64[(n % base) as usize];
        n /= base;
        if n == 0 {
            break;
        }
    }
    output.push_str(std::str::from_utf8(&s[index..]).unwrap());
}

static CHARS: &[u8; 5] = b"12345";

/// Reads `33 34` from `CHARS` and appends a space (`20`), producing `"34 "`.
fn foo_2() -> String {
    let mut v = Vec::with_capacity(12);
    v.push(CHARS[2 as usize]);
    v.push(CHARS[3 as usize]);
    v.push(b' ');
    String::from_utf8_lossy(&v).to_string()
}

/// Uses `Vec::new()` instead of `Vec::with_capacity(12)`. The rest matches `foo_2`.
fn foo_2_vec_new() -> String {
    let mut v = Vec::new();
    v.push(CHARS[2 as usize]);
    v.push(CHARS[3 as usize]);
    v.push(b' ');
    String::from_utf8_lossy(&v).to_string()
}

/// Zero iterations leave `A` in the array. One or more iterations replace it with `B`.
/// The entire array is valid UTF-8 in either case.
pub fn loop_ascii(mut remaining: u8) -> bool {
    let mut bytes = [b'A'];
    while remaining > 0 {
        bytes[0] = b'B';
        remaining -= 1;
    }
    std::str::from_utf8(&bytes).is_ok()
}

/// Two iterations turn `FF FF` into `41 FF` and then `41 42` (`"AB"`) before validation.
pub fn loop_exactly_twice() -> bool {
    let mut bytes = [0xff; 2];
    let mut i = 0;
    loop {
        bytes[i] = b'A' + i as u8;
        i += 1;
        if i == 2 {
            break;
        }
    }
    std::str::from_utf8(&bytes).is_ok()
}

/// The subslice `bytes[1..3]` starts at offset one and decodes to `"BC"`.
pub fn middle_slice() -> bool {
    let bytes = [b'A', b'B', b'C'];
    std::str::from_utf8(&bytes[1..3]).is_ok()
}

// Run these assertions with `cargo run`. Each assertion checks the result for a concrete input.
// The program exits silently if all assertions pass.
fn main() {
    assert!(ascii());
    assert!(loop_ascii(0));
    assert!(loop_ascii(5));
    assert!(loop_exactly_twice());
    assert!(multibyte());
    assert!(empty());
    assert!(!ninth_byte_invalid());
    assert!(!truncated());
    assert!(!overlong());
    assert!(!surrogate());
    assert!(!out_of_unicode_range());
    assert!(!alias_write());
    assert!(copied_array());
    assert!(!write_through_slice_view());
    assert!(symbolic_ascii(0xff));
    assert!(symbolic_mixed(0x41));
    assert!(!symbolic_mixed(0xff));
    assert!(prefix_slice());
    assert!(middle_slice());
    assert!(!unknown_length(&[0xff]));
    assert!(!owned_vec(vec![0xff]));
    assert!(too_long());
    assert!(branched_valid(false));
    assert!(branched_valid(true));

    let mut output = String::new();
    foo_1(123, 10, &mut output);
    assert_eq!(output, "123");
    assert_eq!(foo_2(), "34 ");
    assert_eq!(foo_2_vec_new(), "34 ");
}
