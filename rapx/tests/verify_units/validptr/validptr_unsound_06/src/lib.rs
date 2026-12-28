#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

// Regression for https://github.com/safer-rust/RAPx/issues/337

// 256_u16 as u8 is zero, selecting the out-of-bounds read.
#[rapx::verify]
pub fn unsound_narrow_cast_selects_out_of_bounds_read() -> u8 {
    let source: u16 = 256;
    let offset = source as u8;
    let data = [7u8; 1];
    let ptr = data.as_ptr();

    unsafe {
        if offset == 0 {
            ptr.add(1).read()
        } else {
            ptr.read()
        }
    }
}

// With n = -3, division truncates toward zero to -1 and selects the one-past read.
#[rapx::verify]
pub fn unsound_signed_division_selects_out_of_bounds_read(n: i32) -> u8 {
    if n != -3 {
        return 0;
    }
    let data = [7u8];
    let p = data.as_ptr();
    let q = n / 2;
    unsafe { if q == -1 { p.add(1).read() } else { p.read() } }
}

// With n = 0, !n is 255 for u8 and selects the one-past read.
#[rapx::verify]
pub fn unsound_unsigned_not_selects_out_of_bounds_read(n: u8) -> u8 {
    if n != 0 {
        return 0;
    }
    let data = [7u8];
    let p = data.as_ptr();
    let q = !n;
    unsafe { if q == 255 { p.add(1).read() } else { p.read() } }
}
