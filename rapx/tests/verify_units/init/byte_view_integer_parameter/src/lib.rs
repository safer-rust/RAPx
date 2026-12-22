#![feature(register_tool)]
#![register_tool(rapx)]

#[rapx::verify]
pub fn byte_sum(x: u32) -> u32 {
    let bytes = unsafe { std::slice::from_raw_parts(&x as *const u32 as *const u8, 4) };
    bytes.iter().map(|&byte| byte as u32).sum()
}

#[rapx::verify]
pub fn native_bytes_sum(x: u32) -> u32 {
    let owned_bytes = x.to_ne_bytes();
    let bytes = unsafe { std::slice::from_raw_parts(owned_bytes.as_ptr(), 4) };
    bytes.iter().map(|&byte| byte as u32).sum()
}
