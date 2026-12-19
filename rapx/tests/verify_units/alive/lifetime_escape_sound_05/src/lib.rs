#![feature(register_tool)]
#![register_tool(rapx)]

// SOUND: the temporary slice is used only for the branch. Its 'b does not
// have to outlive 'a, even though both MIR locals have the same slice type.
#[rapx::verify]
pub fn choose_slice<'a, 'b>(data: &'a [u32], selector: &'b [u32]) -> &'a [u32] {
    let probe = unsafe { std::slice::from_raw_parts(selector.as_ptr(), selector.len()) };
    if probe.is_empty() { &[] } else { data }
}
