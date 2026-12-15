#![feature(register_tool)]
#![register_tool(rapx)]

pub struct Slot {
    pub ptr: *const u32,
}

// SOUND: only the replacement guarantees two elements. The old one-element
// slice still borrows first after the public field changes.
#[rapx::verify]
pub fn replace_public_pointer(first: &u32, second: &[u32; 2]) -> (u32, u32) {
    let mut slot = Slot { ptr: first };
    let old = unsafe { std::slice::from_raw_parts(slot.ptr, 1) };
    slot.ptr = second.as_ptr();
    let new = unsafe { std::slice::from_raw_parts(slot.ptr, 2) };
    (old[0], new[1])
}

impl Slot {
    // SOUND: the public field is overwritten before it is read. The returned
    // slice borrows value, not the receiver or the previous field value.
    #[rapx::verify]
    pub fn cache_and_view<'a>(&mut self, value: &'a u32) -> &'a [u32] {
        self.ptr = value;
        unsafe { std::slice::from_raw_parts(self.ptr, 1) }
    }

    pub fn redirect(&mut self, next: &[u32; 2]) {
        self.ptr = next.as_ptr();
    }
}

// SOUND: the slice still borrows first when redirect replaces the field.
#[rapx::verify]
pub fn replace_via_method(first: &u32, second: &[u32; 2]) -> (u32, u32) {
    let mut slot = Slot {
        ptr: std::ptr::null(),
    };
    let old = slot.cache_and_view(first);
    slot.redirect(second);
    let new = unsafe { std::slice::from_raw_parts(slot.ptr, 2) };
    (old[0], new[1])
}
