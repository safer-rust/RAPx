#![feature(register_tool)]
#![register_tool(rapx)]

pub struct Buffer([u32; 2]);

impl Buffer {
    // SOUND: the result borrows data, independently of the receiver.
    #[rapx::verify]
    pub fn from_argument<'a>(&self, data: &'a u32) -> &'a u32 {
        let ptr = data as *const u32;
        unsafe { &*ptr }
    }

    // SOUND: the shared slice is tied to &self.
    #[rapx::verify]
    pub fn shared(&self) -> &[u32] {
        unsafe { std::slice::from_raw_parts(self.0.as_ptr(), self.0.len()) }
    }

    // SOUND: the unique slice reborrows &mut self and needs WriteAccess.
    #[rapx::verify]
    pub fn unique(&mut self) -> &mut [u32] {
        unsafe { std::slice::from_raw_parts_mut(self.0.as_mut_ptr(), self.0.len()) }
    }
}
