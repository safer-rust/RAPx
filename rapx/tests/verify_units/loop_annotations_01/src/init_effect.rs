use std::mem::MaybeUninit;

// Use an explicit count so the checkpoint asks about the entire buffer.
#[rapx::requires(Init(_buf, u32, 4))]
unsafe fn require_initialized(_buf: &[MaybeUninit<u32>; 4]) {}

#[rapx::verify]
pub fn full_buffer(buf: &mut [MaybeUninit<u32>; 4]) {
    let mut i = 0;
    #[rapx::loops::ensures(Init(buf, u32, 4))]
    while i < 4 {
        buf[i] = MaybeUninit::new(42);
        i += 1;
    }
    unsafe { require_initialized(buf) };
    let _ = unsafe { buf[3].assume_init_ref() };
}

#[rapx::verify]
#[rapx::requires(Init(buf, u32, 4))]
pub fn overwritten_tail(buf: &mut [MaybeUninit<u32>; 4]) {
    let mut i = 3;
    #[rapx::loops::ensures(Init(buf, u32, 3))]
    while i < 4 {
        buf[i] = MaybeUninit::uninit();
        i += 1;
    }
    unsafe { require_initialized(buf) };
}

#[rapx::requires(Init(_buf, u32, _len))]
unsafe fn require_initialized_slice(_buf: &[MaybeUninit<u32>], _len: usize) {}

#[rapx::verify]
pub fn full_slice(buf: &mut [MaybeUninit<u32>]) {
    let len = buf.len();
    let mut i = 0;
    #[rapx::loops::ensures(i == len, Init(buf, u32, i))]
    while i < len {
        buf[i] = MaybeUninit::new(42);
        i += 1;
    }
    unsafe { require_initialized_slice(buf, len) };
}

#[rapx::verify]
pub fn overwritten_after_summary(buf: &mut [MaybeUninit<u32>; 4]) {
    let mut i = 0;
    #[rapx::loops::ensures(Init(buf, u32, 4))]
    while i < 4 {
        buf[i] = MaybeUninit::new(42);
        i += 1;
    }
    buf[3] = MaybeUninit::uninit();
    unsafe { require_initialized(buf) };
}

#[rapx::verify]
pub fn read_previous_iteration(buf: &mut [MaybeUninit<u32>; 4]) {
    buf[0] = MaybeUninit::new(1);
    let mut i = 1;
    #[rapx::loops::invariant(1 <= i, i <= 4, Init(buf, u32, i))]
    while i < 4 {
        let previous = *unsafe { buf[i - 1].assume_init_ref() };
        buf[i] = MaybeUninit::new(previous);
        i += 1;
    }
}

#[rapx::verify]
#[rapx::requires(Init(buf, u32, 4))]
pub fn read_after_previous_overwrite(buf: &mut [MaybeUninit<u32>; 4]) {
    let mut i = 0;
    #[rapx::loops::invariant(Init(buf, u32, 3))]
    while i < 2 {
        unsafe { require_initialized(buf) };
        buf[3] = MaybeUninit::uninit();
        i += 1;
    }
}

#[rapx::verify]
#[rapx::requires(Init(alternate, u32, 3))]
pub fn rebound_buffer<'a>(
    mut buf: &'a mut [MaybeUninit<u32>; 4],
    alternate: &'a mut [MaybeUninit<u32>; 4],
    rounds: usize,
) {
    if rounds > 0 {
        buf = alternate;
    }
    let mut i = 0;
    #[rapx::loops::invariant(Init(buf, u32, 3))]
    while i < rounds {
        unsafe { require_initialized(buf) };
        i += 1;
    }
}
