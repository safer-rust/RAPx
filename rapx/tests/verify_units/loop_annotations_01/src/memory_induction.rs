use std::mem::MaybeUninit;

#[rapx::requires(Init(_buf, u32, 4))]
unsafe fn require_array(_buf: &[MaybeUninit<u32>; 4]) {}

#[rapx::requires(Init(_buf, u32, _len))]
unsafe fn require_slice(_buf: &[MaybeUninit<u32>], _len: usize) {}

#[rapx::verify]
pub fn certified_array(buf: &mut [MaybeUninit<u32>; 4]) {
    let mut i = 0;
    #[rapx::loops::invariant(i <= 4, Init(buf, u32, i))]
    #[rapx::loops::ensures(Init(buf, u32, 4))]
    while i < 4 {
        buf[i] = MaybeUninit::new(42);
        i += 1;
    }
    unsafe { require_array(buf) };
}

#[rapx::verify]
pub fn certified_slice(buf: &mut [MaybeUninit<u32>]) {
    let len = buf.len();
    let mut i = 0;
    #[rapx::loops::invariant(i <= len, Init(buf, u32, i))]
    #[rapx::loops::ensures(Init(buf, u32, len))]
    while i < len {
        buf[i] = MaybeUninit::new(42);
        i += 1;
    }
    unsafe { require_slice(buf, len) };
}

#[rapx::verify]
#[rapx::requires(Init(buf, u32, 2))]
pub fn extend_caller_prefix(buf: &mut [MaybeUninit<u32>; 4]) {
    let mut i = 2;
    #[rapx::loops::invariant(i <= 4, Init(buf, u32, i))]
    #[rapx::loops::ensures(Init(buf, u32, 4))]
    while i < 4 {
        buf[i] = MaybeUninit::new(42);
        i += 1;
    }
    unsafe { require_array(buf) };
}

#[rapx::verify]
pub fn skip_write(buf: &mut [MaybeUninit<u32>; 4], skip: bool) {
    let mut i = 0;
    #[rapx::loops::invariant(i <= 4, Init(buf, u32, i))]
    #[rapx::loops::ensures(Init(buf, u32, 4))]
    while i < 4 {
        if !skip {
            buf[i] = MaybeUninit::new(42);
        }
        i += 1;
    }
    unsafe { require_array(buf) };
}

#[rapx::verify]
pub fn overwrite_prefix(buf: &mut [MaybeUninit<u32>; 4]) {
    buf[0] = MaybeUninit::new(42);
    let mut i = 0;
    #[rapx::loops::invariant(i <= 2, Init(buf, u32, 1))]
    #[rapx::loops::ensures(Init(buf, u32, 1))]
    while i < 2 {
        buf[0] = MaybeUninit::uninit();
        i += 1;
    }
    // An empty checkpoint body isolates the contract from an actual read.
    unsafe { require_first(buf) };
}

#[rapx::requires(Init(_buf, u32, 1))]
unsafe fn require_first(_buf: &[MaybeUninit<u32>; 4]) {}

#[rapx::verify]
pub fn read_then_append(buf: &mut [MaybeUninit<u32>; 4]) {
    buf[0] = MaybeUninit::new(42);
    let mut i = 1;
    #[rapx::loops::invariant(1 <= i, i <= 4, Init(buf, u32, i))]
    #[rapx::loops::ensures(Init(buf, u32, 4))]
    while i < 4 {
        let previous = *unsafe { buf[i - 1].assume_init_ref() };
        buf[i] = MaybeUninit::new(previous);
        i += 1;
    }
    unsafe { require_array(buf) };
}

#[rapx::verify]
pub fn read_at_prefix_end(buf: &mut [MaybeUninit<u32>; 4]) {
    buf[0] = MaybeUninit::new(42);
    buf[1] = MaybeUninit::new(42);
    buf[2] = MaybeUninit::new(42);
    buf[3] = MaybeUninit::new(42);
    let mut i = 0;
    // The invariant guarantees the elements strictly before i. Rewriting
    // slot i after reading it cannot establish that the earlier read was valid.
    #[rapx::loops::invariant(i <= 4, Init(buf, u32, i))]
    while i < 4 {
        let current = *unsafe { buf[i].assume_init_ref() };
        buf[i] = MaybeUninit::new(current);
        i += 1;
    }
}
