use std::mem::MaybeUninit;

#[rapx::requires(ValidNum(_value == 0))]
unsafe fn require_zero(_value: usize) {}

#[rapx::verify]
pub fn condition_or_break(mut value: usize, stop: bool) {
    #[rapx::loops::ensures(value == 0)]
    while value > 0 {
        if stop && value == 1 {
            value -= 1;
            break;
        }
        value -= 1;
    }
    unsafe { require_zero(value) };
}

#[rapx::verify]
pub fn two_breaks(stop: bool) {
    let mut value = 2;
    #[rapx::loops::ensures(value == 0)]
    loop {
        if stop {
            value = 0;
            break;
        }
        value -= 1;
        if value == 0 {
            break;
        }
    }
    unsafe { require_zero(value) };
}

#[rapx::verify]
pub fn break_changes_value(mut rounds: usize, stop: bool) {
    let mut value = 0;
    #[rapx::loops::ensures(value <= 1)]
    while rounds > 0 {
        if stop {
            value = 1;
            break;
        }
        rounds -= 1;
    }
    unsafe { require_zero(value) };
}

#[rapx::verify]
pub fn return_before_loop_exit(early: bool, mut value: usize) {
    #[rapx::loops::ensures(value == 0)]
    while value > 0 {
        if early {
            unsafe { require_zero(value) };
            return;
        }
        value -= 1;
    }
    unsafe { require_zero(value) };
}

#[rapx::verify]
pub fn break_to_outer(mut rounds: usize, stop: bool) {
    let mut value = 1;
    'outer: while rounds > 0 {
        #[rapx::loops::ensures(value == 0)]
        while value > 0 {
            if stop {
                break 'outer;
            }
            value -= 1;
        }
        rounds -= 1;
    }
    unsafe { require_zero(value) };
}

#[rapx::requires(Init(_buf, u32, 4))]
unsafe fn require_initialized(_buf: &[MaybeUninit<u32>; 4]) {}

#[rapx::verify]
#[rapx::requires(Init(buf, u32, 4))]
pub fn break_overwrites_tail(buf: &mut [MaybeUninit<u32>; 4], stop: bool, mut rounds: usize) {
    #[rapx::loops::ensures(Init(buf, u32, 3))]
    while rounds > 0 {
        if stop {
            buf[3] = MaybeUninit::uninit();
            break;
        }
        rounds -= 1;
    }
    unsafe { require_initialized(buf) };
}

#[rapx::verify]
pub fn checkpoint_before_break(stop: bool, mut rounds: usize) -> usize {
    let mut value = 0;
    #[rapx::loops::ensures(value == 0)]
    while rounds > 0 {
        if stop {
            value = 1;
            unsafe { require_zero(value) };
            value = 0;
            break;
        }
        rounds -= 1;
    }
    value
}
