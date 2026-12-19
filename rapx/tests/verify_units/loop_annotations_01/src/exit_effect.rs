// The empty body isolates the RAPx contract from any runtime safety requirement.
#[rapx::requires(ValidNum(_value == 0))]
unsafe fn require_zero(_value: usize) {}

#[rapx::verify]
pub fn delayed_loop_write(rounds: usize) -> usize {
    let mut i = 0;
    let mut value = 0;
    // Both annotations hold, and 13 rounds change `value` to 1 before the call.
    #[rapx::loops::invariant(i <= rounds)]
    #[rapx::loops::ensures(i == rounds, value <= 1)]
    while i < rounds {
        if i == 12 {
            value = 1;
        }
        i += 1;
    }
    unsafe { require_zero(value) };
    value
}

#[rapx::requires(ValidNum(_value <= _limit))]
unsafe fn require_at_most(_value: usize, _limit: usize) {}

#[rapx::verify]
pub fn exact_loop_exit(rounds: usize) {
    let mut i = 0;
    #[rapx::loops::invariant(i <= rounds)]
    #[rapx::loops::ensures(i == rounds)]
    while i < rounds {
        i += 1;
    }
    unsafe { require_at_most(rounds, i) };
}

#[rapx::verify]
pub fn check_inside_loop(rounds: usize, start_at_end: bool) {
    let mut i = if start_at_end { rounds } else { 0 };
    let mut value = i;
    #[rapx::loops::invariant(value == i)]
    #[rapx::loops::ensures(i == rounds)]
    while i < rounds {
        i += 1;
        value += 1;
        unsafe { require_at_most(value, rounds) };
    }
    unsafe { require_at_most(rounds, i) };
}

#[rapx::verify]
pub fn inconsistent_loop_exit(rounds: usize) {
    let mut i = 0;
    #[rapx::loops::ensures(i > i)]
    while i < rounds {
        i += 1;
    }
    unsafe { require_zero(i) };
}

#[rapx::requires(ValidNum(_value <= _limit))]
unsafe fn return_checked_value(_value: usize, _limit: usize) -> usize {
    _value
}

#[rapx::verify]
pub fn check_before_loop_effect(rounds: usize, skip: bool, observed: &mut usize) {
    let mut i = 0;
    let mut value = 0;
    #[rapx::loops::invariant(value == i)]
    while i < rounds {
        i += 1;
        value += 1;
        if skip {
            *observed = 0;
            continue;
        }
        let checked = unsafe { return_checked_value(value, rounds) };
        *observed = checked;
    }
}

#[rapx::verify]
pub fn loop_effect_before_check(rounds: usize, observed: &usize) {
    let mut i = 0;
    #[rapx::loops::invariant(i <= rounds)]
    while i < rounds {
        i += 1;
        let value = *observed;
        unsafe { require_at_most(value, rounds) };
    }
}
