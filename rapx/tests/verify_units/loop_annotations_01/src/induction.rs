#[rapx::requires(ValidNum(i <= 3))]
pub fn condition_or_break(mut i: usize, finish_early: bool) -> usize {
    #[rapx::loops::requires(i <= 3)]
    #[rapx::loops::invariant(i <= 3)]
    #[rapx::loops::ensures(i == 3)]
    while i < 3 {
        if finish_early {
            i = 3;
            break;
        }
        i += 1;
    }
    i
}

pub fn false_on_entry() -> usize {
    let mut i = 0;
    #[rapx::loops::invariant(i >= 1)]
    while i < 3 {
        i += 1;
    }
    i
}

pub fn false_on_backedge() -> usize {
    let mut i = 0;
    #[rapx::loops::invariant(i <= 3)]
    while i < 3 {
        i += 2;
    }
    i
}

pub fn false_on_break(stop: bool) -> usize {
    let mut i = 0;
    #[rapx::loops::invariant(i <= 3)]
    #[rapx::loops::ensures(i == 3)]
    while i < 3 {
        if stop {
            break;
        }
        i += 1;
    }
    i
}

pub fn malformed_contract(mut i: usize) -> usize {
    #[rapx::loops::invariant(i + 1 <= 4)]
    while i < 3 {
        i += 1;
    }
    i
}

pub fn false_on_continue(stop: bool) -> usize {
    let mut i = 0;
    #[rapx::loops::invariant(i <= 3)]
    while i < 3 {
        if stop {
            i += 2;
            continue;
        }
        i += 1;
    }
    i
}

#[rapx::requires(ValidNum(_i >= 1))]
unsafe fn require_positive(_i: usize) {}

pub fn refuted_assumption(rounds: usize) {
    let mut i = 0;
    #[rapx::loops::invariant(i >= 1)]
    while i < rounds {
        unsafe { require_positive(i) };
        i += 1;
    }
}
