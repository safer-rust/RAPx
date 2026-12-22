#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

pub fn false_on_backedge() -> usize {
    let mut i = 0;
    #[rapx::loops::invariant(i <= 3)]
    while i < 3 {
        i += 2;
    }
    i
}

pub struct Counter {
    count: usize,
}

impl Counter {
    pub fn counts_down(&mut self) {
        #[rapx::loops::invariant(ValueBeforeLoop(self.count) == self.count + LoopCount())]
        while self.count > 0 {
            self.count -= 1;
        }
    }

    pub fn skips_decrement(&mut self) {
        #[rapx::loops::invariant(ValueBeforeLoop(self.count) == self.count + LoopCount())]
        while self.count > 0 {
            if self.count == 2 {
                continue;
            }
            self.count -= 1;
        }
    }

    pub fn subtracts_two(&mut self) {
        #[rapx::loops::invariant(ValueBeforeLoop(self.count) == self.count + LoopCount())]
        while self.count >= 2 {
            self.count -= 2;
        }
    }

    fn try_step(&mut self) -> Option<()> {
        if self.count == 0 {
            return None;
        }
        if self.count > 1 {
            self.count -= 1;
        }
        Some(())
    }

    pub fn some_without_decrement(&mut self) {
        #[rapx::loops::invariant(ValueBeforeLoop(self.count) == self.count + LoopCount())]
        while let Some(()) = self.try_step() {}
    }

    pub fn strict_at_entry(&mut self) {
        #[rapx::loops::invariant(self.count < ValueBeforeLoop(self.count))]
        while self.count > 0 {
            self.count -= 1;
        }
    }

    pub fn grows(&mut self) {
        #[rapx::loops::invariant(self.count <= ValueBeforeLoop(self.count))]
        while self.count < 3 {
            self.count += 1;
        }
    }
}

pub fn loses_items(values: Vec<usize>) -> usize {
    let mut acc = Counter { count: 0 };
    #[rapx::loops::invariant(acc.count + remaining() == ValueBeforeLoop(remaining()))]
    for value in values {
        acc.count += value;
    }
    acc.count
}
