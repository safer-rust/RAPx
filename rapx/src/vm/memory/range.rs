//! Pointwise induction for whole-chunk copies. Each array cell is an opaque
//! chunk identity, including initialization and provenance. No typed value is
//! reconstructed from its bytes. Partial writes must not use this model.

use crate::vm::solver;
use z3::{
    SatResult, Solver, Sort,
    ast::{Array, Bool, Int},
};

#[derive(Clone, Copy)]
pub(crate) enum Bound {
    Zero,
    Cursor,
    End,
}

pub(crate) struct Equality {
    pub dst: usize,
    pub src: usize,
    pub lo: Bound,
    pub hi: Bound,
}

type Memory = [Array; 2];

fn fresh(name: &str) -> Memory {
    std::array::from_fn(|_| Array::fresh_const(name, &Sort::int(), &Sort::int()))
}

pub(crate) struct RangeStep {
    cursor: Int,
    entry: Memory,
    head: Memory,
    after: Memory,
}

impl RangeStep {
    pub(crate) fn new() -> Self {
        let head = fresh("mem_head");
        Self {
            cursor: Int::fresh_const("mem_cursor"),
            entry: fresh("mem_entry"),
            after: head.clone(),
            head,
        }
    }

    pub(crate) fn read(&self, base: usize) -> Int {
        super::array_read(&self.after[base], &self.cursor)
    }

    pub(crate) fn write(&mut self, base: usize, value: &Int) {
        self.after[base] = self.after[base].store(&self.cursor, value);
    }

    /// Prove the conjunction and separately check whether it entails a full
    /// exchange on exhaustion. A missing summary does not invalidate a proof.
    pub(crate) fn prove(&self, facts: &[Equality]) -> Result<bool, &'static str> {
        let zero = Int::from_u64(0);
        let end = Int::fresh_const("mem_end");
        let k = Int::fresh_const("mem_witness");
        let holds = |memory: &Memory, i: &Int, at: &Int| {
            let bound = |b| match b {
                Bound::Zero => &zero,
                Bound::Cursor => i,
                Bound::End => &end,
            };
            let terms: Vec<_> = facts
                .iter()
                .map(|fact| {
                    let (lo, hi) = (bound(fact.lo), bound(fact.hi));
                    let inside = Bool::and(&[lo.le(at), at.lt(hi)]);
                    let equal = memory[fact.dst]
                        .select(at)
                        .eq(self.entry[fact.src].select(at));
                    Bool::and(&[lo.le(hi), inside.implies(equal)])
                })
                .collect();
            Bool::and(&terms)
        };
        let valid = |assumptions: &[Bool], goal: Bool| {
            let s = Solver::new();
            s.assert(end.ge(&zero));
            for condition in assumptions {
                s.assert(condition);
            }
            s.assert(goal.not());
            solver::check(&s) == SatResult::Unsat
        };
        if !valid(&[], holds(&self.entry, &zero, &k)) {
            return Err("Mem equality is not established at loop entry");
        }
        // k is arbitrary. Instantiate the head hypothesis at k and at the
        // only position the iteration can access. No quantifier is needed.
        let i = &self.cursor;
        if !valid(
            &[
                i.ge(&zero),
                i.lt(&end),
                holds(&self.head, i, &k),
                holds(&self.head, i, i),
            ],
            holds(&self.after, &(i + Int::from_u64(1)), &k),
        ) {
            return Err("Mem equality is not preserved on the backedge");
        }
        Ok(valid(
            &[k.ge(&zero), k.lt(&end), holds(&self.head, &end, &k)],
            Bool::and(&[
                self.head[0].select(&k).eq(self.entry[1].select(&k)),
                self.head[1].select(&k).eq(self.entry[0].select(&k)),
            ]),
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use Bound::*;

    #[test]
    fn copying_a_prefix_does_not_exchange_the_ranges() {
        let mut step = RangeStep::new();
        step.write(0, &step.read(1));
        let facts = [
            Equality {
                dst: 0,
                src: 1,
                lo: Zero,
                hi: Cursor,
            },
            Equality {
                dst: 1,
                src: 1,
                lo: Cursor,
                hi: End,
            },
        ];
        assert_eq!(step.prove(&facts), Ok(false));
    }

    #[test]
    fn an_exchange_can_be_proved_without_summarizing_both_directions() {
        let mut step = RangeStep::new();
        let before = step.read(0);
        step.write(0, &step.read(1));
        step.write(1, &before);
        let facts = [
            Equality {
                dst: 0,
                src: 1,
                lo: Zero,
                hi: Cursor,
            },
            Equality {
                dst: 1,
                src: 1,
                lo: Cursor,
                hi: End,
            },
            Equality {
                dst: 1,
                src: 0,
                lo: Zero,
                hi: Cursor,
            },
            Equality {
                dst: 0,
                src: 0,
                lo: Cursor,
                hi: End,
            },
        ];
        assert_eq!(step.prove(&facts[..2]), Ok(false));
        assert_eq!(step.prove(&facts), Ok(true));
    }
}
