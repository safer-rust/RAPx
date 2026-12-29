//! Inductive postconditions for pure recursive functions.
//! Only return paths with proven descent may assume candidate facts.

mod ensures;
mod houdini;
pub(crate) mod traversal;

use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;
use z3::{
    FuncDecl, Sort,
    ast::{Ast, Bool, Int},
};

#[derive(Clone, Debug)]
enum Fact {
    Declared { formals: Vec<Int>, condition: Bool },
    Zero,
    Positive,
    ZeroIffInputsZero,
    Equal(usize),
    AtMost(usize),
    AtLeast(usize),
    Divides(usize),
}

impl Fact {
    fn instantiate(&self, args: &[Int], result: &Int) -> Bool {
        match self {
            Self::Declared { formals, condition } => {
                let bindings: Vec<_> = formals
                    .iter()
                    .zip(std::iter::once(result).chain(args))
                    .collect();
                condition.substitute(&bindings)
            }
            Self::Zero => result.eq(0),
            Self::Positive => result.gt(0),
            Self::ZeroIffInputsZero => result.eq(0).eq(Bool::and(
                &args.iter().map(|arg| arg.eq(0)).collect::<Vec<_>>(),
            )),
            Self::Equal(i) => result.eq(&args[*i]),
            Self::AtMost(i) => result.le(&args[*i]),
            Self::AtLeast(i) => result.ge(&args[*i]),
            Self::Divides(i) => divides(result, &args[*i]),
        }
    }
}

fn divides(d: &Int, n: &Int) -> Bool {
    d.gt(0).implies(n.modulo(d).eq(0))
}

/// Verified templates. The VM can cache and apply them without handling
/// individual candidate kinds or unproved hypotheses.
pub(crate) struct Summary {
    function: FuncDecl,
    facts: Vec<Fact>,
}

impl Summary {
    pub(crate) fn arity(&self) -> usize {
        self.function.arity()
    }

    pub(crate) fn constraints(&self, args: &[Int], result: &Int) -> Vec<Bool> {
        // Replay accepts only deterministic scalar computations. Equal inputs
        // must give equal results even when the proved facts are incomplete.
        let actuals: Vec<_> = args.iter().map(|a| a as &dyn Ast).collect();
        let value = self
            .function
            .apply(&actuals)
            .as_int()
            .expect("integer summary");
        let mut constraints = Vec::with_capacity(self.facts.len() + 1);
        constraints.push(result.eq(value));
        let mut divisibles: Vec<&Int> = Vec::new();
        for fact in &self.facts {
            constraints.push(fact.instantiate(args, result));
            if let Fact::Divides(i) = fact {
                // Z3 does not always derive the quotient identity from two
                // nonlinear divisibility assertions alone.
                let a = &args[*i];
                for &b in &divisibles {
                    let lhs = a.div(result) * b;
                    let rhs = b.div(result) * a;
                    constraints.push(result.gt(0).implies(lhs.eq(&rhs)));
                }
                divisibles.push(a);
            }
        }
        constraints
    }
}

pub(crate) struct ReturnPath {
    pub(crate) conditions: Vec<Bool>,
    pub(crate) calls: Vec<(Vec<Int>, Int)>,
    pub(crate) result: Int,
    pub(crate) remainders: Vec<(Int, Int, Int)>,
}

fn candidates(arity: usize) -> Vec<Fact> {
    let mut facts = vec![Fact::Zero, Fact::Positive, Fact::ZeroIffInputsZero];
    for i in 0..arity {
        facts.extend([
            Fact::Equal(i),
            Fact::AtMost(i),
            Fact::AtLeast(i),
            Fact::Divides(i),
        ]);
    }
    facts
}

pub(crate) fn infer(
    tcx: TyCtxt<'_>,
    id: DefId,
    ctfe: bool,
    inputs: &[Int],
    paths: Vec<ReturnPath>,
) -> Option<Summary> {
    let (count, declared) = ensures::collect(tcx, id, inputs);
    // An explicit promise may need ordinary bounds as auxiliary
    // invariants. Check both together and recheck after any elimination.
    let mut goals = candidates(inputs.len());
    goals.extend(declared);
    let proved = houdini::infer(inputs, paths, goals);
    let proved_count = proved
        .iter()
        .filter(|fact| matches!(fact, Fact::Declared { .. }))
        .count();
    if proved_count < count {
        rap_warn!(
            "{}: {} recursive ensures clause(s) unproved",
            tcx.def_path_str(id),
            count - proved_count
        );
    }
    (!proved.is_empty()).then(|| {
        let sort = Sort::int();
        let name = format!("recursive_{}_{ctfe}", id.index.as_u32());
        Summary {
            function: FuncDecl::new(name, &vec![&sort; inputs.len()], &sort),
            facts: proved,
        }
    })
}
