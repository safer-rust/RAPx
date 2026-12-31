//! Compile local numeric promises to induction goals. They never enter the
//! caller's ordinary (trusted trait/foreign) postcondition lookup.
use super::{DeclaredGoals, Fact};
use crate::contract::MirBase as _;
use crate::contract::{
    BinOp, ContractExpr, Property, PropertyArg, PropertyKind, RustPredicate, attr::function_ensures,
};
use crate::solver::numeric;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;
use z3::ast::{Bool, Int};

pub(crate) fn declared_goals(
    tcx: TyCtxt<'_>,
    id: DefId,
    inputs: &[Int],
    evaluate: impl Fn(DefId, &[Int]) -> Option<Bool>,
) -> DeclaredGoals {
    let (clauses, diagnostics) = function_ensures(tcx, id);
    for error in diagnostics {
        rap_error!("{}", error.display(tcx));
    }
    if clauses.is_empty() {
        return DeclaredGoals::default();
    }
    // Match MIR numbering: return in slot zero and entry arguments in 1.. .
    let mut formals = vec![Int::fresh_const("post_result")];
    formals.extend_from_slice(inputs);
    let count = clauses.len();
    let goals = clauses
        .into_iter()
        .filter_map(|clause| {
            let mut defined = Vec::new();
            let premise = conjunction(&clause.site.premise, &formals, &mut defined)?;
            // Prove the premise is defined for every input, but require
            // defined arithmetic in the conclusion only when it applies.
            let valid_premise = Bool::and(&defined);
            defined.clear();
            let goal = if let [property] = clause.properties.as_slice()
                && let Some(RustPredicate::Ensures { function }) =
                    RustPredicate::from_property(tcx, property)
            {
                evaluate(function, &formals)?
            } else {
                conjunction(&clause.properties, &formals, &mut defined)?
            };
            defined.push(goal);
            Some(Fact::Declared {
                formals: formals.clone(),
                condition: Bool::and(&[valid_premise, premise.implies(Bool::and(&defined))]),
            })
        })
        .collect();
    DeclaredGoals { count, goals }
}

fn conjunction(
    properties: &[Property<'_>],
    formals: &[Int],
    defined: &mut Vec<Bool>,
) -> Option<Bool> {
    let mut terms = Vec::new();
    for property in properties {
        if property.kind() != Some(PropertyKind::ValidNum) {
            return None;
        }
        let [PropertyArg::Predicates(predicates)] = property.args() else {
            return None;
        };
        for pred in predicates {
            let l = term(&pred.lhs, formals, defined)?;
            let r = term(&pred.rhs, formals, defined)?;
            terms.push(numeric::compare(pred.op, &l, &r));
        }
    }
    Some(Bool::and(&terms))
}

// Only closed expressions over the formal parameters may be cached.
// In particular, never resolve places or division guards in the caller.
fn term(expr: &ContractExpr<'_>, formals: &[Int], defined: &mut Vec<Bool>) -> Option<Int> {
    match expr {
        ContractExpr::Place(place) if place.projections.is_empty() => {
            formals.get(place.base.to_local().as_usize()).cloned()
        }
        ContractExpr::Const(n) => Some(Int::from_u128(*n)),
        ContractExpr::Binary { op, lhs, rhs } => {
            let l = term(lhs, formals, defined)?;
            let r = term(rhs, formals, defined)?;
            match op {
                BinOp::Div | BinOp::Rem => {
                    defined.push(r.gt(0));
                    Some(if *op == BinOp::Div {
                        l.div(&r)
                    } else {
                        l.modulo(&r)
                    })
                }
                _ => numeric::arithmetic(*op, &l, &r),
            }
        }
        _ => None,
    }
}
