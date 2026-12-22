//! Compile local numeric promises to induction goals. They never enter the
//! caller's ordinary (trusted trait/foreign) postcondition lookup.
use super::{Fact, VmExecutor};
use crate::{
    compat::get_all_attrs,
    contract::{
        BinOp, ContractExpr, Property, PropertyArg, PropertyKind, attr::collect_ensures_from_attrs,
    },
};
use rustc_hir::def_id::DefId;
use z3::ast::{Bool, Int};

impl<'tcx> VmExecutor<'tcx> {
    pub(super) fn recursive_ensures(&self, id: DefId, inputs: &[Int]) -> (usize, Vec<Fact>) {
        let clauses = collect_ensures_from_attrs(
            self.tcx,
            get_all_attrs(self.tcx, id),
            id,
            "recursive ensures",
        );
        if clauses.is_empty() {
            return (0, Vec::new());
        }
        // Match MIR numbering: return in slot zero and entry arguments in 1.. .
        let mut formals = vec![Int::fresh_const("post_result")];
        formals.extend_from_slice(inputs);
        let count = clauses.len();
        let goals = clauses
            .into_iter()
            .filter_map(|clause| {
                let mut defined = Vec::new();
                let premise = self.numeric_conjunction(&clause.when, &formals, &mut defined)?;
                // Prove the premise is defined for every input, but require
                // defined arithmetic in the conclusion only when it applies.
                let valid_premise = Bool::and(&defined);
                defined.clear();
                let goal = self.numeric_conjunction(&clause.ensures, &formals, &mut defined)?;
                defined.push(goal);
                Some(Fact::Declared {
                    formals: formals.clone(),
                    condition: Bool::and(&[valid_premise, premise.implies(Bool::and(&defined))]),
                })
            })
            .collect();
        (count, goals)
    }

    fn numeric_conjunction(
        &self,
        properties: &[Property<'tcx>],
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
                let l = self.numeric_term(&pred.lhs, formals, defined)?;
                let r = self.numeric_term(&pred.rhs, formals, defined)?;
                terms.push(self.contract_relop_bool(pred.op, &l, &r));
            }
        }
        Some(Bool::and(&terms))
    }

    // Only closed expressions over the formal parameters may be cached.
    // In particular, never resolve places or division guards in the caller.
    fn numeric_term(
        &self,
        expr: &ContractExpr<'tcx>,
        formals: &[Int],
        defined: &mut Vec<Bool>,
    ) -> Option<Int> {
        match expr {
            ContractExpr::Place(place) if place.projections.is_empty() => {
                formals.get(place.base.to_local().as_usize()).cloned()
            }
            ContractExpr::Const(n) => Some(Int::from_u128(*n)),
            ContractExpr::Binary { op, lhs, rhs } => {
                let l = self.numeric_term(lhs, formals, defined)?;
                let r = self.numeric_term(rhs, formals, defined)?;
                match op {
                    BinOp::Div | BinOp::Rem => {
                        defined.push(r.gt(0));
                        Some(if *op == BinOp::Div {
                            l.div(&r)
                        } else {
                            l.modulo(&r)
                        })
                    }
                    _ => self.contract_binary_term(*op, &l, &r),
                }
            }
            _ => None,
        }
    }
}
