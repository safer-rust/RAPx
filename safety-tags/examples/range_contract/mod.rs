//! Bind the standard library postcondition for a half-open range.
use safety_tags::{
    ir::{ContractExpr, ContractPlace, Property, PropertyArg, guard_return},
    json::{Guard, get_std_trait_method},
    spec::{
        CheckHost, ComparisonOperands, IndexInBoundArgs, IndexInBoundEvidence, ValidNumArgs,
        ValidNumEvidence, find_spec,
    },
};

mod logic;
use logic::{Condition, RustExpr};

type Expr = ContractExpr<(), ()>;

fn arg(index: usize) -> Expr {
    Expr::Place(ContractPlace::arg(index))
}

pub fn postcondition() -> Option<String> {
    let method = get_std_trait_method("core::slice::GetDisjointMutIndex::is_in_bounds")?;
    let [entry] = method.ensures.as_slice() else {
        return None;
    };
    let Guard::Return(expected) = entry.guard().ok()?? else {
        return None;
    };
    let args = entry
        .args
        .iter()
        .map(|name| match name.as_str() {
            "self" => Some(PropertyArg::Expr(arg(0))),
            "len" => Some(PropertyArg::Expr(arg(1))),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    let mut properties = vec![Property::new_atom(find_spec(&entry.tag)?.kind, args)];
    guard_return(expected, &mut properties);
    let Condition(condition) =
        Property::conjunction(properties).check_with(&RustExpr, &RangeHost)?;
    Some(condition)
}

/// The only violation is returning true for a reversed or out-of-bounds range.
pub fn equivalence(condition: &str) -> String {
    format!("({condition}) == !(result && (end < start || len < end))")
}

struct RangeHost;

impl CheckHost<(), (), (), String> for RangeHost {
    fn resolve_index_in_bound(
        &self,
        args: &IndexInBoundArgs<'_, (), (), ()>,
    ) -> Option<IndexInBoundEvidence<String>> {
        (args.index.expr()? == &arg(0) && args.len == &arg(1)).then(|| {
            IndexInBoundEvidence::Range {
                start: "start".into(),
                end: "end".into(),
                len: "len".into(),
                allow_empty: true,
            }
        })
    }

    // guard_return represents the boolean return test as a numeric comparison.
    fn resolve_valid_num(
        &self,
        args: &ValidNumArgs<'_, (), (), ()>,
    ) -> Option<ValidNumEvidence<String>> {
        let [guard] = args.condition else { return None };
        if guard.lhs != Expr::Place(ContractPlace::local(0, vec![])) {
            return None;
        }
        let expected = match guard.rhs {
            Expr::Const(0) => "false",
            Expr::Const(1) => "true",
            _ => return None,
        };
        Some(ValidNumEvidence {
            operands: vec![ComparisonOperands {
                lhs: "result".into(),
                rhs: expected.into(),
                exclusive_end: false,
            }],
        })
    }
}
