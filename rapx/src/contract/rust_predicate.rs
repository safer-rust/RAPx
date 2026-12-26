//! Bind a local Rust predicate to its target's arguments. Its body stays in MIR.
use super::{
    ContractExpr, ContractPlace, NumericPredicate, Property, PropertyArg, PropertyKind, RelOp,
};
use crate::compat::MirTerminatorExt as _;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::util::mir_utils::dep_callee_def_id;
use rustc_hir::{Safety, def::DefKind, def_id::DefId};
use rustc_middle::{
    mir::{BinOp, Operand, ProjectionElem, Rvalue, StatementKind, TerminatorKind, UnOp},
    ty::{Mutability, Ty, TyCtxt, TyKind},
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind {
    Requires,
    Ensures,
}

impl Kind {
    pub(super) fn attribute(self) -> &'static str {
        match self {
            Self::Requires => "rust_requires",
            Self::Ensures => "rust_ensures",
        }
    }
}

/// Decode the call representation used by safety-tags 0.9 for slicing and
/// rebinding. Only free functions are predicates. Rust methods are AssocFn.
pub(crate) enum RustPredicate<'a, 'tcx> {
    Requires {
        function: DefId,
        first: &'a ContractExpr<'tcx>,
        rest: &'a [ContractExpr<'tcx>],
    },
    Ensures {
        function: DefId,
    },
}

impl<'a, 'tcx> RustPredicate<'a, 'tcx> {
    pub(crate) fn from_property(tcx: TyCtxt<'tcx>, property: &'a Property<'tcx>) -> Option<Self> {
        let args = safety_tags::spec::ValidNumArgs::from_property(property)?;
        let [condition] = args.condition else {
            return None;
        };
        let ContractExpr::MethodCall {
            receiver,
            method,
            args,
        } = &condition.lhs
        else {
            return None;
        };
        if condition.op != RelOp::Eq || !matches!(condition.rhs, ContractExpr::Const(1)) {
            return None;
        }
        let function = *method;
        if tcx.def_kind(function) != DefKind::Fn {
            return None;
        }
        match property.contract_kind() {
            super::ContractKind::Precond => Some(Self::Requires {
                function,
                first: receiver,
                rest: args,
            }),
            super::ContractKind::Postcond => Some(Self::Ensures { function }),
            _ => None,
        }
    }
}

fn scalar(ty: Ty<'_>) -> bool {
    matches!(ty.kind(), TyKind::Int(_) | TyKind::Uint(_) | TyKind::Bool)
}

fn input(ty: Ty<'_>) -> bool {
    scalar(ty) || matches!(ty.kind_ref(), TyKind::Ref(_, t, Mutability::Not) if scalar(*t))
}

fn readable(op: &Operand<'_>) -> bool {
    match op {
        Operand::Copy(p) | Operand::Move(p) => {
            matches!(&p.projection[..], [] | [ProjectionElem::Deref])
        }
        Operand::Constant(c) => scalar(c.const_.ty()),
        _ => false,
    }
}

fn pure_value(rv: &Rvalue<'_>) -> bool {
    match rv {
        Rvalue::Use(op, ..) | Rvalue::UnaryOp(UnOp::Not, op) => readable(op),
        Rvalue::BinaryOp(op, operands) => {
            matches!(
                op,
                BinOp::Eq
                    | BinOp::Ne
                    | BinOp::Lt
                    | BinOp::Le
                    | BinOp::Gt
                    | BinOp::Ge
                    | BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul
                    | BinOp::BitAnd
                    | BinOp::BitOr
                    | BinOp::BitXor
            ) && readable(&operands.0)
                && readable(&operands.1)
        }
        _ => false,
    }
}

/// Reject side effects, partial operations and recursion before a predicate
/// can become an entry assumption. Helpers must obey the same restrictions.
fn supported(tcx: TyCtxt<'_>, id: DefId, depth: usize, remaining: &mut usize) -> bool {
    if depth >= crate::limit::MAX_INLINE_DEPTH
        || !id.is_local()
        || tcx.def_kind(id) != DefKind::Fn
        || tcx.generics_of(id).count() != 0
        || !tcx.is_mir_available(id)
        || super::attr::declaration_attrs(tcx, id)
            .iter()
            .any(super::attr::has_requirement)
        || tcx.fn_sig(id).skip_binder().safety() != Safety::Safe
    {
        return false;
    }
    let body = tcx.optimized_mir(id);
    if rustc_data_structures::graph::is_cyclic(&body.basic_blocks)
        || !scalar(body.return_ty())
        || body.local_decls.iter().any(|d| !input(d.ty))
    {
        return false;
    }
    for block in body.basic_blocks.iter() {
        let Some(left) = remaining.checked_sub(block.statements.len() + 1) else {
            return false;
        };
        *remaining = left;
        for stmt in &block.statements {
            match &stmt.kind {
                StatementKind::Assign(a) if a.0.projection.is_empty() && pure_value(&a.1) => {}
                StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::Nop => {}
                _ => return false,
            }
        }
        match &block.rapx_terminator().kind {
            TerminatorKind::Return | TerminatorKind::Goto { .. } => {}
            TerminatorKind::SwitchInt { discr, .. } if readable(discr) => {}
            TerminatorKind::Call {
                func,
                args,
                destination,
                target: Some(_),
                ..
            } if destination.projection.is_empty()
                && args.iter().all(|a| readable(&a.node))
                && dep_callee_def_id(func)
                    .is_some_and(|callee| supported(tcx, callee, depth + 1, remaining)) => {}
            _ => return false,
        }
    }
    true
}

pub(super) fn bind<'tcx>(
    tcx: TyCtxt<'tcx>,
    target: DefId,
    attr: &syn::Attribute,
    span: rustc_span::Span,
    kind: Kind,
) -> Result<Property<'tcx>, String> {
    let post = kind == Kind::Ensures;
    let name = attr
        .parse_args::<syn::Ident>()
        .map_err(|_| "expected a predicate function name")?
        .to_string();
    let local = target
        .as_local()
        .ok_or("expected a local contract target")?;
    if tcx.def_kind(target) != DefKind::Fn {
        return Err("Rust predicates currently require a free function".into());
    }
    let module = tcx.parent_module_from_def_id(local);
    let predicate = tcx
        .module_children_local(module.to_local_def_id())
        .iter()
        .filter(|child| child.ident.as_str() == name)
        .filter_map(|child| child.res.opt_def_id())
        .find(|&id| tcx.def_kind(id) == DefKind::Fn && tcx.parent(id) == module.to_def_id())
        .ok_or_else(|| format!("no function `{name}` in the target module"))?;
    // For expression macros, show the source attribute in the proof report.
    let label = if span.from_expansion() && name.starts_with("__rapx_rust_") {
        tcx.sess
            .source_map()
            .span_to_snippet(span.source_callsite())
            .ok()
            .filter(|text| text.starts_with("#[") && text.ends_with(']'))
            .map(|text| text.split_whitespace().collect::<Vec<_>>().join(" "))
            .unwrap_or(name)
    } else {
        name
    };
    let mut remaining = crate::limit::MAX_INLINE_MIR_ITEMS;
    if predicate == target || !supported(tcx, predicate, 0, &mut remaining) {
        return Err(format!(
            "unsupported Rust predicate `{label}`: expected a pure scalar function without additional requirements"
        ));
    }
    let sig = tcx.fn_sig(target).skip_binder();
    let params = sig.inputs().skip_binder();
    let pred = tcx.fn_sig(predicate).skip_binder();
    let inputs = pred.inputs().skip_binder();
    if !pred.output().skip_binder().is_bool()
        || inputs.len() != params.len() + usize::from(post)
        || !params
            .iter()
            .zip(inputs)
            .all(|(a, b)| match (a.kind(), b.kind()) {
                (TyKind::Ref(_, x, Mutability::Not), TyKind::Ref(_, y, Mutability::Not)) => x == y,
                _ => a == b,
            })
        || (post
            && !matches!(inputs[params.len()].kind_ref(), TyKind::Ref(_, t, Mutability::Not) if *t == sig.output().skip_binder()))
    {
        return Err(format!(
            "signature mismatch for `{label}`: expected the target inputs{} and a bool result",
            if post { " followed by &ReturnType" } else { "" }
        ));
    }
    // The existing call expression keeps all dependencies visible to the slicer.
    let mut operands = (1..=params.len())
        .chain(post.then_some(0))
        .map(|n| ContractExpr::Place(ContractPlace::local(n, Vec::new())));
    let call = ContractExpr::MethodCall {
        receiver: Box::new(operands.next().ok_or("a predicate must have an argument")?),
        method: predicate,
        args: operands.collect(),
    };
    let condition = NumericPredicate::new(call, RelOp::Eq, ContractExpr::Const(1));
    let mut property = Property::new_atom(
        PropertyKind::ValidNum,
        vec![PropertyArg::Predicates(vec![condition])],
    );
    property.set_origin(label, Vec::new());
    Ok(property)
}
