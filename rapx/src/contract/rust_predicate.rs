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
    mir::{
        AssertKind, BinOp, Operand, ProjectionElem, Rvalue, StatementKind, TerminatorKind, UnOp,
    },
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

/// Decode the call representation used by safety-tags for slicing and
/// rebinding of scalar preconditions and postconditions.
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
        // Struct queries need receiver binding (including borrowing an owned
        // return place), even when spelled as a free function.
        if tcx.def_kind(function) != DefKind::Fn
            || super::attr::declaration_attrs(tcx, function)
                .iter()
                .any(|attr| crate::compat::contract_attr_matches(attr, &[], "tag"))
            || matches!(tcx.fn_sig(function).skip_binder().inputs().skip_binder(), [ty] if ty.peel_refs().ty_adt_def().is_some() || ty.is_raw_ptr())
        {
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

fn pure_value(rv: &Rvalue<'_>, post: bool) -> bool {
    match rv {
        Rvalue::Use(op, ..) | Rvalue::UnaryOp(UnOp::Not, op) => readable(op),
        Rvalue::BinaryOp(op, operands) => {
            (matches!(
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
            ) || (post && *op == BinOp::Rem))
                && readable(&operands.0)
                && readable(&operands.1)
        }
        _ => false,
    }
}

/// Reject side effects, partial operations and recursion before a predicate
/// can become an entry assumption. Helpers must obey the same restrictions.
fn supported(tcx: TyCtxt<'_>, id: DefId, depth: usize, remaining: &mut usize, post: bool) -> bool {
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
                StatementKind::Assign(a) if a.0.projection.is_empty() && pure_value(&a.1, post) => {
                }
                StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::Nop => {}
                _ => return false,
            }
        }
        match &block.rapx_terminator().kind {
            TerminatorKind::Return | TerminatorKind::Goto { .. } => {}
            TerminatorKind::SwitchInt { discr, .. } if readable(discr) => {}
            // Postconditions must prove this assertion on the executing branch.
            TerminatorKind::Assert { cond, msg, .. }
                if post && readable(cond) && matches!(&**msg, AssertKind::RemainderByZero(_)) => {}
            TerminatorKind::Call {
                func,
                args,
                destination,
                target: Some(_),
                ..
            } if destination.projection.is_empty()
                && args.iter().all(|a| readable(&a.node))
                && dep_callee_def_id(func)
                    .is_some_and(|callee| supported(tcx, callee, depth + 1, remaining, post)) => {}
            _ => return false,
        }
    }
    true
}

fn module_predicate(tcx: TyCtxt<'_>, target: DefId, name: &str) -> Option<DefId> {
    let module = tcx.parent_module_from_def_id(target.as_local()?);
    tcx.module_children_local(module.to_local_def_id())
        .iter()
        .filter(|child| child.ident.as_str() == name)
        .filter_map(|child| child.res.opt_def_id())
        .find(|&id| tcx.def_kind(id) == DefKind::Fn && tcx.parent(id) == module.to_def_id())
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
    if tcx.def_kind(target) != DefKind::Fn {
        return Err("Rust predicates currently require a free function".into());
    }
    let predicate = module_predicate(tcx, target, &name)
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
    if predicate == target || !supported(tcx, predicate, 0, &mut remaining, post) {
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

/// Resolve tags declared next to a struct or in its own inherent impls.
/// Only explicit attributes participate, regardless of the generated function name.
pub(super) fn project_tag(
    tcx: TyCtxt<'_>,
    owner: DefId,
    name: &str,
) -> Result<Option<DefId>, String> {
    let Some(local) = owner.as_local() else {
        return Ok(None);
    };
    let module = tcx.parent_module_from_def_id(local);
    let functions = tcx
        .module_children_local(module.to_local_def_id())
        .iter()
        .filter_map(|child| child.res.opt_def_id())
        .filter(|&id| {
            id.is_local() && tcx.def_kind(id) == DefKind::Fn && tcx.parent(id) == module.to_def_id()
        });
    let associated = tcx
        .inherent_impls(owner)
        .iter()
        .copied()
        .filter(|&id| {
            id.is_local() && tcx.type_of(id).skip_binder() == tcx.type_of(owner).skip_binder()
        })
        .flat_map(|id| tcx.associated_items(id).in_definition_order())
        .map(|item| item.def_id)
        .filter(|&id| tcx.def_kind(id) == DefKind::AssocFn);
    let mut found = None;
    for id in functions.chain(associated) {
        for attr in super::attr::declaration_attrs(tcx, id) {
            if !crate::compat::contract_attr_matches(attr, &[], "tag") {
                continue;
            }
            let text = crate::compat::attribute_to_string(attr);
            let tag = safety_tags::syntax::scoped_attribute(&text, &[])
                .ok()
                .flatten()
                .and_then(|(_, attr)| attr.parse_args::<syn::Ident>().ok());
            if !tag.is_some_and(|id| id == name) {
                continue;
            }
            if !name.starts_with(char::is_uppercase) {
                return Err(format!(
                    "project tag `{name}` must start with an uppercase letter"
                ));
            }
            if found.replace(id).is_some() {
                return Err(format!("ambiguous project tag `{name}`"));
            }
        }
    }
    Ok(found)
}

pub(super) enum InvariantSource {
    Method,
    Named,
    Tag(DefId, Vec<String>),
}

/// Infer all type arguments together so repeated parameters must agree.
/// Recheck the concrete signature and bounds in the caller's environment.
pub(crate) fn generic_tag_matches<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: DefId,
    predicate: DefId,
    actual: &[Ty<'tcx>],
) -> bool {
    use rustc_infer::infer::TyCtxtInferExt;
    use rustc_infer::traits::{Obligation, ObligationCause};
    use rustc_middle::ty::{GenericParamDefKind, TypeVisitableExt, TypingMode};
    use rustc_trait_selection::traits::query::evaluate_obligation::InferCtxtExt as _;
    let params = tcx.generics_of(predicate);
    if tcx.def_kind(predicate) != DefKind::Fn
        || params.own_params.is_empty()
        || params
            .own_params
            .iter()
            .any(|p| !matches!(p.kind, GenericParamDefKind::Type { .. }))
    {
        return false;
    }
    let infcx = tcx.infer_ctxt().build(TypingMode::PostAnalysis);
    let args = infcx.fresh_args_for_item(rustc_span::DUMMY_SP, predicate);
    let sig = tcx.fn_sig(predicate).instantiate(tcx, args).skip_norm_wip();
    let inputs = sig.inputs().skip_binder();
    let env = tcx.param_env(owner);
    let cause = ObligationCause::dummy();
    if inputs.len() != actual.len()
        || !inputs.iter().zip(actual).all(|(&formal, &field)| {
            crate::compat::infer_types_equal(&infcx, &cause, env, formal, field)
        })
    {
        return false;
    }
    let args = infcx.deeply_resolve_ignoring_regions(args);
    if args.has_infer()
        || tcx
            .fn_sig(predicate)
            .instantiate(tcx, args)
            .skip_norm_wip()
            .inputs()
            .skip_binder()
            != actual
    {
        return false;
    }
    tcx.clauses_of(predicate)
        .instantiate(tcx, args)
        .clauses
        .iter()
        .all(|clause| {
            let obligation = Obligation::new(
                tcx,
                cause.clone(),
                env,
                clause.skip_norm_wip().as_predicate(),
            );
            infcx
                .evaluate_obligation(&obligation)
                .is_ok_and(|result| result.must_apply_modulo_regions())
        })
}

/// Bind a project traversal to a loop local. The proof still has to match
/// the predicate's edge with the cursor update and establish the entry fact.
pub(super) fn bind_cursor<'tcx>(
    tcx: TyCtxt<'tcx>,
    context: DefId,
    method: DefId,
    name: &str,
    arg: String,
    cursor: rustc_middle::mir::Local,
) -> Result<Property<'tcx>, String> {
    let ty = tcx.optimized_mir(context).local_decls[cursor].ty;
    let sig = tcx.fn_sig(method).skip_binder();
    let matches = if tcx.generics_of(method).own_params.is_empty() {
        sig.inputs().skip_binder() == [ty]
    } else {
        generic_tag_matches(tcx, context, method, &[ty])
    };
    if !ty.is_raw_ptr()
        || !matches
        || sig.safety() != Safety::Safe
        || super::attr::declaration_attrs(tcx, method)
            .iter()
            .any(super::attr::has_requirement)
        || crate::analysis::recursive::traversal::infer(tcx, method).is_none()
    {
        return Err(format!(
            "expected a read-only traversal `{name}({ty}) -> bool`"
        ));
    }
    let call = ContractExpr::MethodCall {
        receiver: Box::new(ContractExpr::Place(ContractPlace::local(
            cursor.as_usize(),
            vec![],
        ))),
        method,
        args: Vec::new(),
    };
    let mut fact = Property::from_numeric_predicates(vec![NumericPredicate::new(
        call,
        RelOp::Eq,
        ContractExpr::Const(1),
    )]);
    fact.set_origin(name.to_owned(), vec![arg]);
    Ok(fact)
}

/// Bind a read-only predicate on the value being constructed or on the receiver.
/// Keep it as a method-call expression so field reads see the current heap.
pub(super) fn bind_invariant<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: DefId,
    context: DefId,
    name: &str,
    source: InvariantSource,
) -> Result<Property<'tcx>, String> {
    use crate::util::fn_info::{FnKind, get_type, wrapped_self_variant};
    let ty = tcx.type_of(owner).skip_binder();
    let method = || super::resolve::resolve_inherent_method(tcx, ty, name);
    let (predicate, fields) = match &source {
        InvariantSource::Method => (method(), vec![]),
        InvariantSource::Named => (module_predicate(tcx, owner, name).or_else(method), vec![]),
        InvariantSource::Tag(id, args) if *args == ["self"] => (Some(*id), vec![]),
        InvariantSource::Tag(id, args) => (
            Some(*id),
            args.iter()
                .map(|arg| {
                    super::place::resolve_next_field(tcx, ty, arg)
                        .ok_or_else(|| format!("unknown field `{arg}` for project tag `{name}`"))
                })
                .collect::<Result<Vec<_>, _>>()?,
        ),
    };
    let predicate =
        predicate.ok_or_else(|| format!("cannot resolve Rust invariant `{name}` on {ty}"))?;
    let sig = tcx.fn_sig(predicate).skip_binder();
    let inputs = sig.inputs().skip_binder();
    let generic = !tcx.generics_of(predicate).own_params.is_empty();
    let matches_input = if fields.is_empty() {
        !generic
            && matches!(inputs, [arg] if matches!(arg.kind_ref(), TyKind::Ref(_, inner, Mutability::Not) if *inner == ty))
    } else {
        let actual: Vec<_> = fields.iter().map(|&(_, ty)| ty).collect();
        actual.iter().all(|&ty| scalar(ty) || ty.is_raw_ptr())
            && if generic {
                generic_tag_matches(tcx, owner, predicate, &actual)
            } else {
                inputs == actual.as_slice()
            }
    };
    if !matches_input || !sig.output().skip_binder().is_bool() || sig.safety() != Safety::Safe {
        let expected = if fields.is_empty() {
            format!("&{ty}")
        } else {
            fields
                .iter()
                .map(|(_, t)| t.to_string())
                .collect::<Vec<_>>()
                .join(", ")
        };
        return Err(format!(
            "signature mismatch for Rust invariant `{name}`: expected fn({expected}) -> bool"
        ));
    }
    if !predicate.is_local()
        || super::attr::declaration_attrs(tcx, predicate)
            .iter()
            .any(super::attr::has_requirement)
        || !(crate::vm::inline::pointer_query(tcx, predicate)
            || (crate::vm::method_cache::stable_contract_query(tcx, predicate)
                && !rustc_data_structures::graph::is_cyclic(
                    &tcx.optimized_mir(predicate).basic_blocks,
                )))
    {
        return Err(format!(
            "unsupported Rust invariant `{name}`: expected a supported read-only query"
        ));
    }
    let constructor = get_type(tcx, context) == FnKind::Constructor;
    let root = if constructor { 0 } else { 1 };
    let prefix = constructor && wrapped_self_variant(tcx, context).is_some();
    let place = |field: Option<usize>| {
        let path = prefix.then_some(0).into_iter().chain(field).collect();
        ContractExpr::Place(ContractPlace::local(root, path))
    };
    // MethodCall stores the first input separately, even for free functions.
    let mut indices = fields.into_iter().map(|(index, _)| index);
    let call = ContractExpr::MethodCall {
        receiver: Box::new(place(indices.next())),
        method: predicate,
        args: indices.map(|index| place(Some(index))).collect(),
    };
    let mut fact = Property::from_numeric_predicates(vec![NumericPredicate::new(
        call,
        RelOp::Eq,
        ContractExpr::Const(1),
    )]);
    let args = match source {
        InvariantSource::Tag(_, args) => args,
        _ => Vec::new(),
    };
    fact.set_origin(name.to_owned(), args);
    Ok(fact)
}
