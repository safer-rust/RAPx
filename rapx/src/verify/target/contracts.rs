//! Resolve preconditions and rebind contracts inherited from unsafe callees.

use super::{SafetyFlowAnalysis, VerifyTargetCollector, is_marked_body};
use crate::analysis::safety_flow::is_unsafe_fn;
use crate::compat::MirTerminatorExt as _;
use crate::contract::{
    ContractExpr, ContractKind, ContractPlace, PlaceBase, Property, PropertyArg, PropertyKind,
    attr::{CollectedProperties, function_has_rapx_struct_invariant},
    registry::ContractRegistry,
};
use crate::util::mir_utils::is_std_crate_def_id;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;
use std::{collections::HashSet, sync::Arc};

/// Trace a call operand through unique copies or shared reborrows to an outer parameter.
///
/// Reject reassigned locals: without a reaching-definition check, selecting one
/// of several writes could attach the wrong precondition to the wrapper.
fn call_arg_to_outer_param(
    op: &rustc_middle::mir::Operand<'_>,
    body: &rustc_middle::mir::Body<'_>,
) -> Option<usize> {
    let local = match op {
        rustc_middle::mir::Operand::Copy(p) | rustc_middle::mir::Operand::Move(p)
            if p.projection.is_empty() =>
        {
            p.local
        }
        _ => return None,
    };
    let mut current = local;
    let mut seen = HashSet::new();
    loop {
        if !seen.insert(current) {
            return None;
        }
        let mut source = None;
        for bb in body.basic_blocks.iter() {
            for stmt in &bb.statements {
                let rustc_middle::mir::StatementKind::Assign(assign) = &stmt.kind else {
                    continue;
                };
                let (dest, rvalue) = &**assign;
                if dest.local != current {
                    continue;
                }
                if !dest.projection.is_empty() || source.is_some() {
                    return None;
                }
                source = match rvalue {
                    rustc_middle::mir::Rvalue::Use(
                        rustc_middle::mir::Operand::Copy(p) | rustc_middle::mir::Operand::Move(p),
                        ..,
                    ) if p.projection.is_empty() => Some(p.local),
                    rustc_middle::mir::Rvalue::Ref(_, rustc_middle::mir::BorrowKind::Shared, p)
                        if p.projection.as_ref() == [rustc_middle::mir::ProjectionElem::Deref]
                            && body.local_decls[p.local].ty == body.local_decls[current].ty =>
                    {
                        Some(p.local)
                    }
                    _ => return None,
                };
            }
            if let rustc_middle::mir::TerminatorKind::Call { destination, .. } =
                &bb.rapx_terminator().kind
                && destination.local == current
            {
                return None;
            }
        }
        let cidx = current.as_usize();
        if cidx >= 1 && cidx <= body.arg_count {
            return source.is_none().then_some(cidx - 1);
        }
        current = source?;
    }
}

/// Rebind a callee contract to parameters of its enclosing function.
///
/// Returns `false` when an argument cannot be traced to a parameter. The
/// caller drops that property because it cannot express it as a precondition.
fn rebind_property_to_args<'tcx>(
    prop: &mut Property<'tcx>,
    args: &[rustc_middle::mir::Operand<'tcx>],
    callee_args: &rustc_middle::ty::GenericArgs<'tcx>,
    body: &rustc_middle::mir::Body<'tcx>,
) -> bool {
    match prop {
        Property::Atom(atom) => {
            let mut ok = true;
            for arg in &mut atom.args {
                if !rebind_property_arg(arg, args, callee_args, body) {
                    ok = false;
                }
            }
            ok
        }
        Property::And(and) => {
            let mut ok = true;
            for conjunct in &mut and.conjuncts {
                if !rebind_property_to_args(conjunct, args, callee_args, body) {
                    ok = false;
                }
            }
            ok
        }
        Property::Or(or) => {
            // Unlike `And`, an `Or` whose disjuncts were individually filtered
            // would leave orphaned place-less disjuncts (e.g. `ValidPtr`'s
            // `Size(T, 0) || Deref(p)` keeps `Size` after `Deref` is dropped,
            // and `Size(u8, 0)` then reads as `Failed`).  Treat `Or` as
            // all-or-nothing too: if any disjunct cannot be restated, drop the
            // whole disjunction.
            let mut ok = true;
            for disjunct in &mut or.disjuncts {
                if !rebind_property_to_args(disjunct, args, callee_args, body) {
                    ok = false;
                }
            }
            ok
        }
    }
}

fn rebind_property_arg<'tcx>(
    arg: &mut PropertyArg<'tcx>,
    args: &[rustc_middle::mir::Operand<'tcx>],
    callee_args: &rustc_middle::ty::GenericArgs<'tcx>,
    body: &rustc_middle::mir::Body<'tcx>,
) -> bool {
    match arg {
        PropertyArg::Expr(expr) => rebind_expr(expr, args, callee_args, body),
        PropertyArg::ForEach(expr) => rebind_expr(expr, args, callee_args, body),
        PropertyArg::Predicates(preds) => {
            let mut ok = true;
            for p in preds {
                if !rebind_expr(&mut p.lhs, args, callee_args, body) {
                    ok = false;
                }
                if !rebind_expr(&mut p.rhs, args, callee_args, body) {
                    ok = false;
                }
            }
            ok
        }
        // Resolve the leaf callee's type parameter to the concrete type
        // argument passed at the call site (e.g. `NonNull::<Node<T>>::as_mut`'s
        // `Ptr2Ref(self, T)` -> `Ptr2Ref(self, Node<T>)`).
        PropertyArg::Ty(ty) => {
            rebind_ty(ty, callee_args);
            true
        }
        _ => true,
    }
}

fn rebind_expr<'tcx>(
    expr: &mut ContractExpr<'tcx>,
    args: &[rustc_middle::mir::Operand<'tcx>],
    callee_args: &rustc_middle::ty::GenericArgs<'tcx>,
    body: &rustc_middle::mir::Body<'tcx>,
) -> bool {
    match expr {
        ContractExpr::Place(place) => rebind_place(place, args, body),
        ContractExpr::MethodCall {
            receiver,
            args: method_args,
            ..
        } => {
            let mut ok = rebind_expr(receiver, args, callee_args, body);
            for arg in method_args {
                ok &= rebind_expr(arg, args, callee_args, body);
            }
            ok
        }
        ContractExpr::Len(inner, _) | ContractExpr::IsEmpty(inner, _) => {
            rebind_expr(inner, args, callee_args, body)
        }
        ContractExpr::SizeOf(ty) => {
            rebind_ty(ty, callee_args);
            true
        }
        ContractExpr::AlignOf(ty) => {
            rebind_ty(ty, callee_args);
            true
        }
        ContractExpr::IndexAccess { slice, index } => {
            let a = rebind_expr(slice, args, callee_args, body);
            let b = rebind_expr(index, args, callee_args, body);
            a && b
        }
        ContractExpr::Binary { lhs, rhs, .. } => {
            let a = rebind_expr(lhs, args, callee_args, body);
            let b = rebind_expr(rhs, args, callee_args, body);
            a && b
        }
        ContractExpr::Memory { ptr: expr, .. } | ContractExpr::Unary { expr, .. } => {
            rebind_expr(expr, args, callee_args, body)
        }
        ContractExpr::If {
            cond,
            then_expr,
            else_expr,
        } => {
            let a = rebind_expr(&mut cond.lhs, args, callee_args, body);
            let b = rebind_expr(&mut cond.rhs, args, callee_args, body);
            let c = rebind_expr(then_expr, args, callee_args, body);
            let d = rebind_expr(else_expr, args, callee_args, body);
            a && b && c && d
        }
        _ => true,
    }
}

/// Replace a leaf callee's type parameter (`TyKind::Param`) with the concrete
/// type argument passed at the call site.
fn rebind_ty<'tcx>(
    ty: &mut rustc_middle::ty::Ty<'tcx>,
    callee_args: &rustc_middle::ty::GenericArgs<'tcx>,
) {
    if let rustc_middle::ty::TyKind::Param(param) = ty.kind()
        && let Some(actual) = callee_args
            .get(param.index as usize)
            .and_then(|a| a.as_type())
    {
        *ty = actual;
    }
}

fn rebind_place<'tcx>(
    place: &mut ContractPlace,
    args: &[rustc_middle::mir::Operand<'tcx>],
    body: &rustc_middle::mir::Body<'tcx>,
) -> bool {
    rebind_base(&mut place.base, args, body)
}

fn rebind_base<'tcx>(
    base: &mut PlaceBase,
    args: &[rustc_middle::mir::Operand<'tcx>],
    body: &rustc_middle::mir::Body<'tcx>,
) -> bool {
    // A contract references the leaf callee's arguments either as a 0-based
    // `Arg(i)` (std JSON contracts) or as a MIR `Local(k)` (inline
    // `#[rapx::requires]`, where local 1..=arg_count are the parameters). Map
    // both onto the argument index, then trace that argument back to this
    // callee's parameter. `Local(0)`/`Return` name the return value and cannot
    // be restated as a precondition.
    let arg_idx = match *base {
        PlaceBase::Arg(i) => Some(i),
        PlaceBase::Local(k) if k >= 1 => Some(k - 1),
        _ => return false,
    };
    match arg_idx
        .and_then(|i| args.get(i))
        .and_then(|op| call_arg_to_outer_param(op, body))
    {
        Some(outer) => {
            *base = PlaceBase::Arg(outer);
            true
        }
        None => false,
    }
}

/// Collect preconditions inherited through an unsafe callee's call chain.
///
/// For an unannotated wrapper, inspect its unsafe calls and rebind their
/// contracts to the wrapper's parameters. Continue recursively through
/// unannotated callees.
///
/// `visited` tracks the active recursion path and prevents cycles.
fn resolve_chain_contracts<'tcx>(
    tcx: TyCtxt<'tcx>,
    declared: &mut ContractRegistry<'tcx>,
    callee_def_id: DefId,
    flows: &mut SafetyFlowAnalysis<'tcx>,
    visited: &mut HashSet<DefId>,
) -> CollectedProperties<'tcx> {
    if !visited.insert(callee_def_id) {
        return CollectedProperties::default();
    }

    let Some(unit) = flows.function(callee_def_id) else {
        visited.remove(&callee_def_id);
        return CollectedProperties::default();
    };

    let body = tcx.optimized_mir(callee_def_id);
    let mut contracts = CollectedProperties::default();

    for site in unit.calls() {
        let Some((sub_def_id, callee_args)) = site.direct_callee(body) else {
            continue;
        };
        let mut reqs = declared.requires(sub_def_id).clone();

        if reqs.is_empty() && is_std_crate_def_id(tcx, sub_def_id) {
            reqs.properties = crate::contract::registry::query_json_contracts(tcx, sub_def_id);
        }

        if reqs.is_empty() {
            reqs = resolve_chain_contracts(tcx, declared, sub_def_id, flows, visited);
        }

        // Rebind the leaf callee's argument references onto this
        // callee's parameters (e.g. `ptr::write`'s `self` -> this
        // callee's pointer argument), dropping contracts whose arguments
        // are internal temporaries that can't be restated on this
        // callee's parameters. Also resolve the leaf's type parameters
        // to the concrete type arguments passed at the call site.
        reqs.properties
            .retain_mut(|req| rebind_property_to_args(req, &site.args, &callee_args, body));

        contracts.properties.extend(reqs.properties);
        contracts.diagnostics.extend(reqs.diagnostics);
    }

    visited.remove(&callee_def_id);
    contracts
}

impl<'tcx> VerifyTargetCollector<'tcx> {
    /// Resolve and cache preconditions for a callee.
    ///
    /// Trait methods use declaration annotations; other callees use their own.
    /// Fall back to bundled standard-library JSON, then call-chain contracts when
    /// `follow_chain` is enabled. Unresolved callees normally receive `Unknown`;
    /// empty JSON entries and some verified targets need no requirements.
    ///
    /// Call-site obligations use `follow_chain = true`. A function's own entry
    /// assumptions use `false` so its internal calls cannot add assumptions.
    pub(super) fn get_fn_contracts(
        &mut self,
        callee_def_id: DefId,
        follow_chain: bool,
    ) -> Arc<CollectedProperties<'tcx>> {
        let tcx = self.tcx;
        let declared = &mut self.contracts;
        // A trait can be in the standard library while its impl is not.
        let declaration = crate::contract::trait_method_or_self(tcx, callee_def_id);
        let is_std = is_std_crate_def_id(tcx, declaration);

        self.fn_contract_cache
            .entry((callee_def_id, follow_chain))
            .or_insert_with(|| {
                let mut requires = declared.requires(callee_def_id).clone();

                if requires.is_empty() && is_std {
                    requires.properties =
                        crate::contract::registry::query_json_contracts(tcx, callee_def_id);
                }

                if requires.is_empty() && follow_chain {
                    let mut visited = HashSet::new();
                    requires = resolve_chain_contracts(
                        tcx,
                        declared,
                        callee_def_id,
                        &mut self.flows,
                        &mut visited,
                    );
                    if requires.is_empty() {
                        // Safe callees, intrinsics, and verified bodies need no JSON contract.
                        let is_intrinsic =
                            crate::def_ids::intrinsic_api::is_intrinsic(tcx, callee_def_id);
                        let has_json_entry = is_std
                            && crate::contract::registry::get_std_contracts_from_json(
                                tcx,
                                callee_def_id,
                            )
                            .is_some();
                        let is_verify_target = callee_def_id
                            .as_local()
                            .is_some_and(|id| is_marked_body(tcx, id));
                        if is_unsafe_fn(tcx, callee_def_id)
                            && !is_intrinsic
                            && !has_json_entry
                            && !is_verify_target
                        {
                            let path =
                                crate::util::name::get_cleaned_def_path_name(tcx, callee_def_id);
                            rap_warn!("no safety contracts found for callee \"{path}\"");
                        }
                    } else {
                        let path = crate::util::name::get_cleaned_def_path_name(tcx, callee_def_id);
                        rap_debug!(
                            "resolved {} safety contract(s) for callee \"{path}\" via call chain",
                            requires.properties.len()
                        );
                    }
                }

                if requires.is_empty() {
                    // An empty JSON contract or a verified body without obligations needs no requirements.
                    let has_json_entry = is_std
                        && crate::contract::registry::get_std_contracts_from_json(
                            tcx,
                            callee_def_id,
                        )
                        .is_some();
                    let is_verify_target = callee_def_id
                        .as_local()
                        .is_some_and(|id| is_marked_body(tcx, id));
                    let verified_body_has_no_obligations = follow_chain
                        && is_verify_target
                        && !function_has_rapx_struct_invariant(tcx, callee_def_id)
                        && self
                            .flows
                            .function(callee_def_id)
                            .is_some_and(|flow| flow.operations.is_empty());
                    if !has_json_entry
                        && (!is_verify_target
                            || (follow_chain && !verified_body_has_no_obligations))
                    {
                        requires
                            .properties
                            .push(Property::new_simple(crate::contract::PropertyKind::Unknown));
                    }
                }

                // A malformed clause is still an obligation at the call site.
                if follow_chain
                    && !requires.diagnostics.is_empty()
                    && !requires.properties.iter().any(|property| {
                        property.kind() == Some(PropertyKind::Unknown)
                            && property.contract_kind() != ContractKind::Option_
                    })
                {
                    requires
                        .properties
                        .push(Property::new_atom(PropertyKind::Unknown, Vec::new()));
                }
                Arc::new(requires)
            })
            .clone()
    }
}
