//! Bind operations, invariants and contracts to one verification attempt.

use super::{FunctionTarget, VerifyTargetCollector};
use crate::analysis::dataflow::pointer_effect::{AliasProducer, alias_producer};
use crate::analysis::dataflow::{
    call_summary::{CallEffect, VerifierCallSemantics, effects},
    call_write, pointer_copy,
};
use crate::analysis::safety_flow::{is_drop_impl, is_unsafe_fn};
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::compat::{FxHashMap, MirTerminatorExt as _};
use crate::contract::{
    self, ContractExpr, ContractKind, ContractPlace, MirBase as _, NumericPredicate, PlaceBase,
    Property, PropertyArg, PropertyKind, RelOp, UnaryOp,
    attr::{bind_alive_regions, get_struct_invariants_from_annotation},
    resolve::int_type_min_max,
    type_invariants::build_type_invariants_for_fn_params,
};
use crate::def_ids::{diagnostic_api, intrinsic_api, other_api};
use crate::util::{
    fn_info::{FnKind, get_adt_def_id_by_adt_method, get_type},
    mir_utils::has_contract_attr,
    resolve,
};
use crate::verify::{
    checkpoint::{Checkpoint, CheckpointKind, Checkpoints},
    path::CalleeBodies,
};
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{BinOp, Body, NonDivergingIntrinsic, Operand, Rvalue, StatementKind, TerminatorKind},
    ty::{EarlyBinder, Instance, InstanceKind, Mutability, Ty, TyCtxt, TyKind},
};
use std::collections::{HashMap, HashSet};

/// Direct safe calls with an explicit Rust precondition also need a checkpoint.
pub(super) fn safe_predicate_calls<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
) -> impl Iterator<Item = Checkpoint<'tcx>> {
    tcx.optimized_mir(caller)
        .basic_blocks
        .iter_enumerated()
        .filter_map(move |(block, data)| {
            let (func, args, destination) = match &data.rapx_terminator().kind {
                TerminatorKind::Call {
                    func,
                    args,
                    destination,
                    ..
                } => (func, args, Some(destination.local)),
                TerminatorKind::TailCall { func, args, .. } => (func, args, None),
                _ => return None,
            };
            let callee = crate::util::mir_utils::dep_callee_def_id(func)?;
            if !has_contract_attr(tcx, callee.as_local()?, "rust_requires")
                || is_unsafe_fn(tcx, callee)
            {
                return None;
            }
            Some(Checkpoint {
                caller,
                callee: Some(callee),
                block,
                args: args.iter().map(|arg| arg.node.clone()).collect(),
                kind: CheckpointKind::UnsafeCall,
                requires: Vec::new(),
                destination,
                is_mut_ref: false,
                stmt_index: data.statements.len(),
            })
        })
}

fn writable_property<'tcx>(source: usize, count: Option<usize>) -> Property<'tcx> {
    let arg = |index| PropertyArg::Expr(ContractExpr::Place(ContractPlace::arg(index)));
    contract::writable(arg(source), count.map(arg))
}

/// An explicit hazard can be guarded, for example by a Copy alternative.
/// Never turn that conditional obligation into an unconditional second check.
fn declares_alias(requires: &[Property<'_>], source: &ContractPlace) -> bool {
    let mut declared = false;
    for property in requires {
        property.visit_atoms(&mut |atom| {
            if atom.kind == PropertyKind::Alias
                && atom.contract_kind == ContractKind::Hazard
                && let [PropertyArg::Expr(ContractExpr::Place(place))] = atom.args.as_slice()
                && place.projections == source.projections
                && place.base.to_local() == source.base.to_local()
            {
                declared = true;
            }
        });
    }
    declared
}

/// Precondition of an unchecked integer operation on `ty`: the exact result of
/// `+`, `-` or `*` is in the range of `ty`, and a shift amount is less than the
/// bit width of `ty`. It is built here rather than read from JSON, because the
/// intrinsics are generic and `T::MIN` needs the concrete operand type.
fn unchecked_binop_requirement<'tcx>(tcx: TyCtxt<'tcx>, op: BinOp, ty: Ty<'tcx>) -> Property<'tcx> {
    let Some((min, max)) = int_type_min_max(tcx, ty) else {
        return Property::new_atom(PropertyKind::Unknown, Vec::new());
    };
    let arg = |index| {
        ContractExpr::Place(ContractPlace {
            base: PlaceBase::Arg(index),
            projections: Vec::new(),
        })
    };
    let predicates = match op {
        BinOp::ShlUnchecked | BinOp::ShrUnchecked => vec![
            NumericPredicate::new(arg(1), RelOp::Ge, ContractExpr::Const(0)),
            NumericPredicate::new(
                arg(1),
                RelOp::Lt,
                ContractExpr::Const(ty.primitive_size(tcx).bits().into()),
            ),
        ],
        _ => {
            let op = match op {
                BinOp::AddUnchecked => contract::BinOp::Add,
                BinOp::SubUnchecked => contract::BinOp::Sub,
                _ => contract::BinOp::Mul,
            };
            let result = ContractExpr::Binary {
                op,
                lhs: Box::new(arg(0)),
                rhs: Box::new(arg(1)),
            };
            // `int_type_min_max` gives the magnitude of a signed `MIN`.
            let min = if matches!(ty.kind(), TyKind::Int(_)) {
                ContractExpr::Unary {
                    op: UnaryOp::Neg,
                    expr: Box::new(ContractExpr::Const(min)),
                }
            } else {
                ContractExpr::Const(min)
            };
            vec![
                NumericPredicate::new(result.clone(), RelOp::Ge, min),
                NumericPredicate::new(result, RelOp::Le, ContractExpr::Const(max)),
            ]
        }
    };
    Property::new_atom(
        PropertyKind::ValidNum,
        vec![PropertyArg::Predicates(predicates)],
    )
}

/// Attach inferred write preconditions and alias hazards only to the call checkpoint.
fn implicit_call_checks<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    callee: DefId,
    func: &Operand<'tcx>,
    arg_count: usize,
    requires: &[Property<'tcx>],
) -> Vec<Property<'tcx>> {
    let mut checks = Vec::new();
    // Track a direct copy of a Box owner. Generic byte shuffles (such as
    // swaps) still rely on the VM to follow values to their final owners.
    if let Some(producer) = alias_producer(tcx, callee)
        && (!matches!(producer, AliasProducer::CopyMemory(_))
            || (pointer_copy::direct_copy_flow(tcx, callee).is_some()
                && crate::util::mir_utils::fn_def_first_type_arg(func)
                    .and_then(|ty| pointer_copy::box_owner(tcx, ty))
                    .is_some()))
        && producer.source() < arg_count
    {
        let mut source = ContractPlace::arg(producer.source());
        if crate::analysis::dataflow::pointer_flow::nonnull_ref_return(tcx, callee).is_some() {
            source
                .projections
                .push(contract::ContractProjection::Field { index: 0 });
        }
        if !declares_alias(requires, &source) {
            let mut alias = Property::new_atom(
                PropertyKind::Alias,
                vec![PropertyArg::Expr(ContractExpr::Place(source))],
            );
            alias.set_contract_kind(ContractKind::Hazard);
            // A null pointer produces None, hence no borrow.
            if other_api::pointer_reference_method(tcx, callee)
                .is_some_and(|(_, nullable)| nullable)
            {
                let null = Property::new_atom(PropertyKind::Null, alias.args().to_vec());
                checks.push(Property::new_or(vec![null, alias]));
            } else {
                checks.push(alias);
            }
        }
    }
    if VerifierCallSemantics::has_atomic_write_permission(tcx, callee) {
        return checks;
    }
    let effects = effects::lookup_effect(tcx, caller, Some(callee), func).unwrap_or_default();
    let mut writes: HashSet<usize> = effects.iter().flat_map(CallEffect::written_args).collect();
    if let Some(index) = call_write::write_target_arg(tcx, Some(callee)) {
        writes.insert(index);
    }
    if writes.is_empty() {
        writes.extend(
            call_write::callsite_write_args(
                &VerifierCallSemantics::WritePermissions,
                tcx,
                caller,
                func,
            )
            .unwrap_or_default(),
        );
    }
    // Alias already checks permission to construct mutable views.
    let input_tys = tcx.fn_sig(callee).skip_binder().inputs().skip_binder();
    let mut writes: Vec<_> = writes
        .into_iter()
        .filter(|index| {
            *index < arg_count
                && input_tys.get(*index).is_some_and(|ty| {
                    // The VM checks pointer permissions; a scalar count is not a write target.
                    !matches!(
                        ty.kind(),
                        TyKind::Bool
                            | TyKind::Char
                            | TyKind::Int(_)
                            | TyKind::Uint(_)
                            | TyKind::Float(_)
                    )
                })
        })
        .collect();
    writes.sort_unstable();
    checks.extend(writes.into_iter().map(|pointer_arg| {
        let count_arg = effects
            .iter()
            .find_map(|effect| match effect {
                CallEffect::CopyMemory {
                    destination_arg,
                    count_arg,
                    ..
                } if *destination_arg == pointer_arg => Some(*count_arg),
                CallEffect::FillBytes {
                    pointer_arg: target_arg,
                    count_arg,
                    ..
                } if *target_arg == pointer_arg => Some(*count_arg),
                _ => None,
            })
            .or_else(|| {
                (pointer_arg == 0 && diagnostic_api::is_slice_from_raw_parts_mut(tcx, callee))
                    .then_some(1)
            })
            .or_else(|| {
                pointer_copy::copy_flow(tcx, callee)
                    .filter(|flow| flow.destination_arg == pointer_arg && arg_count > 2)
                    .map(|_| 2)
            });
        writable_property(pointer_arg, count_arg)
    }));
    checks
}

impl<'tcx> VerifyTargetCollector<'tcx> {
    /// Builds a function target to verify from a function definition.
    pub(crate) fn build_function_target(
        &mut self,
        def_id: DefId,
        instance: Option<Instance<'tcx>>,
    ) -> FunctionTarget<'tcx> {
        let body: Option<&'tcx Body<'tcx>> = instance
            .filter(|inst| !resolve::has_unresolved_const_args(self.tcx, def_id, inst.args))
            .and_then(|inst| {
                let mir = self.tcx.optimized_mir(def_id);
                inst.try_instantiate_mir_and_normalize_erasing_regions(
                    self.tcx,
                    crate::compat::typing_env_post_analysis(self.tcx, def_id),
                    rustc_middle::ty::EarlyBinder::bind(self.tcx, mir.clone()),
                )
                .ok()
                .map(|body| &*self.tcx.arena.alloc(body))
            });
        let mut callee_bodies = CalleeBodies::default();
        if let Some(root_body) = body {
            let mut instances = FxHashMap::default();
            let mut conflicting = HashSet::new();
            for block in root_body.basic_blocks.iter() {
                let TerminatorKind::Call { func, .. } = &block.rapx_terminator().kind else {
                    continue;
                };
                let Some(callee) = resolve::resolve_callee_def_id(self.tcx, def_id, func) else {
                    continue;
                };
                if !self.tcx.is_mir_available(callee)
                    || !crate::util::mir_utils::has_direct_unmodeled_generic_call(self.tcx, callee)
                {
                    continue;
                }
                let Some(inst) = resolve::resolve_callee_instance(self.tcx, def_id, func) else {
                    continue;
                };
                if !matches!(inst.def, InstanceKind::Item(_)) || inst.def_id() != callee {
                    continue;
                }
                if resolve::has_unresolved_const_args(self.tcx, def_id, inst.args) {
                    continue;
                }
                if let Some(previous) = instances.insert(callee, inst)
                    && previous != inst
                {
                    conflicting.insert(callee);
                }
            }
            for (callee, inst) in instances {
                if conflicting.contains(&callee) {
                    continue;
                }
                let mir = self.tcx.optimized_mir(callee).clone();
                let Ok(instantiated) = inst.try_instantiate_mir_and_normalize_erasing_regions(
                    self.tcx,
                    crate::compat::typing_env_post_analysis(self.tcx, def_id),
                    EarlyBinder::bind(self.tcx, mir),
                ) else {
                    continue;
                };
                callee_bodies.insert(callee, &*self.tcx.arena.alloc(instantiated));
            }
        }
        let Checkpoints {
            calls: mut checkpoints,
            derefs: raw_ptr_deref_checks,
            statics: static_mut_checks,
        } = self
            .flows
            .function(def_id)
            .map(|unit| Checkpoints::from_flow(self.tcx, &unit))
            .unwrap_or_default();
        checkpoints.extend(safe_predicate_calls(self.tcx, def_id));
        for checkpoint in &mut checkpoints {
            let mir = self.tcx.optimized_mir(def_id);
            let Some(statement) = mir.basic_blocks[checkpoint.block]
                .statements
                .get(checkpoint.stmt_index)
            else {
                continue;
            };
            // The only assignments collected are unchecked integer operations.
            if let StatementKind::Assign(assign) = &statement.kind
                && let Rvalue::BinaryOp(op, operands) = &assign.1
            {
                let ty = operands.0.ty(mir, self.tcx);
                checkpoint.requires = vec![unchecked_binop_requirement(self.tcx, *op, ty)];
                continue;
            }
            let StatementKind::Intrinsic(intrinsic) = &statement.kind else {
                continue;
            };
            let path = intrinsic_api::lowered_mir_path(intrinsic);
            let signature_def_id = match &**intrinsic {
                NonDivergingIntrinsic::Assume(_) => Some(def_id),
                NonDivergingIntrinsic::CopyNonOverlapping(_) => checkpoint.callee,
            };
            checkpoint.requires = signature_def_id
                .map(|did| {
                    crate::contract::registry::query_json_contracts_at_path(self.tcx, did, path)
                })
                .filter(|requires| !requires.is_empty())
                .unwrap_or_else(|| vec![Property::new_atom(PropertyKind::Unknown, Vec::new())]);
        }
        let unsafe_callees: HashSet<_> = checkpoints
            .iter()
            .filter(|checkpoint| checkpoint.kind == CheckpointKind::UnsafeCall)
            .filter(|checkpoint| checkpoint.requires.is_empty())
            .filter_map(|checkpoint| checkpoint.callee)
            .collect();
        let callee_requires: HashMap<_, _> = unsafe_callees
            .iter()
            .map(|callee_def_id| {
                let contracts = self.get_fn_contracts(*callee_def_id, true);
                (*callee_def_id, contracts)
            })
            .collect();

        let mir = self.tcx.optimized_mir(def_id);
        for checkpoint in &mut checkpoints {
            let data = &mir.basic_blocks[checkpoint.block];
            let requires = if checkpoint.requires.is_empty() {
                checkpoint
                    .callee
                    .and_then(|callee| callee_requires.get(&callee))
                    .map_or(&[][..], |contract| contract.properties.as_slice())
            } else {
                &checkpoint.requires
            };
            let implicit_checks = match data
                .statements
                .get(checkpoint.stmt_index)
                .map(|stmt| &stmt.kind)
            {
                Some(StatementKind::Intrinsic(intrinsic)) => match &**intrinsic {
                    NonDivergingIntrinsic::CopyNonOverlapping(_) => {
                        vec![writable_property(1, Some(2))]
                    }
                    _ => Vec::new(),
                },
                _ => match (&data.rapx_terminator().kind, checkpoint.callee) {
                    (
                        TerminatorKind::Call { func, args, .. }
                        | TerminatorKind::TailCall { func, args, .. },
                        Some(callee),
                    ) => implicit_call_checks(self.tcx, def_id, callee, func, args.len(), requires),
                    _ => Vec::new(),
                },
            };
            if implicit_checks.is_empty() {
                continue;
            }
            if checkpoint.requires.is_empty() {
                checkpoint.requires = requires.to_vec();
            }
            checkpoint.requires.extend(implicit_checks);
        }

        let mut caller_requires = self.get_fn_contracts(def_id, false).properties.clone();
        // Bind entry lifetimes here; callee lifetimes bind at the call site.
        for contract in &mut caller_requires {
            bind_alive_regions(self.tcx, def_id, contract);
        }

        let owner_struct_def_id = get_adt_def_id_by_adt_method(self.tcx, def_id);
        let mut struct_invariants = get_struct_invariants_from_annotation(self.tcx, def_id);

        // Hazard atoms belong at pointer use sites, not among entry facts.
        struct_invariants = struct_invariants
            .into_iter()
            .filter_map(|inv| inv.strip_hazards())
            .collect();

        // Keep the types in source contracts in the same instance as the
        // MIR. In particular Typed::<Node<T>>(ptr) keys the allocation view.
        let mut loop_annotations = self.collected_loops(def_id).by_header.clone();
        if let (Some(_), Some(inst)) = (body, instance) {
            for property in caller_requires
                .iter_mut()
                .chain(&mut struct_invariants)
                .chain(
                    loop_annotations
                        .values_mut()
                        .flatten()
                        .flat_map(|a| &mut a.properties),
                )
            {
                contract::place::instantiate_call_property(self.tcx, def_id, inst.args, property);
            }
        }

        if self.collected_loops(def_id).errors.is_empty() {
            contract::loop_annotations::add_defaults(
                self.tcx,
                body.unwrap_or_else(|| self.tcx.optimized_mir(def_id)),
                &mut loop_annotations,
            );
        }

        let kind = get_type(self.tcx, def_id);
        if kind == FnKind::Method {
            caller_requires.extend(struct_invariants.iter().cloned());
        }
        // Destructors may dismantle the receiver's invariants.
        if is_drop_impl(self.tcx, def_id) {
            struct_invariants.clear();
        }

        // A mutable argument and a returned struct have independent exit
        // obligations, even when the receiver was consumed. The receiver
        // and constructor result are already bound above.
        let mir = body.unwrap_or_else(|| self.tcx.optimized_mir(def_id));
        let mut bind_subject = |ty, base| {
            for invariant in contract::attr::instantiated_invariants(self.tcx, def_id, ty) {
                let Some(mut invariant) = invariant.strip_hazards() else {
                    continue;
                };
                safety_tags::ir::map_property_places(&mut invariant, &mut |place| {
                    place.base = base
                });
                if !matches!(base, PlaceBase::Return) {
                    caller_requires.push(invariant.clone());
                }
                struct_invariants.push(invariant);
            }
        };
        for local in mir.args_iter().skip(usize::from(kind == FnKind::Method)) {
            let ty = mir.local_decls[local].ty;
            if let TyKind::Ref(_, inner, Mutability::Mut) = ty.kind_ref() {
                bind_subject(*inner, PlaceBase::Local(local.as_usize()));
            }
        }
        if kind != FnKind::Constructor {
            bind_subject(mir.return_ty(), PlaceBase::Return);
        }

        let mut target = FunctionTarget {
            def_id,
            body,
            callee_bodies,
            owner_struct_def_id,
            checkpoints,
            callee_requires,
            caller_requires,
            invariants: struct_invariants,
            loop_annotations,
            raw_ptr_deref_checks,
            static_mut_checks,
        };
        // Built-in invariants are entry facts, but exit obligations only when
        // this function contains a checkable unsafe operation.
        let type_invariants = build_type_invariants_for_fn_params(self.tcx, def_id, body);
        target
            .caller_requires
            .extend(type_invariants.iter().cloned());
        if target.has_checkable_checkpoint() {
            target.invariants.extend(type_invariants);
        }
        target
    }
}
