//! Induction over a private Range<usize> iterator and its stable bounds.

use crate::contract::MirBase as _;
mod array;
mod bounds;
mod exchange;
mod references;

pub(super) use exchange::{exchange_has_entry_fact, prove_memory};
pub(crate) use references::preserves_source_storage;

use itertools::Itertools;
use rustc_middle::{
    mir::{
        AggregateKind, BasicBlock, Body, BorrowKind, Const, Local, Location, Operand,
        ProjectionElem, Rvalue, StatementKind, TerminatorKind,
        visit::{PlaceContext, Visitor},
    },
    ty::{ConstKind, TyKind},
};
use z3::ast::{Bool, Int};

use crate::{
    analysis::path::graph::PathGraph,
    compat::{FxHashSet, MirTerminatorExt as _},
    contract::{ContractExpr, Property, PropertyArg, PropertyKind},
    def_ids::lang_api::{self, LangItem},
    proof::result::CheckResult,
    proof::{
        cache::PropertyCache,
        query::{PredicateProof, prove_predicate},
        replay::ProofGoal,
    },
    util::mir_utils,
    vm::{LoopProofTarget, VmExecutor, state::VmValue},
};

use super::{LoopProofStatus, LoopRegion, LoopVerifier};
use bounds::runtime_bound_locals;

impl<'tcx> LoopVerifier<'_, 'tcx> {
    pub(super) fn prove_range_invariant(
        &mut self,
        target: &LoopProofTarget,
        invariants: &[Property<'tcx>],
        export_exit: bool,
    ) -> Option<LoopProofStatus> {
        let ty = self.graph.tcx().types.usize;
        let range = RangeIterator::recognize(self.graph, target.header)?;
        let iterator = range.local;

        let mut predicates = Vec::new();
        let mut reads_start = false;
        let mut init = None;
        for property in invariants {
            if property.kind() == Some(PropertyKind::Init) {
                if init.replace(property).is_some() {
                    return None;
                }
                continue;
            }
            let [PropertyArg::Predicates(preds)] = property.args() else {
                return None;
            };
            if property.kind() != Some(PropertyKind::ValidNum) {
                return None;
            }
            for predicate in preds {
                for expr in [&predicate.lhs, &predicate.rhs] {
                    match expr {
                        ContractExpr::Const(_) | ContractExpr::ConstParam { .. } => {}
                        ContractExpr::Place(place)
                            if place.base.to_local() == iterator
                                && place.plain_field_path().as_deref() == Some(&[0]) =>
                        {
                            reads_start = true;
                        }
                        ContractExpr::Place(place)
                            if place.projections.is_empty()
                                && range.end_locals.contains(&place.base.to_local()) => {}
                        _ => return None,
                    }
                }
                predicates.push(predicate);
            }
        }
        if !reads_start {
            return None;
        }

        let goal = self.cache.states_for(ProofGoal {
            items: Vec::new(),
            entry_facts: Vec::new(),
        });
        let (initial, _) = goal.iter().exactly_one().ok()?;
        let mut state = initial.clone();
        let start = const_bound(&state, range.start)?;
        let end = if range.end_locals.is_empty() {
            const_bound(&state, range.end)?
        } else {
            let end = state.fresh_integer_input("range_end", ty);
            for &local in &range.end_locals {
                let mut value = VmValue::new(end.clone(), ty);
                value.facts.init = true;
                state.set_local(local, value);
            }
            end
        };
        for term in [&start, &end] {
            state.constrain_integer_input(term, ty);
        }
        let set_start = |state: &mut VmExecutor<'tcx>, term| {
            let mut value = VmValue::new(term, ty);
            value.facts.init = true;
            state.write_local_path(iterator, vec![0], value);
        };
        let holds = |state: &VmExecutor<'tcx>| {
            let conditions = predicates
                .iter()
                .map(|pred| state.eval_predicate_as_bool(pred))
                .collect::<Option<Vec<_>>>()?;
            let proof = prove_predicate(state, &Bool::and(&conditions), &PropertyCache::default());
            Some(matches!(proof, PredicateProof::Checked(result) if result.is_proved()))
        };

        let prove_prefix = |init: &Property<'tcx>| {
            array::prove(
                self.graph,
                target.header,
                iterator,
                &state,
                &start,
                &end,
                init,
                self.path_limit,
                self.cache.budget,
                export_exit,
            )
        };
        let array_exit = match init {
            Some(init) => Some(prove_prefix(init)?),
            None if export_exit => array::returned_prefix(self.graph, iterator)
                .and_then(|candidate| prove_prefix(&candidate)),
            None => None,
        };
        set_start(&mut state, start);
        if !holds(&state)? {
            return None;
        }
        let index = state.fresh_integer_input("range_start", ty);
        set_start(&mut state, index.clone());
        for pred in &predicates {
            let condition = state.eval_predicate_as_bool(pred)?;
            state.push_path_constraint(condition);
        }
        // On Some, next increments start and cannot overflow because start < end.
        // On None, next leaves start unchanged.
        let next = index.lt(&end).ite(&(&index + Int::from_u64(1)), &index);
        set_start(&mut state, next);
        if !holds(&state)? || self.cache.budget.expired() {
            return None;
        }

        for property in invariants {
            for (phase, description) in [
                ("first entry", "range initialization"),
                ("backedge", "range iterator step"),
            ] {
                self.record(
                    target,
                    phase,
                    description.into(),
                    property,
                    CheckResult::ProvedByRule,
                );
            }
        }
        let (initialized_array_at, local_array_exit, exact_range, reference_array_return) =
            array_exit.map_or((None, None, None, None), |proof| {
                let reference_array_return = self.prove_reference_array_return(target, &proof);
                self.record(
                    target,
                    "normal exit",
                    "initialized array prefix".into(),
                    &proof.property,
                    CheckResult::ProvedByRule,
                );
                (
                    Some(proof.checkpoint),
                    proof.summary,
                    proof.exact_range,
                    reference_array_return,
                )
            });
        Some(LoopProofStatus {
            invariant: true,
            range_iteration: Some((iterator, range.item)),
            initialized_array_at,
            local_array_exit,
            exact_range,
            reference_array_return,
            ..LoopProofStatus::default()
        })
    }
}

/// The range bounds and the only local that Iterator::next mutates.
pub(super) struct RangeIterator<'a, 'tcx> {
    item: Local,
    pub(super) local: Local,
    start: &'a Operand<'tcx>,
    end: &'a Operand<'tcx>,
    end_locals: Vec<Local>,
    private: PrivateIterator,
}

impl<'a, 'tcx> RangeIterator<'a, 'tcx> {
    pub(super) fn recognize(graph: &'a PathGraph<'tcx>, header: BasicBlock) -> Option<Self> {
        let body = graph.cfg.body();
        let tcx = graph.tcx();
        let data = &body.basic_blocks[header];
        let TerminatorKind::Call {
            func,
            args,
            destination: next_item,
            target: Some(_),
            ..
        } = &data.rapx_terminator().kind
        else {
            return None;
        };
        let [receiver] = &args[..] else { return None };
        if !lang_api::is_iterator_next(tcx, func.const_fn_def()?.0) {
            return None;
        }

        // Trace the receiver back through rustc's reborrows to the iterator.
        let mut private = PrivateIterator::default();
        private.locations.insert(Location {
            block: header,
            statement_index: data.statements.len(),
        });
        let mut iterator = receiver.node.place()?.as_local()?;
        let mut reborrow = false;
        let mut before = data.statements.len();
        loop {
            if !private.locals.insert(iterator) {
                return None;
            }
            let (loc, value) = assignment(body, iterator)?;
            if loc.block != header || loc.statement_index >= before {
                return None;
            }
            let Rvalue::Ref(_, BorrowKind::Mut { .. }, source) = value else {
                return None;
            };
            private.locations.insert(loc);
            before = loc.statement_index;
            iterator = source.local;
            match &source.projection[..] {
                [] => break,
                [ProjectionElem::Deref] if !reborrow => reborrow = true,
                _ => return None,
            }
        }
        let TyKind::Adt(adt, args) = body.local_decls[iterator].ty.kind() else {
            return None;
        };
        let ty = tcx.types.usize;
        if !lang_api::matches(tcx, adt.did(), LangItem::Range) || args.type_at(0) != ty {
            return None;
        }

        // A `for` loop moves the Range through IntoIterator. A manual `next`
        // loop can use the directly constructed Range instead.
        let (init, value) = assignment(body, iterator)?;
        let dominators = body.basic_blocks.dominators();
        let region = LoopRegion::new(graph, header)?;
        if !dominators.is_reachable(header) {
            return None;
        }
        let (source, value) = match value {
            aggregate @ Rvalue::Aggregate(..) => {
                if iterator.as_usize() <= body.arg_count
                    || init.block == header
                    || region.blocks.contains(&init.block.as_usize())
                    || !dominators.dominates(init.block, header)
                {
                    return None;
                }
                private.locals.insert(iterator);
                private.locations.insert(init);
                (init, aggregate)
            }
            Rvalue::Use(operand, ..) => {
                let converted = operand.place()?.as_local()?;
                let (conversion, destination, input) = body
                    .basic_blocks
                    .iter_enumerated()
                    .filter_map(|(block, data)| {
                        let TerminatorKind::Call {
                            func,
                            args,
                            destination,
                            target: Some(destination_block),
                            ..
                        } = &data.rapx_terminator().kind
                        else {
                            return None;
                        };
                        let [input] = &args[..] else { return None };
                        (destination.as_local() == Some(converted)
                            && lang_api::matches(
                                tcx,
                                func.const_fn_def()?.0,
                                LangItem::IntoIterIntoIter,
                            ))
                        .then_some((
                            Location {
                                block,
                                statement_index: data.statements.len(),
                            },
                            *destination_block,
                            input.node.place()?.as_local()?,
                        ))
                    })
                    .exactly_one()
                    .ok()?;
                let (source, aggregate) = assignment(body, input)?;
                if [source, conversion, init]
                    .iter()
                    .any(|loc| loc.block == header || region.blocks.contains(&loc.block.as_usize()))
                    || !dominators.dominates(source.block, conversion.block)
                    || !dominators.dominates(destination, init.block)
                    || !dominators.dominates(conversion.block, init.block)
                    || !dominators.dominates(init.block, header)
                {
                    return None;
                }
                for local in [iterator, converted, input] {
                    if !private.locals.insert(local) || local.as_usize() <= body.arg_count {
                        return None;
                    }
                }
                private.locations.extend([source, conversion, init]);
                (source, aggregate)
            }
            _ => return None,
        };
        let Rvalue::Aggregate(kind, operands) = value else {
            return None;
        };
        if !matches!(&**kind, AggregateKind::Adt(id, ..) if *id == adt.did()) {
            return None;
        }
        let (start, end) = operands.iter().collect_tuple()?;
        // The body can execute arbitrary operations, but no other MIR operation
        // may observe or change the iterator or any of its temporary aliases.
        private.visit_body(body);
        if private.escapes {
            return None;
        }
        let end_locals = if matches!(end, Operand::Constant(_)) {
            Vec::new()
        } else {
            runtime_bound_locals(body, ty, end, source, header)?
        };

        Some(Self {
            item: next_item.as_local()?,
            local: iterator,
            start,
            end,
            end_locals,
            private,
        })
    }
}

/// A private range with an unused item may take either dispatch edge in the
/// induction proof. Its control temporaries never affect a user-visible value.
pub(super) fn unused_range_control(
    graph: &PathGraph<'_>,
    header: BasicBlock,
) -> Option<FxHashSet<Location>> {
    let mut private = RangeIterator::recognize(graph, header)?.private;
    let body = graph.cfg.body();
    let IteratorDispatch {
        item, tag, tag_at, ..
    } = iterator_dispatch(graph, header)?;
    private.locals.extend([item, tag]);
    private.locations.insert(tag_at);
    private
        .locations
        .insert(array::terminator(body, tag_at.block));
    private.visit_body(body);
    if private.escapes {
        return None;
    }
    for (block, data) in body.basic_blocks.iter_enumerated() {
        for (statement_index, statement) in data.statements.iter().enumerate() {
            if matches!(statement.kind, StatementKind::StorageLive(local) | StatementKind::StorageDead(local)
                if private.locals.contains(&local))
            {
                private.locations.insert(Location {
                    block,
                    statement_index,
                });
            }
        }
    }
    Some(private.locations)
}

type Args<'a, 'tcx> = &'a [crate::compat::Spanned<Operand<'tcx>>];

fn call<'a, 'tcx>(
    body: &'a Body<'tcx>,
    block: BasicBlock,
) -> Option<(rustc_hir::def_id::DefId, Args<'a, 'tcx>, Local, BasicBlock)> {
    let TerminatorKind::Call {
        func,
        args,
        destination,
        target: Some(target),
        ..
    } = &body.basic_blocks[block].rapx_terminator().kind
    else {
        return None;
    };
    Some((
        func.const_fn_def()?.0,
        args,
        destination.as_local()?,
        *target,
    ))
}

// Range proofs require the discriminant of the exact next() result.
struct IteratorDispatch {
    item: Local,
    tag: Local,
    tag_at: Location,
    some: BasicBlock,
    none: BasicBlock,
    otherwise: BasicBlock,
}

fn iterator_dispatch(graph: &PathGraph<'_>, header: BasicBlock) -> Option<IteratorDispatch> {
    let body = graph.cfg.body();
    let tcx = graph.tcx();
    let (_, _, item, dispatch) = call(body, header)?;
    let option = body.local_decls[item].ty.ty_adt_def()?;
    if !crate::def_ids::diagnostic_api::is_option(tcx, option.did()) {
        return None;
    }
    let TerminatorKind::SwitchInt { discr, targets, .. } =
        &body.basic_blocks[dispatch].rapx_terminator().kind
    else {
        return None;
    };
    let tag = discr.place()?.as_local()?;
    let (tag_at, Rvalue::Discriminant(source)) = assignment(body, tag)? else {
        return None;
    };
    if tag_at.block != dispatch || source.as_local() != Some(item) {
        return None;
    }
    let (some, none) = mir_utils::option_edges(tcx, targets)?;
    Some(IteratorDispatch {
        item,
        tag,
        tag_at,
        some,
        none,
        otherwise: targets.otherwise(),
    })
}

fn assignment<'a, 'tcx>(
    body: &'a Body<'tcx>,
    local: Local,
) -> Option<(Location, &'a Rvalue<'tcx>)> {
    body.basic_blocks
        .iter_enumerated()
        .flat_map(|(block, data)| {
            data.statements
                .iter()
                .enumerate()
                .filter_map(move |(statement_index, statement)| {
                    let StatementKind::Assign(assign) = &statement.kind else {
                        return None;
                    };
                    (assign.0.as_local() == Some(local)).then_some((
                        Location {
                            block,
                            statement_index,
                        },
                        &assign.1,
                    ))
                })
        })
        .exactly_one()
        .ok()
}

fn const_bound<'tcx>(state: &VmExecutor<'tcx>, operand: &Operand<'tcx>) -> Option<Int> {
    let Operand::Constant(constant) = operand else {
        return None;
    };
    if let Const::Ty(_, value) = constant.const_
        && let ConstKind::Param(param) = value.kind()
    {
        return state.eval_contract_expr_simple(&ContractExpr::ConstParam {
            index: param.index,
            name: param.name.to_string(),
        });
    }
    Some(state.value_of_operand(operand).z3_term)
}

#[derive(Default)]
struct PrivateIterator {
    locals: FxHashSet<Local>,
    locations: FxHashSet<Location>,
    read_only: FxHashSet<Local>,
    escapes: bool,
}

impl<'tcx> Visitor<'tcx> for PrivateIterator {
    fn visit_local(&mut self, local: Local, context: PlaceContext, location: Location) {
        self.escapes |= !self.locations.contains(&location)
            && (self.locals.contains(&local)
                || (self.read_only.contains(&local)
                    && (context.is_mutating_use() || context.may_observe_address())));
    }

    fn visit_statement(
        &mut self,
        statement: &rustc_middle::mir::Statement<'tcx>,
        location: Location,
    ) {
        if !matches!(
            statement.kind,
            StatementKind::StorageLive(_) | StatementKind::StorageDead(_)
        ) {
            self.super_statement(statement, location);
        }
    }

    fn visit_var_debug_info(&mut self, _: &rustc_middle::mir::VarDebugInfo<'tcx>) {}
}
