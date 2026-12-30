//! Transfer a nullable field contract to a raw cursor. Only the false
//! branch of is_null permits access to the node.

use super::*;

// Check that the only path back to the header takes the non-null edge of
// the test on this cursor, with no intervening writes.
pub(super) fn check_guard<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    path: &[usize],
    cursor: Local,
) -> Option<()> {
    let [head, branch, read, ..] = path else {
        return None;
    };
    let head = &body.basic_blocks[BasicBlock::from_usize(*head)];
    let branch_bb = BasicBlock::from_usize(*branch);
    let branch = &body.basic_blocks[branch_bb];
    let TerminatorKind::Call {
        func,
        args,
        destination,
        target: Some(next),
        ..
    } = &head.rapx_terminator().kind
    else {
        return None;
    };
    let [arg] = &args[..] else { return None };
    let tmp = arg.node.place()?.as_local()?;
    if !diagnostic_api::is_ptr_is_null(tcx, func.const_fn_def()?.0) || *next != branch_bb {
        return None;
    }
    let mut copied = false;
    for (at_head, data) in [(true, head), (false, branch)] {
        for stmt in &data.statements {
            match &stmt.kind {
                StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::Nop => (),
                StatementKind::Assign(a)
                    if at_head
                        && !copied
                        && a.0.as_local() == Some(tmp)
                        && matches!(&a.1, Rvalue::Use(Operand::Copy(p), ..) if p.as_local() == Some(cursor)) =>
                {
                    copied = true
                }
                _ => return None,
            }
        }
    }
    let TerminatorKind::SwitchInt { discr, targets } = &branch.rapx_terminator().kind else {
        return None;
    };
    ((copied || tmp == cursor)
        && destination.as_local()? == discr.place()?.as_local()?
        && targets.target_for_value(0).as_usize() == *read
        && targets.target_for_value(1).as_usize() != *read)
        .then_some(())
}

impl<'tcx> LoopVerifier<'_, 'tcx> {
    /// Rebind unary entry predicates to the cursor. Only a traversal of the
    /// saved field is closed under taking the suffix on the checked backedge.
    /// A segment can exclude cycles even when its other constraints do not hold on a suffix.
    pub(super) fn cursor_traversals(
        &self,
        source: &ContractPlace,
        cursor: Local,
        field: usize,
    ) -> (bool, Vec<Property<'tcx>>) {
        use crate::vm::traversal;
        use crate::proof::segment::{bound_segment, query_binding};
        use rustc_middle::mir::VarDebugInfoContents;

        let tcx = self.graph.tcx();
        let mut segment_proves_acyclic = false;
        let mut facts = Vec::new();
        for fact in self.function_requires {
            if fact.contract_kind() != ContractKind::Precond {
                continue;
            }
            let Some((method, places)) = query_binding(tcx, fact) else {
                continue;
            };
            let visited = traversal::infer_visited(tcx, method);
            if visited.is_none()
                && let Some(shape) = bound_segment(tcx, method, &places)
            {
                segment_proves_acyclic |= matches!(source.projections.as_slice(),
                    [ContractProjection::Field { index }] if shape.root == *index && shape.successor == field);
                continue;
            }
            if !matches!(places.as_slice(), [root] if *root == source)
                || !visited.is_some_and(|summary| {
                    summary.on_null && !summary.on_repeat && summary.field == field
                })
            {
                continue;
            }
            let mut suffix = fact.clone();
            safety_tags::ir::map_property_places(&mut suffix, &mut |p| {
                *p = ContractPlace::local(cursor.as_usize(), vec![]);
            });
            if let Some(origin) = fact.origin() {
                let name = self.graph.cfg.body().var_debug_info.iter().find_map(|info| {
                    matches!(info.value, VarDebugInfoContents::Place(p) if p.as_local() == Some(cursor))
                        .then(|| info.name.to_string())
                }).unwrap_or_else(|| format!("{cursor:?}"));
                suffix.set_origin(origin.name.clone(), vec![name]);
            }
            facts.push(suffix);
        }
        (segment_proves_acyclic, facts)
    }

    pub(super) fn cursor_invariant(
        &self,
        source: &ContractPlace,
        cursor: Local,
        object: Ty<'tcx>,
        field: usize,
    ) -> Option<Property<'tcx>> {
        let local = ContractPlace::local(cursor.as_usize(), vec![]);
        let mut candidates = guarded_facts(self.function_requires, source, &local, object);
        let facts = instantiated_invariants(self.graph.tcx(), self.graph.def_id(), object);
        let successor = ContractPlace::local(1, vec![field]);
        let backedge = guarded_facts(&facts, &successor, &local, object);

        // The loop assigns the saved field directly to the cursor. Its facts
        // do not depend on other candidates, so one intersection suffices.
        candidates.retain(|p| backedge.contains(p));
        // Use the same read contract as the checkpoint, plus the ownership
        // needed to reclaim the object with Box::from_raw.
        use PropertyKind as K;
        let pointer = PropertyArg::Expr(ContractExpr::Place(local.clone()));
        let mut required = crate::contract::raw_ptr_deref_requirements(
            local,
            object,
            crate::analysis::safety_flow::RawPtrAccess::Read,
        );
        required.push(Property::new_atom(K::Owning, vec![pointer.clone()]));
        if !required.iter().all(|p| candidates.contains(p)) {
            return None;
        }
        // Only these facts are used across the release. Other properties
        // may depend on the storage that has just been freed.
        candidates.retain(|p| required.contains(p));
        candidates.push(Property::new_atom(K::NonNull, vec![pointer.clone()]));
        Some(Property::new_or(vec![
            Property::new_atom(K::Null, vec![pointer]),
            Property::conjunction(candidates),
        ]))
    }
}

/// Collect independent facts about a copied place on the non-null edge.
/// Conjunctions contribute all facts. A disjunction contributes only facts
/// common to every feasible alternative. None means an impossible branch.
fn guarded_facts<'tcx>(
    facts: &[Property<'tcx>],
    source: &ContractPlace,
    cursor: &ContractPlace,
    object: Ty<'tcx>,
) -> Vec<Property<'tcx>> {
    fn collect<'tcx>(p: &Property<'tcx>, object: Ty<'tcx>) -> Option<Vec<Property<'tcx>>> {
        use PropertyKind as K;
        match p {
            Property::And(and) => {
                let mut facts = Vec::new();
                for child in &and.conjuncts {
                    facts.extend(collect(child, object)?);
                }
                Some(facts)
            }
            Property::Or(or) => {
                let mut branches = or.disjuncts.iter().filter_map(|p| collect(p, object));
                let mut facts = branches.next()?;
                for branch in branches {
                    facts.retain(|p| branch.contains(p));
                }
                Some(facts)
            }
            Property::Atom(atom) => {
                if atom.contract_kind != ContractKind::Precond {
                    return Some(vec![]);
                }
                // A struct containing the loaded raw pointer cannot have size zero.
                if matches!((atom.kind, atom.args.as_slice()),
                    (K::Size, [PropertyArg::Ty(t), PropertyArg::Expr(ContractExpr::Const(0))]) if *t == object)
                {
                    return None;
                }
                if !matches!(
                    atom.args.first(),
                    Some(PropertyArg::Expr(ContractExpr::Place(_)))
                ) {
                    return Some(vec![]);
                }
                if atom.kind == K::Null {
                    return None;
                }
                let mut args = atom.args.clone();
                if matches!(atom.kind, K::Allocated | K::InBound)
                    && matches!(args.as_slice(), [_, PropertyArg::Ty(_)])
                {
                    args.push(PropertyArg::Expr(ContractExpr::Const(1)));
                }
                Some(vec![Property::new_atom(atom.kind, args)])
            }
        }
    }

    let mut out = Vec::new();
    for fact in facts {
        let Some((place, mut property)) = safety_tags::ir::split_property_place(fact) else {
            continue;
        };
        if &place != source {
            continue;
        }
        safety_tags::ir::map_property_places(&mut property, &mut |p| *p = cursor.clone());
        if let Some(guaranteed) = collect(&property, object) {
            for p in guaranteed {
                if !out.contains(&p) {
                    out.push(p);
                }
            }
        }
    }
    out
}

/// Structural implication only. Every possible source branch must establish
/// the goal, but different branches may establish different alternatives.
pub(super) fn implies<'tcx>(source: &Property<'tcx>, goal: &Property<'tcx>) -> bool {
    if source == goal {
        return true;
    }
    match (source, goal) {
        (Property::Or(or), _) => or.disjuncts.iter().all(|p| implies(p, goal)),
        (_, Property::And(and)) => and.conjuncts.iter().all(|p| implies(source, p)),
        (Property::And(and), Property::Or(or)) => {
            and.conjuncts.iter().any(|p| implies(p, goal))
                || or.disjuncts.iter().any(|p| implies(source, p))
        }
        (_, Property::Or(or)) => or.disjuncts.iter().any(|p| implies(source, p)),
        (Property::And(and), _) => and.conjuncts.iter().any(|p| implies(p, goal)),
        (Property::Atom(a), Property::Atom(b)) => a == b,
    }
}
