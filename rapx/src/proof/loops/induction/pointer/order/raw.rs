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
    pub(super) fn raw_link_fact(
        &self,
        initial: &Operand<'tcx>,
        cursor: Local,
        object: Ty<'tcx>,
        field: usize,
    ) -> Option<Property<'tcx>> {
        let facts = instantiated_invariants(self.graph.tcx(), self.graph.def_id(), object);
        let source = copied_place_source(
            self.graph.cfg.body(),
            initial,
            &ContractPlace::local(cursor.as_usize(), vec![]),
        )?;
        let goal = |fact: &Property<'tcx>, expected: &ContractPlace| {
            let (place, mut property) = safety_tags::ir::split_property_place(fact)?;
            if &place != expected || !nullable_node(&property, object) {
                return None;
            }
            // Compound origins render the original field, even after rebinding.
            // Expose the expanded predicates on the actual cursor instead.
            strip_origin(&mut property);
            safety_tags::ir::map_property_places(&mut property, &mut |p| {
                p.base = PlaceBase::Local(cursor.as_usize())
            });
            Some(property)
        };
        let head = self
            .function_requires
            .iter()
            .find_map(|p| goal(p, &source))?;
        // Struct invariant operands are relative to the implicit receiver.
        let next = ContractPlace::local(1, vec![field]);
        facts.iter().find_map(|p| goal(p, &next))?;
        Some(head)
    }
}

fn strip_origin(property: &mut Property<'_>) {
    property.clear_origin();
    match property {
        Property::And(and) => and.conjuncts.iter_mut().for_each(strip_origin),
        Property::Or(or) => or.disjuncts.iter_mut().for_each(strip_origin),
        Property::Atom(_) => (),
    }
}

// Keep the nullable alternative intact. A node contains a pointer field,
// so the zero-size alternative of ValidPtr cannot apply.
fn nullable_node<'tcx>(property: &Property<'tcx>, node: Ty<'tcx>) -> bool {
    use PropertyKind as K;
    let mut plain = true;
    property.visit_atoms(&mut |atom| {
        plain &= atom.contract_kind == ContractKind::Precond
            && (atom.kind == K::Size
                || matches!(
                    atom.args.first(),
                    Some(PropertyArg::Expr(ContractExpr::Place(_)))
                ));
    });
    if !plain {
        return false;
    }
    let Property::Or(or) = property else {
        return false;
    };
    let ([null, Property::And(live)] | [Property::And(live), null]) = &or.disjuncts[..] else {
        return false;
    };
    if null.kind() != Some(K::Null) || live.conjuncts.len() != 5 {
        return false;
    }
    let has = |kind| {
        live.conjuncts
            .iter()
            .any(|p| p.kind() == Some(kind) && is_link_fact(p, node))
    };
    has(K::Align)
        && has(K::Typed)
        && has(K::Owning)
        && live.conjuncts.iter().any(|p| p.kind() == Some(K::NonNull))
        && live.conjuncts.iter().any(|p| valid_node_access(p, node))
}

// Match the access clause of ValidPtr for exactly one element.
fn valid_node_access<'tcx>(p: &Property<'tcx>, node: Ty<'tcx>) -> bool {
    use PropertyKind as K;
    let Property::Or(or) = p else { return false };
    let [size, Property::And(access)] = &or.disjuncts[..] else {
        return false;
    };
    if size.kind() != Some(K::Size)
        || !matches!(size.args(), [PropertyArg::Ty(t), PropertyArg::Expr(ContractExpr::Const(0))] if *t == node)
        || access.conjuncts.len() != 2
    {
        return false;
    }
    let allocated = access
        .conjuncts
        .iter()
        .any(|p| p.kind() == Some(K::Allocated) && is_link_fact(p, node));
    let in_bound = access.conjuncts.iter().any(|p| {
        p.kind() == Some(K::InBound)
            && matches!(p.args(), [_, PropertyArg::Ty(t), PropertyArg::Expr(ContractExpr::Const(1))] if *t == node)
    });
    allocated && in_bound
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
