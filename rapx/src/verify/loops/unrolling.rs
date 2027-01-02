//! Estimate repeat counts for checkpoint and exit verification.
use crate::compat::MirTerminatorExt as _;
use crate::{
    analysis::dataflow::{
        loop_sensitivity::{LoopSensitivityAnalyzer, SafetySink},
        mir_effects::{OwnedIteratorCall, owned_iterator_call},
    },
    contract::Property,
    util::def_use::RelevantPlaces,
    verify::{slicer::bind_callsite_roots, target::FunctionTarget},
};
use rustc_middle::{mir::TerminatorKind, ty::TyCtxt};

/// Estimate the extra backedges needed to reach exhaustion. An array
/// iterator may already be partly consumed, so its capacity is only a hint.
pub(in crate::verify) fn array_exit_repeat<'tcx>(
    tcx: TyCtxt<'tcx>,
    target: &FunctionTarget<'tcx>,
) -> usize {
    let body = target
        .body
        .unwrap_or_else(|| tcx.optimized_mir(target.def_id));
    let mut repeat = 0;
    for &header in target.loop_annotations.keys() {
        if let TerminatorKind::Call { func, args, .. } =
            &body.basic_blocks[header].rapx_terminator().kind
            && let Some(OwnedIteratorCall::Next(Some(len))) =
                owned_iterator_call(tcx, body, func, args)
            && let Ok(extra) = usize::try_from(len.saturating_sub(1))
            && extra <= crate::limit::MAX_AUTO_REPEAT
        {
            repeat = repeat.max(extra);
        }
    }
    repeat
}

pub(in crate::verify) fn repeat_for_target<'tcx>(
    tcx: TyCtxt<'tcx>,
    target: &FunctionTarget<'tcx>,
) -> usize {
    if !tcx.is_mir_available(target.def_id) {
        return 0;
    }
    let mut sinks = Vec::new();

    for checkpoint in target.all_checkpoints() {
        let properties = target.properties_for_callsite(checkpoint);
        if properties.is_empty() {
            continue;
        }

        for property in properties.iter() {
            // Expand `Or` compound contracts into their atoms so the
            // loop planner reasons about the underlying primitives (e.g.
            // `ValidPtr = Size::<T>(0) || Deref` → `Allocated`/`InBound`).
            let mut atoms = Vec::new();
            collect_atoms(property, &mut atoms);
            for atom in atoms {
                let mut roots = RelevantPlaces::from_property(atom);
                bind_callsite_roots(tcx, &mut roots, checkpoint);
                if roots.locals.is_empty() {
                    continue;
                }
                sinks.push(SafetySink {
                    block: checkpoint.block,
                    property: atom,
                    roots,
                });
            }
        }
    }

    if sinks.is_empty() {
        return 0;
    }
    let body = target
        .body
        .unwrap_or_else(|| tcx.optimized_mir(target.def_id));
    LoopSensitivityAnalyzer::new(tcx).analyze(target.def_id, body, &sinks)
}

/// Collect the atom leaves of a (possibly compound) property tree.
fn collect_atoms<'a, 'tcx>(property: &'a Property<'tcx>, out: &mut Vec<&'a Property<'tcx>>) {
    match property {
        Property::Atom(_) => out.push(property),
        Property::And(and) => {
            for conjunct in &and.conjuncts {
                collect_atoms(conjunct, out);
            }
        }
        Property::Or(or) => {
            for disjunct in &or.disjuncts {
                collect_atoms(disjunct, out);
            }
        }
    }
}
