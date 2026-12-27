//! Memory operations shared by Safety-Flow and verification.
use crate::{
    compat::MirTerminatorExt as _,
    util::mir_scan::{place_has_raw_deref, static_pointer},
};
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{Body, CastKind, Local, Location, Operand, Place, Rvalue, StatementKind, TerminatorKind},
    ty::TyCtxt,
};
use std::collections::HashSet;

/// Locals that hold the result of the compiler's safe `*box` deref lowering
/// (directly, or through copies and pointer casts). The compiler lowers `*box`
/// to a raw-pointer deref of a pointer produced by casting the box's inner
/// field to a raw pointer, and that deref is safe by the `Box` invariant, so it
/// is not a raw-pointer-deref checkpoint.
fn box_deref_transmute_locals(body: &Body<'_>) -> HashSet<Local> {
    let mut result = HashSet::new();
    let mut changed = true;
    while changed {
        changed = false;
        for bb in body.basic_blocks.iter() {
            for stmt in &bb.statements {
                let StatementKind::Assign(assign) = &stmt.kind else {
                    continue;
                };
                let (target, rhs) = &**assign;
                if !target.projection.is_empty() {
                    continue;
                }
                let from_box = if is_box_deref_cast(rhs) {
                    true
                } else if let Rvalue::Use(Operand::Copy(p) | Operand::Move(p), ..)
                | Rvalue::Cast(_, Operand::Copy(p) | Operand::Move(p), _) = rhs
                {
                    p.projection.is_empty() && result.contains(&p.local)
                } else {
                    false
                };
                if from_box && result.insert(target.local) {
                    changed = true;
                }
            }
        }
    }
    result
}

/// Whether `rvalue` is the compiler's lowering of the safe `*box` deref.
///
/// `BoxDerefTransmute` is the dedicated marker for this safe cast.
fn is_box_deref_cast(rvalue: &Rvalue<'_>) -> bool {
    matches!(rvalue, Rvalue::Cast(CastKind::BoxDerefTransmute, _, _))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RawPtrAccess {
    Write,
    Read,
    SharedRef,
    MutRef,
}

/// A pointer use in MIR, before attaching any verification obligations.
#[derive(Debug)]
pub struct RawDeref {
    pub location: Location,
    pub pointer: Local,
    pub access: RawPtrAccess,
    pub destination: Option<Local>,
}

pub fn raw_derefs<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> Vec<RawDeref> {
    let mut sites = Vec::new();
    if !tcx.is_mir_available(def_id) {
        return sites;
    }

    let body = tcx.optimized_mir(def_id);
    // The compiler lowers `*box` to a raw-pointer deref of the pointer produced
    // by casting the box's inner field to a raw pointer; that deref is safe by
    // the `Box` invariant, so it is not a raw-pointer-deref checkpoint.
    let box_derefs = box_deref_transmute_locals(body);
    // Filter out inlined library code, but keep macro expansions invoked from
    // this function's source file.
    let fn_span = tcx.def_span(def_id);
    let source_map = tcx.sess.source_map();
    let local_file = source_map.lookup_char_pos(fn_span.lo()).file;
    let in_fn_file = |span: rustc_span::Span| {
        let file = source_map.lookup_char_pos(span.source_callsite().lo()).file;
        std::sync::Arc::ptr_eq(&file, &local_file)
    };

    for (bb, data) in body.basic_blocks.iter_enumerated() {
        let mut push_deref = |place: &Place<'tcx>, stmt_index, access, destination| {
            // Skip safe `*box` derefs (see `box_deref_transmute_locals`).
            if !place_has_raw_deref(body, place) || box_derefs.contains(&place.local) {
                return;
            }
            sites.push(RawDeref {
                location: Location {
                    block: bb,
                    statement_index: stmt_index,
                },
                pointer: place.local,
                access,
                destination,
            });
        };

        for (stmt_index, stmt) in data.statements.iter().enumerate() {
            if !in_fn_file(stmt.source_info.span) {
                continue;
            }
            let StatementKind::Assign(assign) = &stmt.kind else {
                continue;
            };
            let (lhs, rhs) = &**assign;

            let is_write = place_has_raw_deref(body, lhs);
            if is_write {
                push_deref(lhs, stmt_index, RawPtrAccess::Write, None);
            }
            let destination = (!is_write).then_some(lhs.local);
            match rhs {
                Rvalue::Use(Operand::Copy(place) | Operand::Move(place), ..)
                | Rvalue::Discriminant(place) => {
                    push_deref(place, stmt_index, RawPtrAccess::Read, destination);
                }
                Rvalue::Ref(_, borrow_kind, place) => {
                    let access = if matches!(borrow_kind, rustc_middle::mir::BorrowKind::Mut { .. })
                    {
                        RawPtrAccess::MutRef
                    } else {
                        RawPtrAccess::SharedRef
                    };
                    push_deref(place, stmt_index, access, destination);
                }
                _ => {}
            }
        }

        let terminator = &data.rapx_terminator();
        if !in_fn_file(terminator.source_info.span) {
            continue;
        }
        let index = data.statements.len();
        match &terminator.kind {
            TerminatorKind::Drop { place, .. } => {
                push_deref(place, index, RawPtrAccess::Read, None)
            }
            TerminatorKind::Call { args, .. } | TerminatorKind::TailCall { args, .. } => {
                for arg in args {
                    if let Operand::Copy(place) | Operand::Move(place) = &arg.node {
                        push_deref(place, index, RawPtrAccess::Read, None);
                    }
                }
            }
            _ => {}
        }
    }
    sites
}

#[derive(Debug)]
pub struct StaticAccess<'tcx> {
    pub location: Location,
    pub operand: &'tcx Operand<'tcx>,
    pub static_id: DefId,
    pub local: Option<Local>,
}

/// Record pointers to whole mutable statics. Interior pointers are checked on dereference.
pub(crate) fn static_accesses<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> Vec<StaticAccess<'tcx>> {
    let mut sites = Vec::new();
    if !tcx.is_mir_available(def_id) {
        return sites;
    }
    let mut record = |location, operand: &'tcx Operand<'tcx>, local| {
        if let Operand::Constant(c) = operand
            && let Some((static_id, 0)) = static_pointer(tcx, c)
            && tcx.static_mutability(static_id).is_some_and(|m| m.is_mut())
        {
            sites.push(StaticAccess {
                location,
                operand,
                static_id,
                local,
            });
        }
    };
    let body = tcx.optimized_mir(def_id);
    for (block, data) in body.basic_blocks.iter_enumerated() {
        for (statement_index, stmt) in data.statements.iter().enumerate() {
            if let StatementKind::Assign(assign) = &stmt.kind
                && let (lhs, Rvalue::Use(op, ..)) = &**assign
            {
                record(
                    Location {
                        block,
                        statement_index,
                    },
                    op,
                    lhs.projection.is_empty().then_some(lhs.local),
                );
            }
        }
        if let TerminatorKind::Call { args, .. } | TerminatorKind::TailCall { args, .. } =
            &data.rapx_terminator().kind
        {
            for arg in args {
                record(
                    Location {
                        block,
                        statement_index: data.statements.len(),
                    },
                    &arg.node,
                    None,
                );
            }
        }
    }
    sites
}
