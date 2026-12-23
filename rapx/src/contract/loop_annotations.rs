//! Source annotations on Rust `while`, `loop` and `for` expressions.
//!
//! `rapx::loops::invariant` holds at the loop head on first entry and on every
//! backedge. The verifier can derive facts for a normal loop exit.
//! An empty `invariant()` requests pointer induction without supplying facts.
//! Reclaiming a cursor requires proof that later targets survive the release.
//! `rapx::loops::ensures` adds an explicit obligation at every normal exit.
//! `rapx::loops::exit` replaces that obligation at an annotated break.
//! Numeric comparisons also allow sums of names and unsuffixed integer literals.
//! At the head, `i` in `for i in lo..hi` denotes `Range.start`; `i` in
//! `for (i, x) in xs.iter().enumerate()` denotes `Enumerate.count`. The body
//! receives a separate local on `Some`. Numeric range invariants can be assumed
//! locally during symbolic replay. Supported loops can assume numeric facts and
//! initialized prefixes at an arbitrary iteration or on a summarized exit.
//! `mem(x, lo..hi) == mem(y, lo..hi)@loop_entry` compares current chunks
//! with memory before the first iteration of this loop. Bounds are evaluated
//! at the current head. For `0..n`, bounds may be zero, the cursor or n.
//! The proof replays whole-chunk transfers between two disjoint ranges.
//! A caller can use the exchange summary only if both directions follow
//! from the proved equalities at exhaustion.
//! Pointer invariants use ordinary MIR replay at the first visit. A checked
//! write footprint or complete backedge replay can establish preservation.
//! Pointer obligations do not supply assumptions about an abstract heap.
//! No clause is a function precondition.

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;

mod bind;
pub(crate) use bind::{CollectedLoops, collect};

pub(crate) fn local_init_array(
    ty: rustc_middle::ty::Ty<'_>,
) -> Option<(rustc_middle::ty::Ty<'_>, rustc_middle::ty::Const<'_>)> {
    use rustc_middle::ty::TyKind;

    let TyKind::Adt(def, args) = ty.kind() else {
        return None;
    };
    if !crate::def_ids::type_ids::is_maybe_uninit_type(def.did()) {
        return None;
    }
    let TyKind::Array(element, length) = args.type_at(0).kind_ref() else {
        return None;
    };
    Some((*element, *length))
}

use crate::compat::FxHashMap;
use rustc_middle::mir::BasicBlock;
use rustc_span::Span;

pub(crate) use safety_tags::loops::LoopAnnotationKind;
use safety_tags::loops::{LoopTerm, read_clause};
use safety_tags::{loops::integer_literal, syntax::unparen};

/// Local to one MIR body. All clauses at a head share the same binding context.
pub(crate) type LoopAnnotations<'tcx> = FxHashMap<BasicBlock, Vec<LoopAnnotation<'tcx>>>;

/// One source attribute. Its kind determines when its properties apply.
/// These properties never enter the function's caller requirements.
#[derive(Clone, Debug)]
pub(crate) struct LoopSite {
    pub span: Span,
    pub name: LoopAnnotationKind,
    /// Source extent used to identify the loop's normal exits.
    pub loop_span: Option<Span>,
    /// Source span of the break that completes this loop.
    pub break_span: Option<Span>,
}

pub(crate) type LoopAnnotation<'tcx> = super::ContractClause<'tcx, LoopSite>;
