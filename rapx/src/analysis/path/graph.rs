use super::PathTree;
use crate::compat::MirTerminatorExt as _;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::compat::{FxHashMap, FxHashSet};
use crate::graphs::{
    cfg::{CfgBlock, ControlFlowGraph},
    scc::{Scc, SccInfo},
};
use crate::util::mir_utils;
use rustc_middle::{
    mir::{
        AggregateKind, BasicBlock, BinOp, Body, CastKind, Local, Operand, ProjectionElem, Rvalue,
        StatementKind, SwitchTargets, Terminator, TerminatorKind, UnOp, UnwindAction,
    },
    ty::{TyCtxt, TyKind},
};
use rustc_span::def_id::DefId;
use std::rc::Rc;

use crate::limit::{
    SCC_MAX_DEPTH, SCC_MAX_PATH_LEN, SCC_MAX_SEEN_PATHS, SCC_PATH_CACHE_LIMIT, TargetTimeBudget,
    WHOLE_CFG_PATH_DEPTH_LIMIT,
};

/// Check whether the current entry→entry sub-path introduces a new block
/// *sequence* (not just new blocks).  Different branch choices inside the SCC
/// produce different sequences even when all block IDs have already been seen,
/// e.g. `if i % 2 == 0 { A } else { B }` alternates between two paths through
/// the same set of blocks on successive loop iterations.
fn check_postfix_segment(
    path: &[usize],
    enter: usize,
    segment_counts: &mut FxHashMap<Vec<usize>, usize>,
    max_repeats: usize,
) -> bool {
    let segment = extract_segment(path, enter);
    let count = segment_counts.entry(segment).or_insert(0);
    *count += 1;
    *count == 1 || *count - 1 <= max_repeats
}

fn extract_segment(path: &[usize], enter: usize) -> Vec<usize> {
    let prev_pos = path[..path.len() - 1]
        .iter()
        .rposition(|&node| node == enter)
        .unwrap_or(0);
    path[prev_pos + 1..path.len() - 1].to_vec()
}

/// A bounded path through an SCC region, possibly repeating a postfix segment.
///
/// `blocks` is the ordered sequence of MIR block indices from the SCC entry
/// to the last block before exiting. The last block may have multiple CFG
/// successors outside the SCC (e.g. a `SwitchInt` branching to different
/// out-of-SCC targets), which are stored in `exit_successors`.
///
/// For example, in a loop with `switch x { A => loop_body, B => done1, C => done2 }`,
/// the corresponding `SccPath` would have `exit_successors = [done1, done2]`
/// — the DFS forks recursively into each of these when constructing paths.
#[derive(Clone, Debug)]
pub struct SccPath {
    pub blocks: Vec<usize>,
    pub exit_successors: Vec<usize>,
}

/// The Some/None dispatch of a private range with a proved concrete trip count.
#[derive(Clone, Copy)]
pub(crate) struct ExactRange {
    pub(crate) dispatch: usize,
    pub(crate) some: usize,
    pub(crate) none: usize,
    pub(crate) iterations: usize,
}

/// Per-block facts collected during construction for path reachability
/// analysis: which locals are assigned, and the origin of each local's value.
#[derive(Clone, Debug, Default)]
pub struct BlockFacts {
    pub assigned_locals: Vec<usize>,
    /// Maps a local to the origin of its value.
    pub origin: FxHashMap<usize, LocalOrigin>,
}
/// The right-hand operand of a sum/comparison: a constant or a local.
#[derive(Clone, Copy, Debug)]
pub enum Rhs {
    /// A compile-time constant.
    Const(usize),
    /// A local.
    Local(usize),
}

/// The single MIR expression that defined a local's value.
#[derive(Clone, Debug)]
pub enum Expr {
    /// `dest = lhs + rhs`.
    Add { lhs: usize, rhs: Rhs },
    /// `dest = src % divisor`.
    Rem { src: usize, divisor: usize },
    /// `dest = !src`.
    Not { src: usize },
    /// `dest = lhs & rhs` (a boolean conjunction).
    And { lhs: usize, rhs: usize },
    /// `dest = lhs <op> rhs` (`Lt`/`Le`/`Gt`/`Ge`/`Eq`/`Ne`).
    Cmp { op: BinOp, lhs: usize, rhs: Rhs },
}

/// The origin of a local's value: a constant, a copy of another local, or an
/// expression result.
#[derive(Clone, Debug)]
pub enum LocalOrigin {
    /// `dest` is the given constant value.
    Const(usize),
    /// `dest` is a copy of another local.
    Copy(usize),
    /// `dest` is an expression result.
    Expr(Expr),
}

impl LocalOrigin {
    /// The copied-from local, if this is a copy origin.
    fn as_copy(&self) -> Option<&usize> {
        match self {
            LocalOrigin::Copy(src) => Some(src),
            _ => None,
        }
    }

    /// The constant value, if this is a constant origin.
    fn as_const(&self) -> Option<&usize> {
        match self {
            LocalOrigin::Const(val) => Some(val),
            _ => None,
        }
    }
}

fn first_field_projection(place: &rustc_middle::mir::Place<'_>) -> Option<usize> {
    for proj in place.projection.iter() {
        if let rustc_middle::mir::ProjectionElem::Field(field, _) = proj {
            return Some(field.as_usize());
        }
    }
    None
}

/// Enum discriminant metadata used by `check_switch_transition`.
///
/// `source_of` maps a discriminant local to the ADT local it was read from
/// (via `Rvalue::Discriminant`).  `variant_count_of` tracks the number of
/// variants for each ADT local, used to determine whether a `SwitchInt`
/// otherwise-target is uniquely determined.
#[derive(Clone, Debug, Default)]
pub struct DiscriminantInfo {
    pub source_of: FxHashMap<usize, usize>,
    pub variant_count_of: FxHashMap<usize, usize>,
}

/// Path-sensitive facts (constant values and relational bounds)
/// tracked while enumerating a single path.
#[derive(Clone, Default, PartialEq, Eq)]
pub(crate) struct ConstraintSet {
    /// `local -> concrete value` (or `usize::MAX` for the known-nonnull sentinel).
    consts: FxHashMap<usize, usize>,
    /// `lhs -> [(rhs, strict)]`: `lhs < rhs` when `strict`, else `lhs <= rhs`.
    bounds: FxHashMap<usize, Vec<(usize, bool)>>,
}

/// CFG augmented with per-block facts and discriminant metadata
/// for path reachability analysis.
///
/// The graph combines per-block assignments and function-wide value sources
/// to update constraints and prune infeasible branches during enumeration.
#[derive(Clone)]
pub struct PathGraph<'tcx> {
    /// Function CFG with SCC metadata attached to its blocks.
    pub cfg: ControlFlowGraph<'tcx>,
    facts: ReachabilityFacts,
}

/// MIR facts collected once and reused for path reachability checks.
#[derive(Clone)]
struct ReachabilityFacts {
    /// Statement assignments and recognized value origins, indexed by MIR block.
    block_info: Vec<BlockFacts>,
    /// Defining block for locals assigned exactly once by a statement.
    unique_defs: Vec<Option<usize>>,
    /// Enum discriminant sources and variant counts used to resolve switch branches.
    disc_info: DiscriminantInfo,
    /// Maps an aggregate field ID to the local used to initialize it.
    aggregate_field_sources: FxHashMap<usize, usize>,
    /// Maps a destination local to the field ID it was copied or moved from.
    field_projection_source: FxHashMap<usize, usize>,
    /// Maps cast destinations to source locals that path checks can reuse.
    cast_chains: FxHashMap<usize, usize>,
}

/// Scan a function's MIR and collect its per-block constant/discriminant
/// metadata and source maps.
fn build_function_info<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    body: &Body<'tcx>,
) -> ReachabilityFacts {
    let basicblocks = &body.basic_blocks;
    let mut block_info = Vec::new();
    let mut unique_defs = vec![None; body.local_decls.len()];
    let mut defined = vec![false; body.local_decls.len()];
    defined[1..body.arg_count + 1].fill(true);
    let mut define = |dest: usize, block: Option<usize>| {
        unique_defs[dest] = if defined[dest] { None } else { block };
        defined[dest] = true;
    };
    let mut disc_info = DiscriminantInfo::default();
    let mut aggregate_field_sources: FxHashMap<usize, usize> = FxHashMap::default();
    let mut field_projection_source: FxHashMap<usize, usize> = FxHashMap::default();
    let mut cast_chains: FxHashMap<usize, usize> = FxHashMap::default();
    let mut opaque_int_casts = FxHashSet::default();

    // Intern field identities above the MIR local range. Only the pair is
    // used for identity, so neither component needs a reserved bit width.
    let mut fields = FxHashMap::default();
    let mut field_id = |local: Local, index: usize| {
        let next = body.local_decls.len() + fields.len();
        *fields.entry((local, index)).or_insert(next)
    };
    let rhs_operand = |operand: &Operand<'tcx>| match operand {
        Operand::Constant(c) => c
            .const_
            .try_eval_bits(tcx, crate::compat::typing_env_post_analysis(tcx, def_id))
            .and_then(|v| usize::try_from(v).ok())
            .map(Rhs::Const),
        Operand::Copy(place) | Operand::Move(place) if place.projection.is_empty() => {
            Some(Rhs::Local(place.local.as_usize()))
        }
        _ => None,
    };

    for i in 0..basicblocks.len() {
        let bb = &basicblocks[BasicBlock::from(i)];
        let mut info = BlockFacts::default();

        for stmt in &bb.statements {
            if let StatementKind::Assign(assign) = &stmt.kind {
                let (place, rvalue) = &**assign;
                let dest = place.local.as_usize();
                // Writing through (*ptr).field doesn't reassign ptr itself,
                // so ptr's constraint should not be cleared.
                let is_deref = place
                    .projection
                    .iter()
                    .any(|p| matches!(p, ProjectionElem::Deref));
                if is_deref {
                    // A write through a pointer defines neither its address
                    // nor its discriminant, including for global origin lookup.
                    continue;
                }
                define(dest, place.projection.is_empty().then_some(i));
                if !info.assigned_locals.contains(&dest) {
                    info.assigned_locals.push(dest);
                }
                match rvalue {
                    Rvalue::Use(Operand::Constant(c), ..) => {
                        let typing_env = crate::compat::typing_env_post_analysis(tcx, def_id);
                        let val = match c.const_.ty().kind() {
                            TyKind::Bool => c
                                .const_
                                .try_eval_bool(tcx, typing_env)
                                .map(|b| if b { 1 } else { 0 }),
                            TyKind::Int(_) | TyKind::Uint(_) => c
                                .const_
                                .try_eval_bits(tcx, typing_env)
                                .and_then(|v| usize::try_from(v).ok()),
                            _ => None,
                        };
                        if let Some(val) = val {
                            info.origin.insert(dest, LocalOrigin::Const(val));
                        }
                    }
                    Rvalue::Use(Operand::Copy(src) | Operand::Move(src), ..) => {
                        let src_local = src.local.as_usize();
                        if let Some(field_proj) = first_field_projection(src) {
                            field_projection_source.insert(dest, field_id(src.local, field_proj));
                        }
                        if !src
                            .projection
                            .iter()
                            .any(|projection| matches!(projection, ProjectionElem::Deref))
                        {
                            info.origin.insert(dest, LocalOrigin::Copy(src_local));
                        }
                    }
                    Rvalue::Discriminant(rv_place) => {
                        // Distinct projected enums can share a base local.
                        if rv_place.projection.is_empty() {
                            let src_local = rv_place.local.as_usize();
                            disc_info.source_of.insert(dest, src_local);
                            if let std::collections::hash_map::Entry::Vacant(e) =
                                disc_info.variant_count_of.entry(src_local)
                            {
                                let src_ty = body.local_decls[rv_place.local].ty;
                                if let TyKind::Adt(adt_def, _) = src_ty.kind() {
                                    let num = adt_def.variants().len();
                                    if num > 0 {
                                        e.insert(num);
                                    }
                                }
                            }
                        } else {
                            disc_info.source_of.remove(&dest);
                        }
                    }
                    Rvalue::Aggregate(kind, operands) => {
                        if let AggregateKind::Adt(_, _, _, _, _) = kind.as_ref() {
                            for (field_idx, operand) in operands.iter().enumerate() {
                                if let Operand::Copy(src) | Operand::Move(src) = operand {
                                    let key = field_id(place.local, field_idx);
                                    let src_local = src.local.as_usize();
                                    aggregate_field_sources.insert(key, src_local);
                                }
                            }
                        }
                        let discr = match kind.as_ref() {
                            AggregateKind::Adt(_, variant_idx, _, _, _) => {
                                Some(variant_idx.as_usize())
                            }
                            _ => None,
                        };
                        if let Some(discr) = discr {
                            info.origin.insert(dest, LocalOrigin::Const(discr));
                            if let std::collections::hash_map::Entry::Vacant(e) =
                                disc_info.variant_count_of.entry(dest)
                            {
                                let dest_ty = body.local_decls[place.local].ty;
                                if let TyKind::Adt(adt_def, _) = dest_ty.kind() {
                                    let num = adt_def.variants().len();
                                    if num > 0 {
                                        e.insert(num);
                                    }
                                }
                            }
                        }
                    }
                    Rvalue::BinaryOp(BinOp::AddWithOverflow, operands) => {
                        let (lhs, rhs): (&Operand<'_>, &Operand<'_>) = (&operands.0, &operands.1);
                        if let Some(lhs_local) = match lhs {
                            Operand::Copy(l) | Operand::Move(l) if l.projection.is_empty() => {
                                Some(l.local.as_usize())
                            }
                            Operand::Copy(l) | Operand::Move(l) => {
                                first_field_projection(l).map(|f| field_id(l.local, f))
                            }
                            _ => None,
                        } {
                            if let Some(rhs_kind) = rhs_operand(rhs) {
                                info.origin.insert(
                                    dest,
                                    LocalOrigin::Expr(Expr::Add {
                                        lhs: lhs_local,
                                        rhs: rhs_kind,
                                    }),
                                );
                            }
                        }
                    }
                    Rvalue::BinaryOp(op, operands)
                        if matches!(
                            op,
                            BinOp::Lt
                                | BinOp::Le
                                | BinOp::Gt
                                | BinOp::Ge
                                | BinOp::Eq
                                | BinOp::Ne
                                | BinOp::BitAnd
                        ) =>
                    {
                        let (lhs, rhs): (&Operand<'_>, &Operand<'_>) = (&operands.0, &operands.1);
                        let lhs_local = match lhs {
                            Operand::Copy(l) | Operand::Move(l) if l.projection.is_empty() => {
                                Some(l.local.as_usize())
                            }
                            _ => None,
                        };
                        if let Some(lhs_local) = lhs_local {
                            let Some(rhs_kind) = rhs_operand(rhs) else {
                                continue;
                            };
                            if matches!(op, BinOp::BitAnd) {
                                // `dest = lhs & rhs`: only a boolean conjunction
                                // (and thus resolvable) when `dest` is a bool and
                                // `rhs` is a local.
                                if let Rhs::Local(rhs_local) = rhs_kind
                                    && matches!(
                                        body.local_decls[place.local].ty.kind(),
                                        TyKind::Bool
                                    )
                                {
                                    info.origin.insert(
                                        dest,
                                        LocalOrigin::Expr(Expr::And {
                                            lhs: lhs_local,
                                            rhs: rhs_local,
                                        }),
                                    );
                                }
                            } else {
                                info.origin.insert(
                                    dest,
                                    LocalOrigin::Expr(Expr::Cmp {
                                        op: *op,
                                        lhs: lhs_local,
                                        rhs: rhs_kind,
                                    }),
                                );
                            }
                        }
                    }
                    Rvalue::BinaryOp(BinOp::Rem, operands) => {
                        let (lhs, rhs): (&Operand<'_>, &Operand<'_>) = (&operands.0, &operands.1);
                        if let Some(lhs_local) = match lhs {
                            Operand::Copy(l) | Operand::Move(l) if l.projection.is_empty() => {
                                Some(l.local.as_usize())
                            }
                            _ => None,
                        } {
                            let divisor = match rhs {
                                Operand::Constant(c) => {
                                    let typing_env =
                                        crate::compat::typing_env_post_analysis(tcx, def_id);
                                    c.const_
                                        .try_eval_bits(tcx, typing_env)
                                        .and_then(|v| usize::try_from(v).ok())
                                }
                                _ => None,
                            };
                            if let Some(divisor) = divisor
                                && divisor != 0
                            {
                                info.origin.insert(
                                    dest,
                                    LocalOrigin::Expr(Expr::Rem {
                                        src: lhs_local,
                                        divisor,
                                    }),
                                );
                            }
                        }
                    }
                    Rvalue::UnaryOp(unop, operand) => {
                        if matches!(unop, UnOp::Not)
                            && let Operand::Copy(src) | Operand::Move(src) = operand
                        {
                            info.origin.insert(
                                dest,
                                LocalOrigin::Expr(Expr::Not {
                                    src: src.local.as_usize(),
                                }),
                            );
                        }
                    }
                    Rvalue::Cast(CastKind::IntToInt, operand, target) => {
                        // Path constants are raw bits. Even a value-preserving signed
                        // widening can change them. Leave such casts to the VM.
                        let pointer_bits = tcx.data_layout.pointer_size().bits();
                        if place.projection.is_empty()
                            && let Some(src) = mir_utils::extract_local(operand)
                            && let TyKind::Uint(from) = body.local_decls[src].ty.kind()
                            && let TyKind::Uint(to) = target.kind()
                            && from.bit_width().unwrap_or(pointer_bits)
                                <= to.bit_width().unwrap_or(pointer_bits)
                        {
                            cast_chains.insert(dest, src.as_usize());
                        } else {
                            opaque_int_casts.insert(dest);
                        }
                    }
                    Rvalue::Cast(_, operand, _) => {
                        if let Operand::Copy(src) | Operand::Move(src) = operand
                            && matches!(
                                body.local_decls[place.local].ty.kind(),
                                TyKind::RawPtr(..) | TyKind::Int(..) | TyKind::Uint(..)
                            )
                        {
                            cast_chains.insert(dest, src.local.as_usize());
                        }
                    }
                    _ => {} // close match rvalue
                }
            }
        }

        // A call result or a resumed yield also overwrites its destination,
        // but neither provides a statement origin we can follow.
        if let TerminatorKind::Call { destination, .. }
        | TerminatorKind::Yield {
            resume_arg: destination,
            ..
        } = &bb.rapx_terminator().kind
            && let Some(local) = destination.as_local()
        {
            define(local.as_usize(), None);
        }
        block_info.push(info);
    }

    // The map is global: another block may cast into the same local.
    for dest in opaque_int_casts {
        cast_chains.remove(&dest);
    }

    field_projection_source.retain(|dest, _| unique_defs[*dest].is_some());
    ReachabilityFacts {
        block_info,
        unique_defs,
        disc_info,
        aggregate_field_sources,
        field_projection_source,
        cast_chains,
    }
}

impl<'tcx> PathGraph<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>, def_id: DefId) -> PathGraph<'tcx> {
        let body = tcx.optimized_mir(def_id);
        Self::build_with_body(tcx, def_id, body, false)
    }

    /// Build a path graph from an explicit MIR body (rather than
    /// `optimized_mir(def_id)`). Used to verify a monomorphized body whose
    /// `def_id` is still the generic function.
    pub fn new_with_body(tcx: TyCtxt<'tcx>, def_id: DefId, body: &Body<'tcx>) -> PathGraph<'tcx> {
        Self::build_with_body(tcx, def_id, body, true)
    }

    fn build_with_body(
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        body: &Body<'tcx>,
        retain_body: bool,
    ) -> PathGraph<'tcx> {
        let basicblocks = &body.basic_blocks;
        let mut cfg_blocks = Vec::<CfgBlock>::new();

        for i in 0..basicblocks.len() {
            let bb = &basicblocks[BasicBlock::from(i)];
            let mut cfg_block = CfgBlock::new(i, bb.is_cleanup);

            let terminator = &bb.rapx_terminator();

            match terminator.kind.clone() {
                TerminatorKind::Goto { ref target, .. } => {
                    cfg_block.add_next(target.as_usize());
                }
                TerminatorKind::SwitchInt {
                    discr: _,
                    ref targets,
                } => {
                    for (_, ref target) in targets.iter() {
                        cfg_block.add_next(target.as_usize());
                    }
                    cfg_block.add_next(targets.otherwise().as_usize());
                }
                TerminatorKind::Drop {
                    place: _,
                    target,
                    unwind,
                    replace: _,
                    drop: _,
                } => {
                    cfg_block.add_next(target.as_usize());
                    if let UnwindAction::Cleanup(target) = unwind {
                        cfg_block.add_next(target.as_usize());
                    }
                }
                TerminatorKind::Call {
                    ref target,
                    ref unwind,
                    ..
                } => {
                    if let Some(tt) = target {
                        cfg_block.add_next(tt.as_usize());
                    }
                    if let UnwindAction::Cleanup(tt) = unwind {
                        cfg_block.add_next(tt.as_usize());
                    }
                }
                TerminatorKind::Assert {
                    cond: _,
                    expected: _,
                    msg: _,
                    ref target,
                    ref unwind,
                } => {
                    cfg_block.add_next(target.as_usize());
                    if let UnwindAction::Cleanup(target) = unwind {
                        cfg_block.add_next(target.as_usize());
                    }
                }
                TerminatorKind::Yield {
                    value: _,
                    ref resume,
                    resume_arg: _,
                    ref drop,
                } => {
                    cfg_block.add_next(resume.as_usize());
                    if let Some(target) = drop {
                        cfg_block.add_next(target.as_usize());
                    }
                }
                TerminatorKind::FalseEdge {
                    ref real_target,
                    imaginary_target: _,
                } => {
                    cfg_block.add_next(real_target.as_usize());
                }
                TerminatorKind::FalseUnwind {
                    ref real_target,
                    unwind: _,
                } => {
                    cfg_block.add_next(real_target.as_usize());
                }
                TerminatorKind::InlineAsm {
                    template: _,
                    operands: _,
                    options: _,
                    line_spans: _,
                    ref unwind,
                    targets,
                    asm_macro: _,
                } => {
                    for target in targets {
                        cfg_block.add_next(target.as_usize());
                    }
                    if let UnwindAction::Cleanup(target) = unwind {
                        cfg_block.add_next(target.as_usize());
                    }
                }
                _ => {}
            }

            cfg_blocks.push(cfg_block);
        }

        let mut cfg = ControlFlowGraph::new(def_id, tcx, cfg_blocks);
        if retain_body {
            cfg.set_body_override(body.clone());
        }
        let facts = build_function_info(tcx, def_id, body);
        PathGraph { cfg, facts }
    }

    /// Enum discriminant sources and variant counts collected from MIR.
    pub fn disc_info(&self) -> &DiscriminantInfo {
        &self.facts.disc_info
    }

    pub fn find_scc(&mut self) {
        self.cfg.find_scc();
        self.populate_all_child_sccs();
    }

    pub(crate) fn refresh_scc(&mut self) {
        for (index, block) in self.cfg.blocks.iter_mut().enumerate() {
            block.scc = SccInfo::new(index);
        }
        self.find_scc();
    }

    pub fn def_id(&self) -> DefId {
        self.cfg.def_id
    }

    pub fn tcx(&self) -> TyCtxt<'tcx> {
        self.cfg.tcx
    }

    pub fn cfg_block(&self, index: usize) -> &CfgBlock {
        self.cfg.block(index)
    }

    pub fn cfg_block_mut(&mut self, index: usize) -> &mut CfgBlock {
        self.cfg.block_mut(index)
    }

    /// Retrieve the MIR terminator for the block at `index` on demand.
    pub fn terminator(&self, index: usize) -> Option<&Terminator<'tcx>> {
        self.cfg.terminator(index)
    }

    pub fn is_cleanup_block(&self, index: usize) -> bool {
        self.cfg
            .blocks
            .get(index)
            .map(|b| b.is_cleanup)
            .unwrap_or(false)
    }

    /// Get the number of variants for a constraint local (in this function's local
    /// namespace). First checks the pre-populated `variant_count_of` hashmap,
    /// then falls back to the local's declared type (for ADT locals that gained
    /// their type through field projections in nested destructuring patterns
    /// rather than explicit construction).
    fn get_variant_count(&self, local: usize) -> Option<usize> {
        if let Some(&count) = self.facts.disc_info.variant_count_of.get(&local) {
            return Some(count);
        }
        let body = self.cfg.body();
        let mut ty = body.local_decls[Local::from_usize(local)].ty;
        while let TyKind::Ref(_, inner_ty, _) | TyKind::RawPtr(inner_ty, _) = ty.kind_ref() {
            ty = *inner_ty;
        }
        match ty.kind() {
            TyKind::Adt(adt_def, _) if adt_def.is_enum() => Some(adt_def.variants().len()),
            _ => None,
        }
    }

    /// Check a single transition `cur -> next` for reachability and update
    /// discriminant constraints. Returns `false` if the transition is
    /// provably unreachable.
    fn check_transition(&self, cur: usize, next: usize, cs: &mut ConstraintSet) -> bool {
        if let Some(info) = self.facts.block_info.get(cur) {
            for local in &info.assigned_locals {
                // Clear both the local and its canonical form (a loop counter
                // `i = (_add).0` canonicalizes to `(_add, 0)`).
                cs.bounds.remove(local);
                cs.bounds.remove(&self.canonical_field(*local));
                // A copy overwrites its destination. An old destination fact
                // may come from an earlier iteration and says nothing about src.
                if let Some(&src) = info.origin.get(local).and_then(LocalOrigin::as_copy)
                    && let Some(val) = self.resolve_local_value(src, cs)
                {
                    cs.consts.insert(*local, val);
                    continue;
                }
                if let Some(&val) = info.origin.get(local).and_then(LocalOrigin::as_const) {
                    cs.consts.insert(*local, val);
                    continue;
                }
                cs.consts.remove(local);
            }
        }

        // Also clear constraints for locals assigned by the terminator
        // (e.g. _13 = Iterator::next() in a Call terminator). The block's
        // assigned_locals only covers statement-level assignments, so
        // terminator-side assignments are handled here.
        if let Some(terminator) = self.terminator(cur) {
            let assigned = match &terminator.kind {
                TerminatorKind::Call { destination, .. } => Some(destination.local.as_usize()),
                TerminatorKind::Yield { resume_arg, .. } => Some(resume_arg.local.as_usize()),
                _ => None,
            };
            if let Some(local) = assigned {
                cs.bounds.remove(&local);
                if let Some(block_info) = self.facts.block_info.get(cur) {
                    if let Some(&val) = block_info
                        .origin
                        .get(&local)
                        .and_then(LocalOrigin::as_const)
                    {
                        cs.consts.insert(local, val);
                    } else {
                        cs.consts.remove(&local);
                    }
                } else {
                    cs.consts.remove(&local);
                }
            }
        }

        if let Some(terminator) = self.terminator(cur)
            && let TerminatorKind::Call {
                func,
                args,
                destination,
                ..
            } = &terminator.kind
            && let Some(callee) = mir_utils::dep_callee_def_id(func)
        {
            let dest = destination.local.as_usize();
            if crate::def_ids::lang_api::is_try_branch(self.tcx(), callee)
                && let Some(source) = args.first().and_then(|arg| arg.node.place())
            {
                let source_local = source.local.as_usize();
                let source_ty = self.cfg.body().local_decls[source.local].ty;
                if let TyKind::Adt(adt, _) = source_ty.kind()
                    && let Some(value) = cs.consts.get(&source_local).copied()
                {
                    let branch = if crate::def_ids::diagnostic_api::is_option(self.tcx(), adt.did())
                    {
                        match value {
                            0 => Some(1),
                            1 => Some(0),
                            _ => None,
                        }
                    } else if crate::def_ids::diagnostic_api::is_result(self.tcx(), adt.did()) {
                        (value <= 1).then_some(value)
                    } else {
                        None
                    };
                    if let Some(branch) = branch {
                        cs.consts.insert(dest, branch);
                    }
                }
            }
        }

        // Carry bounds from a field's source to the constructed aggregate field.
        for (&field, &src) in &self.facts.aggregate_field_sources {
            let canon = self.canonical_field(src);
            if let Some(src_bounds) = cs.bounds.get(&canon).cloned() {
                let entry = cs.bounds.entry(field).or_default();
                for (r, s) in src_bounds {
                    if !entry.iter().any(|&(rr, ss)| rr == r && ss == s) {
                        entry.push((r, s));
                    }
                }
            }
        }

        let successors = &self.cfg.block(cur).next;
        if !successors.contains(&next) && !self.is_unwind_target(cur, next) {
            return false;
        }

        if !self.check_switch_transition(cur, next, cs) {
            return false;
        }

        if !self.check_assert_transition(cur, next, cs) {
            return false;
        }

        true
    }

    fn check_assert_transition(&self, cur: usize, next: usize, cs: &mut ConstraintSet) -> bool {
        let Some(terminator) = self.cfg.terminator(cur) else {
            return true;
        };
        let TerminatorKind::Assert {
            cond,
            expected,
            target,
            ..
        } = &terminator.kind
        else {
            return true;
        };
        if next != target.as_usize() {
            return true;
        }
        // On the assert-passed path the condition holds: if it is a comparison
        // like `x > 0` / `x != 0`, mark `x` as known-nonzero so a downstream
        // `x == 0` branch (e.g. `RawVec::allocate_in`'s zero-capacity path) is
        // pruned.
        self.mark_assert_nonzero(cond, *expected, cs);
        let cond_local = match cond {
            Operand::Copy(p) | Operand::Move(p) => p.local.as_usize(),
            Operand::Constant(c) => {
                let typing_env =
                    crate::compat::typing_env_post_analysis(self.cfg.tcx, self.cfg.def_id);
                return c
                    .const_
                    .try_eval_bool(self.cfg.tcx, typing_env)
                    .is_none_or(|value| value == *expected);
            }
            Operand::RuntimeChecks(_) => return true,
        };
        // The assert passes when `cond == expected`: overflow and
        // division-by-zero checks are `assert(!cond)`.
        self.resolve_bool_local(cond_local, cs)
            .is_none_or(|v| (v == 1) == *expected)
    }

    /// Mark `lhs` as non-zero when the assert condition is `lhs > 0` / `!= 0`.
    fn mark_assert_nonzero(&self, cond: &Operand<'_>, expected: bool, cs: &mut ConstraintSet) {
        if !expected {
            return;
        }
        let (Operand::Copy(p) | Operand::Move(p)) = cond else {
            return;
        };
        let cond_local = p.local.as_usize();
        let Some(LocalOrigin::Expr(Expr::Cmp { op, lhs, rhs })) = self
            .facts
            .block_info
            .iter()
            .find_map(|info| info.origin.get(&cond_local).cloned())
        else {
            return;
        };
        let nonzero = matches!(
            (op, rhs),
            (BinOp::Gt, Rhs::Const(0)) | (BinOp::Ge, Rhs::Const(1)) | (BinOp::Ne, Rhs::Const(0))
        );
        if nonzero {
            cs.consts.insert(lhs, usize::MAX);
        }
    }

    /// Record the relational fact `lhs < rhs` (strict) or `lhs <= rhs` (non-strict).
    fn record_bound(cs: &mut ConstraintSet, lhs: usize, rhs: usize, strict: bool) {
        let entry = cs.bounds.entry(lhs).or_default();
        if !entry.iter().any(|&(r, s)| r == rhs && s == strict) {
            entry.push((rhs, strict));
        }
    }

    /// Is `lhs <= rhs` known (either `lhs < rhs` or `lhs <= rhs` recorded)?
    fn bound_le_known(&self, lhs: usize, rhs: usize, cs: &ConstraintSet) -> bool {
        cs.bounds
            .get(&lhs)
            .is_some_and(|v| v.iter().any(|&(r, _)| r == rhs))
    }

    /// Is `lhs < rhs` known (a strict bound recorded)?
    fn bound_lt_known(&self, lhs: usize, rhs: usize, cs: &ConstraintSet) -> bool {
        cs.bounds
            .get(&lhs)
            .is_some_and(|v| v.iter().any(|&(r, s)| r == rhs && s))
    }

    /// Resolve an order comparison to `Some(true)` / `Some(false)` from the
    /// recorded relational bounds, or `None` when undetermined.
    fn relation_status(&self, op: BinOp, lhs: usize, rhs: Rhs, cs: &ConstraintSet) -> Option<bool> {
        // Only local-to-local comparisons are recorded in the bounds map.
        let Rhs::Local(rhs) = rhs else { return None };
        let l = self.canonical_field(lhs);
        let r = self.canonical_field(rhs);
        match op {
            BinOp::Lt => {
                if self.bound_lt_known(l, r, cs) {
                    return Some(true);
                }
                if self.bound_le_known(r, l, cs) {
                    return Some(false);
                }
                None
            }
            BinOp::Le => {
                if self.bound_le_known(l, r, cs) {
                    return Some(true);
                }
                if self.bound_lt_known(r, l, cs) {
                    return Some(false);
                }
                None
            }
            BinOp::Gt => {
                if self.bound_lt_known(r, l, cs) {
                    return Some(true);
                }
                if self.bound_le_known(l, r, cs) {
                    return Some(false);
                }
                None
            }
            BinOp::Ge => {
                if self.bound_le_known(r, l, cs) {
                    return Some(true);
                }
                if self.bound_lt_known(l, r, cs) {
                    return Some(false);
                }
                None
            }
            _ => None,
        }
    }

    /// Canonicalize a local to a stable key, following field projections and
    /// whole-place copies.
    fn canonical_field(&self, local: usize) -> usize {
        let mut cur = local;
        let mut seen = FxHashSet::default();
        loop {
            if !seen.insert(cur) {
                return cur;
            }
            if let Some(&field) = self.facts.field_projection_source.get(&cur) {
                return field;
            }
            // A loop-carried local may only be a copy on entry. Treating
            // that initial source as its permanent identity can make a
            // later exit comparison appear to compare a value to itself.
            let Some(&src) = self.unique_origin(cur).and_then(LocalOrigin::as_copy) else {
                return cur;
            };
            cur = src;
        }
    }

    fn resolve_simple_bool(&self, local: usize, cs: &ConstraintSet) -> Option<usize> {
        if let Some(&val) = cs.consts.get(&local)
            && val <= 1
        {
            return Some(val);
        }
        for info in &self.facts.block_info {
            if let Some(&val) = info.origin.get(&local).and_then(LocalOrigin::as_const)
                && val <= 1
            {
                return Some(val);
            }
            if let Some(LocalOrigin::Expr(Expr::Cmp { op, lhs, rhs })) =
                info.origin.get(&local).cloned()
                && matches!(op, BinOp::Eq | BinOp::Ne)
            {
                let is_eq = matches!(op, BinOp::Eq);
                if let Rhs::Const(rhs_val) = rhs {
                    if let Some(lhs_val) = self.resolve_local_value(lhs, cs) {
                        return Some(if is_eq {
                            if lhs_val == rhs_val { 1 } else { 0 }
                        } else {
                            if lhs_val != rhs_val { 1 } else { 0 }
                        });
                    }
                } else if let Rhs::Local(rhs_local) = rhs {
                    let lhs_val = self.resolve_local_value(lhs, cs);
                    let rhs_val = self.resolve_local_value(rhs_local, cs);
                    if let Some(lhs_val) = lhs_val {
                        if let Some(rhs_val) = rhs_val {
                            return Some(if is_eq {
                                if lhs_val == rhs_val { 1 } else { 0 }
                            } else {
                                if lhs_val != rhs_val { 1 } else { 0 }
                            });
                        }
                    } else if let Some(rhs_val) = rhs_val {
                        return Some(if is_eq {
                            if lhs == rhs_val { 1 } else { 0 }
                        } else {
                            if lhs != rhs_val { 1 } else { 0 }
                        });
                    }
                }
            }
        }
        None
    }

    fn resolve_bool_local(&self, local: usize, cs: &ConstraintSet) -> Option<usize> {
        let mut stack = vec![(local, false)];
        let mut seen = FxHashSet::default();
        while let Some((cur, negated)) = stack.pop() {
            let key = if negated { cur | (1 << 31) } else { cur };
            if !seen.insert(key) {
                continue;
            }
            if let Some(v) = self.resolve_simple_bool(cur, cs) {
                return Some(if negated { 1 - v } else { v });
            }
            for info in &self.facts.block_info {
                if let Some(&src) = info.origin.get(&cur).and_then(LocalOrigin::as_copy) {
                    stack.push((src, negated));
                }
                if let Some(LocalOrigin::Expr(Expr::Not { src })) = info.origin.get(&cur) {
                    stack.push((*src, !negated));
                }
                if let Some(LocalOrigin::Expr(Expr::And { lhs, rhs })) = info.origin.get(&cur) {
                    let a = self.resolve_simple_bool(*lhs, cs);
                    let b = self.resolve_simple_bool(*rhs, cs);
                    if let (Some(a), Some(b)) = (a, b) {
                        let r = if a == 1 && b == 1 { 1 } else { 0 };
                        return Some(if negated { 1 - r } else { r });
                    }
                }
            }
            if let Some(&src) = self.facts.cast_chains.get(&cur) {
                stack.push((src, negated));
            }
        }
        None
    }

    /// Check whether `cur → next` is a valid `SwitchInt` transition given
    /// current discriminant constraints. Returns `false` when the transition
    /// contradicts a known discriminant value. Also records newly learned
    /// constraints from the taken branch into `constraints`.
    fn check_switch_transition(&self, cur: usize, next: usize, cs: &mut ConstraintSet) -> bool {
        let Some(terminator) = self.cfg.terminator(cur) else {
            return true;
        };
        match &terminator.kind {
            TerminatorKind::SwitchInt { discr, targets } => {
                let discr_local = discr.place().map(|p| p.local.as_usize());
                let constraint_local = discr_local
                    .and_then(|l| self.facts.disc_info.source_of.get(&l).copied())
                    .or(discr_local);

                // Collect all possible successor blocks for this switch.
                let all_targets: FxHashSet<usize> = targets
                    .iter()
                    .map(|(_, bb)| bb.as_usize())
                    .chain(std::iter::once(targets.otherwise().as_usize()))
                    .collect();

                if !all_targets.contains(&next) {
                    return false;
                }

                let discr_ty = discr.ty(&self.cfg.body().local_decls, self.cfg.tcx);
                if matches!(
                    discr_ty.kind(),
                    TyKind::Int(rustc_middle::ty::IntTy::I128)
                        | TyKind::Uint(rustc_middle::ty::UintTy::U128)
                ) {
                    return true;
                }

                // Try to evaluate a concrete constant for the discriminant.
                let const_val = match discr {
                    Operand::Constant(c) => c
                        .const_
                        .eval(
                            self.cfg.tcx,
                            crate::compat::typing_env_post_analysis(self.cfg.tcx, self.cfg.def_id),
                            rustc_span::DUMMY_SP,
                        )
                        .ok()
                        .and_then(|value| value.try_to_scalar_int())
                        .and_then(|scalar| usize::try_from(scalar.to_bits(scalar.size())).ok()),
                    _ => None,
                };

                if let Some(val) = const_val {
                    // Discriminant is a literal constant — only one target is
                    // reachable.
                    let expected = resolve_switch_target(targets, val as u128);
                    if next != expected {
                        return false;
                    }
                    if let Some(local) = constraint_local {
                        cs.consts.insert(local, val);
                    }
                    return true;
                }

                if let Some(local) = constraint_local
                    && let Some(&known_val) = cs.consts.get(&local)
                {
                    let expected = resolve_switch_target(targets, known_val as u128);
                    if next != expected {
                        return false;
                    }
                    return true;
                }

                // A block path does not distinguish values sharing a target.
                // Keep the transition without learning a single discriminant or
                // Boolean guard; VM replay supplies the full disjunction.
                if targets
                    .all_targets()
                    .iter()
                    .filter(|bb| bb.as_usize() == next)
                    .count()
                    > 1
                {
                    return true;
                }

                // A `switchInt` on `ptr as usize` (lowered `!ptr.is_null()`): the
                // `0` arm is unreachable when the pointer is known non-null.
                if let Some(discr_local) = discr_local
                    && self.local_is_known_nonnull(cs, discr_local)
                    && targets.iter().any(|(v, _)| v == 0)
                {
                    let zero_target = resolve_switch_target(targets, 0);
                    if next == zero_target {
                        return false;
                    }
                    return true;
                }

                // If the discriminant is a comparison like `x > 0` / `x != 0`
                // and this transition takes the branch where the comparison
                // holds (`otherwise`), mark `x` as known-nonzero so a downstream
                // `x == 0` switch branch (e.g. `RawVec::allocate_in`'s
                // zero-capacity path) is pruned.
                if let Some(discr_local) = discr_local
                    && let Some(info) = self.facts.block_info.get(cur)
                    && let Some(LocalOrigin::Expr(Expr::Cmp { op, lhs, rhs })) =
                        info.origin.get(&discr_local).cloned()
                    && matches!(
                        (op, rhs),
                        (BinOp::Gt, Rhs::Const(0))
                            | (BinOp::Ge, Rhs::Const(1))
                            | (BinOp::Ne, Rhs::Const(0))
                    )
                    && next == targets.otherwise().as_usize()
                {
                    cs.consts.insert(lhs, usize::MAX);
                }

                // Try to infer the discriminant from a comparison source
                // (e.g. `_X = Ne(ptr, 0)`) when we know whether `ptr` is null.
                if let Some(discr_local) = discr_local
                    && let Some(info) = self.facts.block_info.get(cur)
                    && let Some(LocalOrigin::Expr(Expr::Cmp { op, lhs, rhs })) =
                        info.origin.get(&discr_local).cloned()
                    && matches!(op, BinOp::Ne | BinOp::Eq)
                {
                    let is_ne = matches!(op, BinOp::Ne);
                    let compares_zero = matches!(rhs, Rhs::Const(0));
                    let pointer_is_nonnull = compares_zero && self.local_is_known_nonnull(cs, lhs);
                    let pointer_is_null = compares_zero && self.local_is_known_null(cs, lhs);
                    if pointer_is_nonnull {
                        let expected_val = if is_ne { 1 } else { 0 };
                        let expected = resolve_switch_target(targets, expected_val);
                        let val = expected_val as usize;
                        cs.consts.insert(discr_local, val);
                        if let Some(local) = constraint_local {
                            cs.consts.insert(local, val);
                        }
                        if next != expected {
                            return false;
                        }
                        return true;
                    }
                    if pointer_is_null {
                        let expected_val = if is_ne { 0 } else { 1 };
                        let expected = resolve_switch_target(targets, expected_val);
                        let val = expected_val as usize;
                        cs.consts.insert(discr_local, val);
                        if let Some(local) = constraint_local {
                            cs.consts.insert(local, val);
                        }
                        if next != expected {
                            return false;
                        }
                        return true;
                    }

                    // General Eq/Ne integer comparison: resolve both operands
                    // and prune the infeasible branch when both are known.
                    let is_eq = matches!(op, BinOp::Eq);
                    let lhs_val = self.resolve_local_value(lhs, cs);
                    let rhs_val = match rhs {
                        Rhs::Const(v) => Some(v),
                        Rhs::Local(l) => self.resolve_local_value(l, cs),
                    };
                    if let (Some(lhs_val), Some(rhs_val)) = (lhs_val, rhs_val) {
                        let val = if is_eq {
                            if lhs_val == rhs_val { 1 } else { 0 }
                        } else {
                            if lhs_val != rhs_val { 1 } else { 0 }
                        };
                        let expected = resolve_switch_target(targets, val as u128);
                        if let Some(local) = constraint_local {
                            cs.consts.insert(local, val);
                        }
                        if next != expected {
                            return false;
                        }
                        return true;
                    }
                }

                // Try to resolve a boolean comparison with concrete-value
                // reasoning (handles Lt/Le/Gt/Ge with fully known operands).
                // Only filter when the discriminant resolves to a definite value
                // from a comparison with BOTH operands as known constants
                // (not derived via add increments, which may be imprecise across
                // SCC boundaries).
                if let Some(discr_local) = discr_local
                    && let Some(info) = self.facts.block_info.get(cur)
                    && let Some(LocalOrigin::Expr(Expr::Cmp { op, lhs, rhs })) =
                        info.origin.get(&discr_local).cloned()
                    && matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
                {
                    // Resolve LHS directly from constants (no increment chains)
                    let lhs_val = self.resolve_local_value_direct(lhs, cs);
                    let rhs_val = match rhs {
                        Rhs::Const(v) => Some(v),
                        Rhs::Local(l) => self.resolve_local_value_direct(l, cs),
                    };
                    if let (Some(lhs), Some(rhs)) = (lhs_val, rhs_val) {
                        let val = match op {
                            BinOp::Lt => {
                                if lhs < rhs {
                                    1
                                } else {
                                    0
                                }
                            }
                            BinOp::Le => {
                                if lhs <= rhs {
                                    1
                                } else {
                                    0
                                }
                            }
                            BinOp::Gt => {
                                if lhs > rhs {
                                    1
                                } else {
                                    0
                                }
                            }
                            BinOp::Ge => {
                                if lhs >= rhs {
                                    1
                                } else {
                                    0
                                }
                            }
                            _ => unreachable!(),
                        };
                        let expected = resolve_switch_target(targets, val as u128);
                        if let Some(local) = constraint_local {
                            cs.consts.insert(local, val);
                        }
                        if next != expected {
                            return false;
                        }
                        return true;
                    }
                }

                // Record and consult relational bounds (`lhs < rhs` /
                // `lhs <= rhs`) for order comparisons over symbolic operands.
                // An inlined `while i < bytes.len()` loop guard establishes
                // `i < bytes.len()` on the body branch, which later prunes an
                // infeasible `i >= bytes.len()` branch.
                if let Some(discr_local) = discr_local
                    && let Some(info) = self.facts.block_info.get(cur)
                    && let Some(LocalOrigin::Expr(Expr::Cmp { op, lhs, rhs })) =
                        info.origin.get(&discr_local).cloned()
                    && matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
                {
                    let taken_true = next == resolve_switch_target(targets, 1);
                    if let Rhs::Local(rhs_local) = rhs {
                        // Canonicalize to `a < b` (strict) / `a <= b` and record
                        // the branch actually taken (its negation on the false arm).
                        let (a, b, strict) = match op {
                            BinOp::Lt => (lhs, rhs_local, true),
                            BinOp::Le => (lhs, rhs_local, false),
                            BinOp::Gt => (rhs_local, lhs, true),
                            BinOp::Ge => (rhs_local, lhs, false),
                            _ => unreachable!(),
                        };
                        if taken_true {
                            Self::record_bound(
                                cs,
                                self.canonical_field(a),
                                self.canonical_field(b),
                                strict,
                            );
                        } else {
                            Self::record_bound(
                                cs,
                                self.canonical_field(b),
                                self.canonical_field(a),
                                !strict,
                            );
                        }
                    }
                    if let Some(holds) = self.relation_status(op, lhs, rhs, cs) {
                        let expected = resolve_switch_target(targets, holds as u128);
                        if let Some(local) = constraint_local {
                            cs.consts.insert(local, holds as usize);
                        }
                        if next != expected {
                            return false;
                        }
                        return true;
                    }
                }

                // No prior constraint — conservatively allow any valid target
                // and record the newly learned constraint from the taken branch.
                if next == targets.otherwise().as_usize()
                    && let Some(local) = constraint_local
                    && let Some(num_variants) = self.get_variant_count(local)
                {
                    let all_covered =
                        (0..num_variants).all(|v| targets.iter().any(|(tv, _)| tv == v as u128));
                    if all_covered {
                        return false;
                    }
                }

                self.learn_constraint_with_backprop(cur, constraint_local, targets, next, cs);

                true
            }
            _ => true,
        }
    }

    /// After learning a constraint for a discriminant local, propagate the
    /// constraint backward through the copy chain so that source locals also
    /// receive the value. This prevents losing track of the constraint when
    /// the destination temporary is reassigned on loop back-edges.
    fn learn_constraint_with_backprop(
        &self,
        cur: usize,
        constraint_local: Option<usize>,
        targets: &SwitchTargets,
        next: usize,
        cs: &mut ConstraintSet,
    ) {
        let Some(local) = constraint_local else {
            return;
        };
        let Some((val, _)) = targets.iter().find(|(_, bb)| bb.as_usize() == next) else {
            if let Some(inferred) = self.infer_otherwise_value(targets, local) {
                cs.consts.insert(local, inferred);
                self.backprop_constraint(cur, local, inferred, cs);
            }
            return;
        };
        let val = val as usize;
        cs.consts.insert(local, val);
        self.backprop_constraint(cur, local, val, cs);
    }

    fn backprop_constraint(&self, cur: usize, local: usize, val: usize, cs: &mut ConstraintSet) {
        let Some(info) = self.facts.block_info.get(cur) else {
            return;
        };
        let mut current = local;
        while let Some(&src) = info.origin.get(&current).and_then(LocalOrigin::as_copy) {
            if current == src {
                break;
            }
            cs.consts.insert(src, val);
            current = src;
        }
    }

    /// Only use a global origin when the MIR local has a single definition.
    fn unique_origin(&self, local: usize) -> Option<&LocalOrigin> {
        let block = (*self.facts.unique_defs.get(local)?)?;
        self.facts.block_info[block].origin.get(&local)
    }

    /// Recursively resolve a local's value through constraint copies,
    /// cast chains, field projections, and aggregate sources (global maps).
    /// Like `resolve_local_value` but does NOT follow increment chains.
    /// Used in conservative path filtering where we need high confidence.
    fn resolve_local_value_direct(&self, local: usize, cs: &ConstraintSet) -> Option<usize> {
        let mut stack = vec![local];
        let mut seen = FxHashSet::default();
        while let Some(cur) = stack.pop() {
            if !seen.insert(cur) {
                continue;
            }
            if let Some(&val) = cs.consts.get(&cur)
                && val != usize::MAX
            {
                return Some(val);
            }
            let Some(origin) = self.unique_origin(cur) else {
                continue;
            };
            if let Some(&src) = origin.as_copy() {
                stack.push(src);
            }
            if let Some(&val) = origin.as_const() {
                return Some(val);
            }
            if let Some(&cast_src) = self.facts.cast_chains.get(&cur) {
                stack.push(cast_src);
            }
        }
        None
    }

    fn resolve_local_value(&self, local: usize, cs: &ConstraintSet) -> Option<usize> {
        let mut stack = vec![(local, 0isize)];
        let mut seen = FxHashSet::default();
        while let Some((cur, offset)) = stack.pop() {
            if !seen.insert(cur) {
                continue;
            }
            if let Some(&val) = cs.consts.get(&cur) {
                if val == usize::MAX {
                    // Sentinel for known-nonnull; not a concrete integer value.
                } else if offset >= 0 {
                    return Some(val + offset as usize);
                } else {
                    return val.checked_sub((-offset) as usize);
                }
            }
            let Some(origin) = self.unique_origin(cur) else {
                continue;
            };
            if let Some(&src) = origin.as_copy() {
                stack.push((src, offset));
            }
            if let Some(&val) = origin.as_const() {
                if offset >= 0 {
                    return Some(val + offset as usize);
                } else {
                    return val.checked_sub((-offset) as usize);
                }
            }
            if let LocalOrigin::Expr(Expr::Add {
                lhs,
                rhs: Rhs::Const(incr_amt),
            }) = origin
            {
                stack.push((*lhs, offset + *incr_amt as isize));
            }
            if let LocalOrigin::Expr(Expr::Rem {
                src: rem_src,
                divisor: rem_div,
            }) = origin
                && let Some(src_val) = self.resolve_local_value(*rem_src, cs)
            {
                let rem = src_val % *rem_div;
                let result = if offset >= 0 {
                    Some(rem + offset as usize)
                } else {
                    rem.checked_sub((-offset) as usize)
                };
                if let Some(v) = result {
                    return Some(v);
                }
            }
            // Follow global cast chains.
            if let Some(&cast_src) = self.facts.cast_chains.get(&cur) {
                stack.push((cast_src, offset));
            }
            // Follow field projection -> aggregate source.
            if let Some(field) = self.facts.field_projection_source.get(&cur)
                && let Some(&source) = self.facts.aggregate_field_sources.get(field)
            {
                stack.push((source, offset));
            }
        }
        None
    }

    /// For the "otherwise" branch of a `SwitchInt`, try to infer the single
    /// concrete value that the discriminant must have (because all other
    /// possible values are covered by explicit targets).
    fn infer_otherwise_value(&self, targets: &SwitchTargets, discr_local: usize) -> Option<usize> {
        let body = self.cfg.body();
        let mut discr_ty = body.local_decls[Local::from_usize(discr_local)].ty;
        while let TyKind::Ref(_, inner, _) | TyKind::RawPtr(inner, _) = discr_ty.kind_ref() {
            discr_ty = *inner;
        }

        let possible_values: Vec<usize> = match discr_ty.kind() {
            TyKind::Bool => vec![0, 1],
            TyKind::Adt(adt_def, _) if adt_def.is_enum() => (0..adt_def.variants().len()).collect(),
            _ => return None,
        };

        let explicit_values: FxHashSet<usize> = targets.iter().map(|(v, _)| v as usize).collect();
        let remaining: Vec<usize> = possible_values
            .into_iter()
            .filter(|v| !explicit_values.contains(v))
            .collect();

        if remaining.len() == 1 {
            Some(remaining[0])
        } else {
            None
        }
    }

    /// Check whether `next` is an unwind target reachable from `cur` via a
    /// call or drop terminator (may not be recorded as a normal CFG successor).
    fn is_unwind_target(&self, cur: usize, next: usize) -> bool {
        let Some(terminator) = self.cfg.terminator(cur) else {
            return false;
        };

        let unwind = match &terminator.kind {
            TerminatorKind::Call { unwind, .. }
            | TerminatorKind::Drop { unwind, .. }
            | TerminatorKind::Assert { unwind, .. } => unwind,
            _ => return false,
        };

        if let UnwindAction::Cleanup(target) = unwind {
            return target.as_usize() == next;
        }
        false
    }

    /// Return true if `local` is known to be a non-null pointer.
    fn local_is_known_nonnull(&self, cs: &ConstraintSet, local: usize) -> bool {
        let mut stack = vec![local];
        let mut seen = FxHashSet::default();
        while let Some(cur) = stack.pop() {
            if !seen.insert(cur) {
                continue;
            }
            if let Some(&val) = cs.consts.get(&cur)
                && val > 0
            {
                return true;
            }
            for info in &self.facts.block_info {
                if let Some(&src) = info.origin.get(&cur).and_then(LocalOrigin::as_copy) {
                    stack.push(src);
                }
            }
            if let Some(&cast_src) = self.facts.cast_chains.get(&cur) {
                stack.push(cast_src);
            }
        }
        false
    }

    /// Return true if `local` is known to be a null pointer.
    fn local_is_known_null(&self, cs: &ConstraintSet, local: usize) -> bool {
        let mut stack = vec![local];
        let mut seen = FxHashSet::default();
        while let Some(cur) = stack.pop() {
            if !seen.insert(cur) {
                continue;
            }
            if let Some(&val) = cs.consts.get(&cur)
                && val == 0
            {
                return true;
            }
            for info in &self.facts.block_info {
                if let Some(&src) = info.origin.get(&cur).and_then(LocalOrigin::as_copy) {
                    stack.push(src);
                }
            }
            if let Some(&cast_src) = self.facts.cast_chains.get(&cur) {
                stack.push(cast_src);
            }
        }
        false
    }

    /// Populate the `child_sccs` field for a given SCC entry block, then
    /// recurse into those child SCCs. Called eagerly from `find_scc()` so
    /// that enumeration can be purely read-only on the graph.
    fn populate_child_sccs(&mut self, enter: usize) {
        let nodes: Vec<usize> = self.cfg.block(enter).scc.nodes.iter().cloned().collect();
        let mut child_enters = Vec::new();
        let mut seen = FxHashSet::default();

        for node in nodes {
            if let Some(block) = self.cfg.blocks.get(node) {
                let node_enter = block.scc.enter;
                let non_trivial = !block.scc.nodes.is_empty();
                if node_enter != enter && non_trivial && seen.insert(node_enter) {
                    child_enters.push(node_enter);
                }
            }
        }

        self.cfg.block_mut(enter).scc.child_sccs = child_enters;

        let child_count = self.cfg.block(enter).scc.child_sccs.len();
        for i in 0..child_count {
            let child_enter = self.cfg.block(enter).scc.child_sccs[i];
            self.populate_child_sccs(child_enter);
        }
    }

    fn populate_all_child_sccs(&mut self) {
        let mut visited = FxHashSet::default();
        let block_count = self.cfg.blocks.len();
        for i in 0..block_count {
            let scc = &self.cfg.block(i).scc;
            let enter = scc.enter;
            if scc.nodes.is_empty() || !visited.insert(enter) {
                continue;
            }
            self.populate_child_sccs(enter);
        }
    }
}

/// Order reverse paths by their shape before their depth. A repeated body
/// followed by a different final iteration can expose delayed effects even
/// when all combinations of the earlier branches would exhaust the budget.
#[derive(PartialEq, Eq)]
struct LoopSuffix {
    varied_prefix: bool,
    backedges: usize,
    branches: usize,
    repeat: usize,
    reversed: Vec<usize>,
}

impl Ord for LoopSuffix {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.priority().cmp(&other.priority())
    }
}

impl PartialOrd for LoopSuffix {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl LoopSuffix {
    fn priority(&self) -> (bool, usize, usize, usize, usize, &[usize]) {
        (
            self.varied_prefix,
            self.backedges,
            self.branches,
            self.reversed.len(),
            self.repeat,
            &self.reversed,
        )
    }

    fn exit(bb: usize) -> Self {
        Self {
            varied_prefix: false,
            repeat: 0,
            backedges: 0,
            branches: 0,
            reversed: vec![bb],
        }
    }

    fn prepend(&self, from: usize, header: usize, branch: bool) -> Self {
        let backedges = self.backedges + usize::from(self.reversed.last() == Some(&header));
        let mut repeat = self.repeat;
        let mut varied_prefix = self.varied_prefix;
        if from == header && backedges > 0 {
            // Exclude the partial iteration between the last header and exit.
            let mut cycles = self.reversed.rsplit(|&bb| bb == header).take(backedges);
            let first = cycles.next().unwrap();
            let mut matches = 0;
            for (index, cycle) in cycles.enumerate() {
                matches += usize::from(cycle == first);
                varied_prefix |= index + 2 < backedges && cycle != first;
            }
            repeat = repeat.max(matches);
        }
        let mut reversed = Vec::with_capacity(self.reversed.len() + 1);
        reversed.extend_from_slice(&self.reversed);
        reversed.push(from);
        Self {
            varied_prefix,
            repeat,
            backedges,
            branches: self.branches + usize::from(branch),
            reversed,
        }
    }
}

#[test]
fn reverse_loop_search_counts_complete_cycles_only() {
    // The exit prefix [0, 1] must not count as another [0, 1, 0] cycle.
    let suffix = LoopSuffix::exit(1).prepend(0, 0, false);
    let cycle = |path: &LoopSuffix, block| path.prepend(block, 0, false).prepend(0, 0, false);
    let first = cycle(&suffix, 1);
    assert_eq!(first.repeat, 0);
    let second = cycle(&first, 2);
    assert_eq!(second.repeat, 0);
    let alternating = cycle(&second, 1);
    assert_eq!(alternating.repeat, 1);
    assert!(alternating.varied_prefix);
    let delayed = cycle(&second, 2);
    assert_eq!(delayed.repeat, 1);
    assert!(!delayed.varied_prefix);
    assert!(delayed < alternating);
}

struct CheckedSegment {
    path: SccPath,
    repeat: usize,
    exit_state: ConstraintSet,
}

#[derive(Default)]
struct LoopSearch {
    entry: ConstraintSet,
    segments: Vec<CheckedSegment>,
    truncated: bool,
    bounded: bool,
}

/// Owned by a single caller CFG. Summary graphs and searches with exact
/// bounds bypass this cache. A different input state needs its own replay.
pub(crate) struct LoopSearchCache {
    max_repeat: usize,
    searches: FxHashMap<(usize, usize, usize), Vec<Rc<LoopSearch>>>,
    size: usize,
}

impl LoopSearchCache {
    pub(crate) fn new(max_repeat: usize) -> Self {
        Self {
            max_repeat,
            searches: FxHashMap::default(),
            size: 0,
        }
    }

    pub(crate) fn clear(&mut self) {
        self.searches.clear();
        self.size = 0;
    }

    fn get(&self, key: (usize, usize, usize), entry: &ConstraintSet) -> Option<Rc<LoopSearch>> {
        self.searches
            .get(&key)?
            .iter()
            .find(|search| &search.entry == entry)
            .cloned()
    }

    fn insert(&mut self, key: (usize, usize, usize), search: Rc<LoopSearch>) {
        let size = search.segments.len().max(1);
        if size > SCC_PATH_CACHE_LIMIT {
            return;
        }
        if self.size + size > SCC_PATH_CACHE_LIMIT {
            self.clear();
        }
        self.size += size;
        self.searches.entry(key).or_default().push(search);
    }
}

#[test]
fn loop_search_reuse_requires_matching_input_and_budget() {
    let mut cache = LoopSearchCache::new(3);
    let mut entry = ConstraintSet::default();
    entry.consts.insert(1, 0);
    let search = Rc::new(LoopSearch {
        entry: entry.clone(),
        bounded: true,
        truncated: true,
        ..LoopSearch::default()
    });
    let key = (10, 2, 128);
    cache.insert(key, Rc::clone(&search));
    assert!(Rc::ptr_eq(&cache.get(key, &entry).unwrap(), &search));
    for different in [(11, 2, 128), (10, 3, 128), (10, 2, 64)] {
        assert!(cache.get(different, &entry).is_none());
    }
    entry.consts.insert(1, 1);
    assert!(cache.get(key, &entry).is_none());
    entry.consts.insert(1, 0);
    entry.bounds.insert(1, vec![(2, true)]);
    assert!(cache.get(key, &entry).is_none());
    cache.clear();
    assert!(cache.get(key, &search.entry).is_none());
}

/// Builds a [`PathTree`] by depth-first path enumeration.
/// A selected checkpoint may terminate a path before the CFG exit.
///
/// The enumerator holds a `&PathGraph` (which must have `find_scc()` called
/// beforehand). It caches bounded child paths by SCC entry and repeat
/// count, then replays them against each incoming path's constraints.
/// Targeted searches can instead unroll branching loops from their exits.
///
/// Enumeration filters single-function paths with
/// `PathGraph::check_transition`. The symbolic VM checks feasibility after
/// verification composes paths across calls.
pub struct PathEnumerator<'g, 'tcx> {
    graph: &'g PathGraph<'tcx>,
    /// Leave feasibility to symbolic replay when enumerating a loop summary CFG.
    defer_feasibility_checks: bool,
    path_limit: usize,
    loop_searches: Option<&'g mut LoopSearchCache>,
    path_count: usize,
    time_budget: Option<TargetTimeBudget>,
    scc_paths: FxHashMap<(usize, usize), (Rc<Vec<SccPath>>, bool)>,
    exact_ranges: FxHashMap<usize, ExactRange>,
    backedge_bounds: FxHashMap<usize, usize>,
    loop_bounded: bool,
    bounded_headers: FxHashSet<usize>,
    coverage_targets: FxHashSet<usize>,
    /// Destination of a targeted search. Whole-CFG enumeration has no destination.
    terminal_target: Option<usize>,
    /// Only follow edges leading to the requested acyclic prefix endpoint.
    prefix_edges: Option<FxHashSet<(usize, usize)>>,
    covered_prefixes: FxHashSet<Vec<usize>>,
    stop_on_truncation: bool,
}

impl<'g, 'tcx> PathEnumerator<'g, 'tcx> {
    pub fn new(graph: &'g PathGraph<'tcx>, defer_feasibility_checks: bool) -> Self {
        PathEnumerator {
            graph,
            defer_feasibility_checks,
            path_limit: crate::limit::PATH_LIMIT,
            loop_searches: None,
            path_count: 0,
            time_budget: None,
            scc_paths: FxHashMap::default(),
            exact_ranges: FxHashMap::default(),
            backedge_bounds: FxHashMap::default(),
            loop_bounded: false,
            bounded_headers: FxHashSet::default(),
            coverage_targets: FxHashSet::default(),
            terminal_target: None,
            prefix_edges: None,
            covered_prefixes: FxHashSet::default(),
            stop_on_truncation: false,
        }
    }

    fn check_transition(&self, cur: usize, next: usize, cs: &mut ConstraintSet) -> bool {
        let block_count = self.graph.cfg.blocks.len();
        cur < block_count
            && next < block_count
            && (self.defer_feasibility_checks || self.graph.check_transition(cur, next, cs))
    }

    pub(crate) fn with_loop_searches(mut self, cache: &'g mut LoopSearchCache) -> Self {
        self.loop_searches = Some(cache);
        self
    }

    pub fn with_path_limit(mut self, limit: usize) -> Self {
        self.path_limit = limit;
        self
    }

    pub(crate) fn with_time_budget(mut self, time_budget: Option<TargetTimeBudget>) -> Self {
        self.time_budget = time_budget;
        self
    }

    pub(crate) fn with_exact_ranges(
        mut self,
        ranges: impl IntoIterator<Item = (usize, ExactRange)>,
    ) -> Self {
        self.exact_ranges.extend(ranges);
        self
    }

    pub(crate) fn with_backedge_bounds(
        mut self,
        bounds: impl IntoIterator<Item = (usize, usize)>,
    ) -> Self {
        self.backedge_bounds.extend(bounds);
        self
    }

    pub fn with_coverage_targets(mut self, targets: impl IntoIterator<Item = usize>) -> Self {
        self.coverage_targets.extend(targets);
        self
    }

    pub(crate) fn stop_on_truncation(mut self) -> Self {
        self.stop_on_truncation = true;
        self
    }

    fn reset_coverage(&mut self) {
        self.path_count = 0;
        self.covered_prefixes.clear();
    }

    fn coverage_limit_reached(&self, tree: &PathTree) -> bool {
        if (self.stop_on_truncation && tree.is_truncated())
            || self.time_budget.is_some_and(TargetTimeBudget::expired)
        {
            return true;
        }
        let limit = self.path_limit;
        if self.coverage_targets.is_empty() {
            self.path_count >= limit
        } else {
            self.covered_prefixes.len() >= limit.saturating_mul(self.coverage_targets.len())
                || self.path_count >= limit.saturating_mul(crate::limit::COVERAGE_PATH_MULTIPLIER)
        }
    }

    fn record_path(&mut self, tree: &mut PathTree, path: &[usize]) {
        // Charge bypasses to the traversal budget without returning them as
        // witnesses. Prefix proofs also need rejected edges for symbolic replay.
        if self.prefix_edges.is_none()
            && self
                .terminal_target
                .is_some_and(|target| !path.contains(&target))
        {
            self.path_count += 1;
            return;
        }
        if tree.insert(path) {
            self.path_count += 1;
            for (index, block) in path.iter().enumerate() {
                if self.coverage_targets.contains(block) {
                    self.covered_prefixes.insert(path[..=index].to_vec());
                }
            }
        }
    }

    /// Enumerate paths, optionally filtering infeasible transitions.
    ///
    /// SCC regions are flattened into a bounded set of finite paths.
    pub fn enumerate_paths(&mut self) -> PathTree {
        self.enumerate_paths_repeat(0)
    }

    /// Search from the function entry to a block with the default repeat bound.
    /// When a bound cuts exploration short the tree retains its coverage flags.
    pub fn search_paths(&mut self, target: usize) -> PathTree {
        self.search_paths_from(0, target, 0, |_| false)
    }

    /// Search from a selected entry with the caller's loop policy. Keep the
    /// destination local to this search, including its coverage accounting.
    pub(crate) fn search_paths_from(
        &mut self,
        start: usize,
        target: usize,
        postfix_repeat: usize,
        unreachable: impl FnMut(usize) -> bool,
    ) -> PathTree {
        if target >= self.graph.cfg.blocks.len() {
            return PathTree::new();
        }
        self.terminal_target = Some(target);
        let tree = self.enumerate_paths_from(start, postfix_repeat, unreachable);
        self.terminal_target = None;
        tree
    }

    /// Cover entry-to-target paths without exploring bypasses.
    /// A loop on the way to the target would require reasoning about later visits.
    /// A prefix ending before the target includes the first transition rejected
    /// by the local path filter. The caller must prove that prefix infeasible.
    pub(crate) fn enumerate_acyclic_prefixes(
        mut self,
        target: BasicBlock,
        impossible: &FxHashSet<(usize, usize)>,
    ) -> Option<Vec<Vec<usize>>> {
        let predecessors = self.graph.cfg.body().basic_blocks.predecessors();
        let mut edges = FxHashSet::default();
        let mut reaches = vec![false; self.graph.cfg.blocks.len()];
        reaches[target.as_usize()] = true;
        let mut pending = vec![target];
        while let Some(bb) = pending.pop() {
            let to = bb.as_usize();
            if self.time_budget.is_some_and(TargetTimeBudget::expired)
                || !self.graph.cfg_block(to).scc.is_trivial()
            {
                return None;
            }
            for &pred in &predecessors[bb] {
                let from = pred.as_usize();
                if impossible.contains(&(from, to)) {
                    continue;
                }
                // Check raw MIR so that a missing CFG edge cannot silently
                // remove a possible incoming state from the proof.
                if pred == bb || !self.graph.cfg_block(from).next.contains(&to) {
                    return None;
                }
                edges.insert((from, to));
                if !reaches[from] {
                    reaches[from] = true;
                    pending.push(pred);
                }
            }
        }
        if !reaches[0] {
            return None;
        }

        self.prefix_edges = Some(edges);
        let tree = self.search_paths(target.as_usize());
        if tree.is_empty() || tree.is_truncated() || tree.is_loop_bounded() {
            return None;
        }
        Some(tree.to_vecs())
    }

    fn consider_short_route(&mut self, tree: &mut PathTree, path: &[usize]) {
        if self
            .replay_segment(path, &ConstraintSet::default())
            .is_some()
        {
            self.record_path(tree, path);
        }
    }

    /// When DFS exhausts the budget in one branch, reserve space for a
    /// shortest route and single deviations from it. Keep the truncation
    /// flag: these witnesses cannot establish exhaustive coverage.
    fn prioritize_short_routes(&mut self, start: usize, target: usize, tree: &mut PathTree) {
        let blocks = &self.graph.cfg.blocks;
        if start == target || blocks.iter().any(|b| !b.scc.is_trivial()) {
            return;
        }
        let Some(routes) = self.graph.cfg.shortest_paths_to(target, || {
            self.time_budget.is_some_and(TargetTimeBudget::expired)
        }) else {
            return;
        };
        let Some(route) = routes.path_from(start) else {
            return;
        };
        let shortest: Vec<_> = route.take(WHOLE_CFG_PATH_DEPTH_LIMIT + 1).collect();
        if shortest.last() != Some(&target) {
            return;
        }

        let original = std::mem::take(tree);
        self.reset_coverage();
        self.consider_short_route(tree, &shortest);
        let mut alternative = Vec::new();
        'branches: for (index, edge) in shortest.windows(2).enumerate() {
            for &next in &blocks[edge[0]].next {
                if self.coverage_limit_reached(tree) {
                    break 'branches;
                }
                if next == edge[1] {
                    continue;
                }
                let Some(suffix) = routes.path_from(next) else {
                    continue;
                };
                alternative.clear();
                alternative.extend_from_slice(&shortest[..=index]);
                alternative.extend(suffix.take(WHOLE_CFG_PATH_DEPTH_LIMIT - index));
                if alternative.last() == Some(&target) {
                    self.consider_short_route(tree, &alternative);
                }
            }
        }
        for path in original.iter() {
            if self.coverage_limit_reached(tree) {
                break;
            }
            self.record_path(tree, &path);
        }
        tree.mark_truncated();
    }

    /// Enumerate paths allowing each SCC postfix segment to repeat
    /// up to `postfix_repeat` additional times. `postfix_repeat = 0` gives
    /// the same result as `enumerate_paths`.
    ///
    /// Enumeration uses the configured path limit to bound the result and
    /// marks the tree truncated when that bound is reached.
    pub fn enumerate_paths_repeat(&mut self, postfix_repeat: usize) -> PathTree {
        self.enumerate_paths_from(0, postfix_repeat, |_| false)
    }

    pub(crate) fn enumerate_paths_from(
        &mut self,
        start: usize,
        postfix_repeat: usize,
        mut unreachable: impl FnMut(usize) -> bool,
    ) -> PathTree {
        let mut tree = PathTree::new();
        self.reset_coverage();
        self.loop_bounded = false;
        self.bounded_headers.clear();

        if start >= self.graph.cfg.blocks.len() {
            return tree;
        }

        self.collect_whole_cfg_paths(
            start,
            &mut vec![start],
            &mut tree,
            0,
            postfix_repeat,
            &ConstraintSet::default(),
        );
        if tree.is_truncated()
            && self.path_limit > 1
            && self.path_count >= self.path_limit
            && self.prefix_edges.is_none()
            && !self.defer_feasibility_checks
            && let Some(target) = self.terminal_target
        {
            self.prioritize_short_routes(start, target, &mut tree);
        }
        if self.time_budget.is_some_and(TargetTimeBudget::expired) {
            tree.mark_truncated();
        }
        if self
            .bounded_headers
            .iter()
            .any(|&header| !unreachable(header))
        {
            tree.mark_loop_bounded();
        }

        tree
    }

    /// Enumerate bounded paths through `scc` starting at `start`,
    /// allowing each postfix segment to repeat up to `postfix_repeat`
    /// additional times.
    ///
    /// Results are cached per `(def_id, scc_enter, postfix_repeat)`.
    pub fn find_scc_paths_repeat(
        &mut self,
        start: usize,
        scc: &SccInfo,
        postfix_repeat: usize,
    ) -> Rc<Vec<SccPath>> {
        let cache_key = (scc.enter, postfix_repeat);
        if let Some((cached, loop_bounded)) = self.scc_paths.get(&cache_key) {
            self.loop_bounded |= *loop_bounded;
            return cached.clone();
        }

        let mut out = Vec::new();
        let mut seen: FxHashSet<Vec<usize>> = FxHashSet::default();
        let mut path = vec![start];
        let previous_loop_bound = std::mem::take(&mut self.loop_bounded);
        // Visit short nested witnesses before deeper combinations of the
        // first child path exhaust the SCC budget. Both passes share the
        // same deduplication set and the same overall path ceiling.
        let nested = !scc.child_sccs.is_empty() && scc.exits.iter().any(|e| e.exit == start);
        for first_iteration in [true, false] {
            if first_iteration && !nested {
                continue;
            }
            self.dfs_scc_tree(
                scc,
                start,
                &mut path,
                &mut FxHashMap::default(),
                &ConstraintSet::default(),
                postfix_repeat,
                first_iteration,
                &mut out,
                &mut seen,
                0,
            );
        }
        out.sort_by_key(|path| path.blocks.len());

        if self.scc_paths.len() >= SCC_PATH_CACHE_LIMIT {
            self.scc_paths.clear();
        }
        let out = Rc::new(out);
        self.scc_paths
            .insert(cache_key, (out.clone(), self.loop_bounded));
        self.loop_bounded |= previous_loop_bound;

        out
    }

    /// Recursive DFS through one level of the SCC tree.
    ///
    /// Enumerates structurally possible paths through the SCC to exit points.
    /// The repetition check counts loop-body segments by block-id sequence.
    ///
    /// When `postfix_repeat > 0`, allows the same postfix segment to repeat
    /// up to `postfix_repeat` additional times beyond the first occurrence.
    ///
    /// Child SCC paths are pre-enumerated via `find_scc_paths_repeat` and treated as
    /// atomic building blocks (no recursive descent into child SCC internals).
    #[allow(clippy::too_many_arguments)]
    fn dfs_scc_tree(
        &mut self,
        scc: &SccInfo,
        cur: usize,
        path: &mut Vec<usize>,
        segment_counts: &mut FxHashMap<Vec<usize>, usize>,
        constraints: &ConstraintSet,
        postfix_repeat: usize,
        first_iteration: bool,
        out: &mut Vec<SccPath>,
        seen_paths: &mut FxHashSet<Vec<usize>>,
        depth: usize,
    ) {
        let exact = self.exact_ranges.get(&scc.enter).copied();
        let backedge_bound = self.backedge_bounds.get(&scc.enter).copied();
        // Count returns to the header. At the last allowed visit, still explore
        // exits and checkpoint prefixes before the next backedge.
        if let Some(max_backedges) = backedge_bound
            && cur == scc.enter
            && path.iter().filter(|&&block| block == scc.enter).count() - 1 > max_backedges
        {
            return;
        }
        if depth > SCC_MAX_DEPTH
            || self.time_budget.is_some_and(TargetTimeBudget::expired)
            || out.len() >= SCC_MAX_SEEN_PATHS
            || path.len() > SCC_MAX_PATH_LEN
        {
            // Ordinary depth and path ceilings still apply to proved bounds.
            self.loop_bounded |= exact.is_some() || backedge_bound.is_some();
            return;
        }
        if cur != scc.enter && !scc.nodes.contains(&cur) {
            return;
        }

        if exact.is_none()
            && backedge_bound.is_none()
            && cur == scc.enter
            && path.len() > 1
            && !check_postfix_segment(path, scc.enter, segment_counts, postfix_repeat)
        {
            let record_exit = (postfix_repeat > 0 || segment_counts.len() > 1)
                && scc.exits.iter().any(|e| e.exit == cur);
            if record_exit {
                self.record_unique_path(path, scc, out, seen_paths);
            }
            if !self.loop_bounded {
                self.loop_bounded = self.graph.cfg_block(cur).next.iter().any(|&next| {
                    (!record_exit || next == scc.enter || scc.nodes.contains(&next))
                        && self.check_transition(cur, next, &mut constraints.clone())
                });
            }
            return;
        }

        if scc.exits.iter().any(|e| e.exit == cur) {
            self.record_unique_path(path, scc, out, seen_paths);
        }

        if first_iteration && cur == scc.enter && path.len() > 1 {
            return;
        }

        let is_child = scc.child_sccs.contains(&cur);

        if is_child {
            // Equal known constants do not imply equal prefixes: a symbolic
            // outer cursor may have advanced. Reuse the child paths, but
            // let the parent's segment budget bound repeated visits.
            let child_scc = self.graph.cfg_block(cur).scc.clone();
            let child_paths = self.find_scc_paths_repeat(cur, &child_scc, postfix_repeat);

            for child_path in child_paths.iter() {
                if self.time_budget.is_some_and(TargetTimeBudget::expired) {
                    break;
                }
                let orig_len = path.len();
                let mut child_constraints = constraints.clone();
                let mut reachable = true;
                for pair in child_path.blocks.windows(2) {
                    if !self.check_transition(pair[0], pair[1], &mut child_constraints) {
                        reachable = false;
                        break;
                    }
                }
                if !reachable {
                    continue;
                }
                if child_path.blocks.len() > 1 {
                    path.extend(&child_path.blocks[1..]);
                }

                for &next in &child_path.exit_successors {
                    let mut branch_counts = segment_counts.clone();
                    // A labeled break can leave both loops. End the parent
                    // segment at the exit source so its caller follows the edge.
                    if next != scc.enter && !scc.nodes.contains(&next) {
                        self.record_unique_path(path, scc, out, seen_paths);
                        continue;
                    }
                    let mut next_constraints = child_constraints.clone();
                    if !self.check_transition(*path.last().unwrap(), next, &mut next_constraints) {
                        continue;
                    }
                    path.push(next);
                    self.dfs_scc_tree(
                        scc,
                        next,
                        path,
                        &mut branch_counts,
                        &next_constraints,
                        postfix_repeat,
                        first_iteration,
                        out,
                        seen_paths,
                        depth + 1,
                    );
                    path.pop();
                }
                path.truncate(orig_len);
            }
            return;
        }

        let successors: Vec<usize> = self.graph.cfg.block(cur).next.iter().copied().collect();
        let saved_counts = segment_counts.clone();
        for next in successors {
            if self.time_budget.is_some_and(TargetTimeBudget::expired) {
                break;
            }
            if !self.exact_range_edge(path, scc.enter, cur, next) {
                continue;
            }
            if next != scc.enter && !scc.nodes.contains(&next) {
                self.record_unique_path(path, scc, out, seen_paths);
                continue;
            }
            let mut next_constraints = constraints.clone();
            if !self.check_transition(cur, next, &mut next_constraints) {
                continue;
            }
            let mut branch_counts = saved_counts.clone();
            path.push(next);
            self.dfs_scc_tree(
                scc,
                next,
                path,
                &mut branch_counts,
                &next_constraints,
                postfix_repeat,
                first_iteration,
                out,
                seen_paths,
                depth + 1,
            );
            path.pop();
        }
    }

    fn exact_range_edge(&self, path: &[usize], header: usize, from: usize, to: usize) -> bool {
        let Some(range) = self
            .exact_ranges
            .get(&header)
            .filter(|range| range.dispatch == from)
        else {
            return true;
        };
        let visits = path.iter().filter(|&&block| block == header).count();
        to == if visits <= range.iterations {
            range.some
        } else {
            range.none
        }
    }

    fn search_loop_paths(
        &mut self,
        scc: &SccInfo,
        postfix_repeat: usize,
        cs: &ConstraintSet,
    ) -> Option<Rc<LoopSearch>> {
        let target = self.terminal_target?;
        let header = scc.enter;
        let inside = |bb| bb == header || scc.nodes.contains(&bb);
        if self.defer_feasibility_checks
            || self.prefix_edges.is_some()
            || !scc.child_sccs.is_empty()
            || self.exact_ranges.contains_key(&header)
            || self.backedge_bounds.contains_key(&header)
            || inside(target)
        {
            return None;
        }
        let remaining = if self.coverage_targets.len() == 1 {
            self.path_limit.saturating_sub(self.covered_prefixes.len())
        } else {
            self.path_limit
        };
        let key = (target, header, remaining);
        let mut max_repeat = postfix_repeat;
        if let Some(cache) = self.loop_searches.as_deref() {
            max_repeat = cache.max_repeat;
            debug_assert!(postfix_repeat <= max_repeat);
            if let Some(search) = cache.get(key, cs) {
                return Some(search);
            }
        }
        if !scc
            .nodes
            .iter()
            .chain(std::iter::once(&header))
            .any(|&from| {
                self.graph
                    .cfg_block(from)
                    .next
                    .iter()
                    .filter(|&&to| inside(to))
                    .nth(1)
                    .is_some()
            })
        {
            return None;
        }
        let search = Rc::new(self.build_loop_search(scc, target, max_repeat, remaining, cs)?);
        if let Some(cache) = self.loop_searches.as_deref_mut()
            && max_repeat > 0
            && !self.time_budget.is_some_and(TargetTimeBudget::expired)
        {
            cache.insert(key, Rc::clone(&search));
        }
        Some(search)
    }

    /// Search backwards from exits, retaining the checked state before each
    /// exit edge. The active repeat round is applied only when reading it.
    fn build_loop_search(
        &self,
        scc: &SccInfo,
        target: usize,
        max_repeat: usize,
        mut remaining: usize,
        cs: &ConstraintSet,
    ) -> Option<LoopSearch> {
        let header = scc.enter;
        let routes = self.graph.cfg.shortest_paths_to(target, || {
            self.time_budget.is_some_and(TargetTimeBudget::expired)
        })?;
        let mut pending = std::collections::BTreeSet::new();
        for exit in &scc.exits {
            if routes.distance_from(exit.to).is_some() {
                pending.insert(LoopSuffix::exit(exit.from));
            }
        }
        let mut search = LoopSearch {
            entry: cs.clone(),
            ..LoopSearch::default()
        };
        // Bound intermediate work even when no complete path survives.
        let work_limit = remaining.saturating_mul(SCC_MAX_DEPTH);
        let mut work = work_limit;
        while let Some(suffix) = pending.pop_first() {
            if work == 0
                || remaining == 0
                || self.time_budget.is_some_and(TargetTimeBudget::expired)
            {
                search.truncated = true;
                break;
            }
            let bb = *suffix.reversed.last().unwrap();
            let incoming = routes.predecessors(bb);
            if bb == header || incoming.len() > 1 {
                work -= 1;
            }
            if bb == header {
                let blocks: Vec<_> = suffix.reversed.iter().rev().copied().collect();
                if let Some(exit_state) = self.replay_segment(&blocks, cs) {
                    remaining -= 1;
                    let exit_successors = self.compute_exit_successors(&blocks, scc);
                    search.segments.push(CheckedSegment {
                        path: SccPath {
                            blocks,
                            exit_successors,
                        },
                        repeat: suffix.repeat,
                        exit_state,
                    });
                }
            }
            if suffix.reversed.len() > SCC_MAX_DEPTH || suffix.reversed.len() >= SCC_MAX_PATH_LEN {
                search.bounded = true;
                continue;
            }
            for &from in incoming {
                if from != header && !scc.nodes.contains(&from) {
                    continue;
                }
                let next = suffix.prepend(from, header, self.graph.cfg_block(from).next.len() > 1);
                if next.repeat > max_repeat {
                    search.bounded = true;
                    continue;
                }
                pending.insert(next);
                if pending.len() > work_limit {
                    pending.pop_last();
                    search.truncated = true;
                }
            }
        }
        Some(search)
    }

    fn replay_segment(&self, blocks: &[usize], cs: &ConstraintSet) -> Option<ConstraintSet> {
        let mut state = cs.clone();
        blocks
            .windows(2)
            .all(|edge| self.check_transition(edge[0], edge[1], &mut state))
            .then_some(state)
    }

    fn collect_whole_cfg_paths(
        &mut self,
        current: usize,
        path: &mut Vec<usize>,
        tree: &mut PathTree,
        depth: usize,
        postfix_repeat: usize,
        cs: &ConstraintSet,
    ) {
        if current >= self.graph.cfg.blocks.len() {
            return;
        }
        if depth > WHOLE_CFG_PATH_DEPTH_LIMIT || self.coverage_limit_reached(tree) {
            tree.mark_truncated();
            return;
        }
        let scc = &self.graph.cfg_block(current).scc;
        let is_scc = current == scc.enter && !scc.nodes.is_empty();
        if self.terminal_target == Some(current) && !is_scc {
            self.record_path(tree, path);
            return;
        }
        if is_scc {
            let search = self.search_loop_paths(scc, postfix_repeat, cs);
            let ordinary = search
                .is_none()
                .then(|| self.find_scc_paths_repeat(current, scc, postfix_repeat));
            if let Some(search) = &search {
                if search.truncated {
                    tree.mark_truncated();
                }
                self.loop_bounded |= search.bounded
                    || search
                        .segments
                        .iter()
                        .any(|seg| seg.repeat > postfix_repeat);
            }
            // A nested cut also requires reaching this outer SCC. Keep each
            // entry separate until the caller can check its MIR prefixes.
            if std::mem::take(&mut self.loop_bounded) {
                self.bounded_headers.insert(current);
            }

            let ordinary = ordinary
                .iter()
                .flat_map(|paths| paths.iter())
                .map(|path| (path, None));
            let checked = search
                .iter()
                .flat_map(|search| search.segments.iter())
                .filter(|seg| seg.repeat <= postfix_repeat)
                .map(|seg| (&seg.path, Some(&seg.exit_state)));
            let mut segments = ordinary.chain(checked).peekable();
            if segments.peek().is_none() {
                self.record_path(tree, path);
                return;
            }

            for (seg, checked_state) in segments {
                if self.coverage_limit_reached(tree) {
                    tree.mark_truncated();
                    break;
                }

                let segment_depth = seg.blocks.len().saturating_sub(1);
                if depth.saturating_add(segment_depth) > WHOLE_CFG_PATH_DEPTH_LIMIT {
                    tree.mark_truncated();
                    continue;
                }

                let orig_len = path.len();
                let replayed;
                let seg_constraints = if let Some(state) = checked_state {
                    state
                } else {
                    let Some(state) = self.replay_segment(&seg.blocks, cs) else {
                        continue;
                    };
                    replayed = state;
                    &replayed
                };
                path.extend_from_slice(&seg.blocks[1..]);

                if self
                    .terminal_target
                    .is_some_and(|target| path.last() == Some(&target))
                {
                    self.record_path(tree, path);
                    path.truncate(orig_len);
                    continue;
                }

                if seg.exit_successors.is_empty() {
                    self.record_path(tree, path);
                } else {
                    for &next in &seg.exit_successors {
                        let mut next_constraints = seg_constraints.clone();
                        if !self.check_transition(
                            *path.last().unwrap(),
                            next,
                            &mut next_constraints,
                        ) {
                            continue;
                        }
                        path.push(next);
                        self.collect_whole_cfg_paths(
                            next,
                            path,
                            tree,
                            depth + segment_depth + 1,
                            postfix_repeat,
                            &next_constraints,
                        );
                        path.pop();
                    }
                }

                path.truncate(orig_len);
            }
            return;
        }

        let successors: Vec<usize> = self.graph.cfg_block(current).next.iter().copied().collect();
        if successors.is_empty() {
            self.record_path(tree, path);
            return;
        }

        for next in successors {
            if self.time_budget.is_some_and(TargetTimeBudget::expired) {
                tree.mark_truncated();
                break;
            }
            if self
                .prefix_edges
                .as_ref()
                .is_some_and(|edges| !edges.contains(&(current, next)))
            {
                continue;
            }
            let mut next_constraints = cs.clone();
            if !self.check_transition(current, next, &mut next_constraints) {
                // A heuristic rejection is not a proof. Keep the rejected edge
                // for symbolic replay and charge it to the same prefix limit.
                if self.prefix_edges.is_some() {
                    if depth >= WHOLE_CFG_PATH_DEPTH_LIMIT || self.coverage_limit_reached(tree) {
                        tree.mark_truncated();
                        break;
                    }
                    path.push(next);
                    self.record_path(tree, path);
                    path.pop();
                }
                continue;
            }
            path.push(next);
            self.collect_whole_cfg_paths(
                next,
                path,
                tree,
                depth + 1,
                postfix_repeat,
                &next_constraints,
            );
            path.pop();
        }
    }

    fn record_unique_path(
        &self,
        path: &[usize],
        scc: &SccInfo,
        out: &mut Vec<SccPath>,
        seen_paths: &mut FxHashSet<Vec<usize>>,
    ) {
        if !seen_paths.insert(path.to_vec()) {
            return;
        }
        let exit_successors = self.compute_exit_successors(path, scc);
        if exit_successors.is_empty()
            && self
                .exact_ranges
                .get(&scc.enter)
                .is_some_and(|range| path.last() == Some(&range.dispatch))
        {
            return;
        }
        out.push(SccPath {
            blocks: path.to_vec(),
            exit_successors,
        });
    }

    fn compute_exit_successors(&self, path: &[usize], scc: &SccInfo) -> Vec<usize> {
        let Some(&last) = path.last() else {
            return vec![];
        };
        scc.exits
            .iter()
            .filter(|e| e.exit == last)
            .map(|e| e.to)
            .filter(|&next| self.exact_range_edge(path, scc.enter, last, next))
            .filter(|&n| {
                !scc.child_sccs
                    .contains(&self.graph.cfg.block(n).scc.enter())
            })
            .collect()
    }
}

/// Resolve a concrete discriminant value to the corresponding `SwitchInt`
/// successor block index.
fn resolve_switch_target(targets: &SwitchTargets, val: u128) -> usize {
    targets
        .iter()
        .find(|(v, _)| *v == val)
        .map(|(_, bb)| bb.as_usize())
        .unwrap_or_else(|| targets.otherwise().as_usize())
}
