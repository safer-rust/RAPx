mod bounds_checking;
mod encoding_checking;
mod memory_cloning;
mod path;
mod proof;
mod report;
mod vec_remove;

use rustc_middle::ty::TyCtxt;

use crate::compat::FxHashSet;
use crate::util::dashboard::{Dashboard, Task};
use crate::util::mir_utils::has_crate;
use bounds_checking::BoundsCheck;
use encoding_checking::EncodingCheck;
use memory_cloning::BorrowedSetCheck;
use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_middle::mir::{AggregateKind, Rvalue, StatementKind};
use rustc_span::Span;
use vec_remove::VecRemoveCheck;

pub struct Perf<'tcx> {
    tcx: TyCtxt<'tcx>,
}

trait PerfCheck {
    fn new() -> Self;
    fn check(&mut self, tcx: TyCtxt, def_id: DefId);
    fn report(&self, body_span: Span, function: &str);
    fn cnt(&self) -> usize;

    fn run(tcx: TyCtxt, def_id: DefId, body_span: Span, function: &str) -> usize
    where
        Self: Sized,
    {
        let mut check = Self::new();
        check.check(tcx, def_id);
        check.report(body_span, function);
        check.cnt()
    }
}

impl<'tcx> Perf<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>) -> Self {
        Self { tcx }
    }

    pub fn start(&mut self) {
        if !has_crate(self.tcx, "core") {
            //core it self
            return;
        }

        let mut statistics = [0_usize; 4];
        let progress = Dashboard::start("perf", self.tcx);
        let has_std = has_crate(self.tcx, "std");

        // Keep the previous function/associated-function roots and recursively
        // visit closures present in their MIR, without constructing dataflow graphs.
        let mut pending: Vec<_> = self
            .tcx
            .iter_local_def_id()
            .filter(|&local| {
                matches!(self.tcx.def_kind(local), DefKind::Fn | DefKind::AssocFn)
                    && self.tcx.hir_maybe_body_owned_by(local).is_some()
            })
            .map(|local| local.to_def_id())
            .collect();
        let mut visited = FxHashSet::default();
        if let Some(progress) = &progress {
            progress.set_phase("Checking functions and closures");
        }
        while let Some(def_id) = pending.pop() {
            if !visited.insert(def_id) {
                continue;
            }
            let _task = Task::start(self.tcx, def_id, "checking for optimizations");
            let body = self.tcx.optimized_mir(def_id);
            let function = self.tcx.def_path_str(def_id);
            for data in body.basic_blocks.iter() {
                for statement in &data.statements {
                    if let StatementKind::Assign(assign) = &statement.kind
                        && let Rvalue::Aggregate(kind, _) = &assign.1
                        && let AggregateKind::Closure(closure, _) = **kind
                    {
                        pending.push(closure);
                    }
                }
            }
            statistics[0] += BoundsCheck::run(self.tcx, def_id, body.span, &function);
            if has_std {
                statistics[1] += EncodingCheck::run(self.tcx, def_id, body.span, &function);
                statistics[2] += VecRemoveCheck::run(self.tcx, def_id, body.span, &function);
                statistics[3] += BorrowedSetCheck::run(self.tcx, def_id, body.span, &function);
            }
        }

        let bug_cnt: usize = statistics.iter().sum();
        crate::util::dashboard::summary::record(&[
            ("Functions checked", visited.len()),
            ("Optimization findings", bug_cnt),
            ("Bounds checking", statistics[0]),
            ("Encoding", statistics[1]),
            ("Vec front operations", statistics[2]),
            ("Cloning", statistics[3]),
        ]);
        if bug_cnt > 0 {
            rap_warn!("Potential optimizations detected.");
            rap_info!(
                "  Bounds Checking (proved): {}, Encoding Checking (proved): {}, Suboptimal (proved): {}, Cloning (content/borrow proved): {}",
                statistics[0],
                statistics[1],
                statistics[2],
                statistics[3],
            );
        }
    }
}
