mod bounds_checking;
mod encoding_checking;
mod memory_cloning;
mod proof;
mod report;
mod vec_remove;

use rustc_middle::ty::TyCtxt;

use crate::cli::PerfArgs;
use crate::compat::FxHashSet;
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

    fn run(tcx: TyCtxt, def_id: DefId, body_span: Span, function: &str) -> Self
    where
        Self: Sized,
    {
        let mut check = Self::new();
        check.check(tcx, def_id);
        check.report(body_span, function);
        check
    }
}

impl<'tcx> Perf<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>) -> Self {
        Self { tcx }
    }

    pub fn start(&mut self) {
        self.start_with(&PerfArgs::default());
    }

    pub(crate) fn start_with(&mut self, args: &PerfArgs) {
        if !has_crate(self.tcx, "core") {
            //core it self
            return;
        }

        let mut summary = encoding_checking::summary::Summary::default();
        let mut statistics = [0_usize; 4];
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
        while let Some(def_id) = pending.pop() {
            if !visited.insert(def_id) {
                continue;
            }
            let body = self.tcx.optimized_mir(def_id);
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
            let function = self.tcx.def_path_str(def_id);
            let encoding = EncodingCheck::run(self.tcx, def_id, body.span, &function);
            statistics[1] += encoding.cnt();
            if args.encoding_checking {
                summary.record(self.tcx, &function, encoding);
                continue;
            }
            statistics[0] += BoundsCheck::run(self.tcx, def_id, body.span, &function).cnt();
            if has_std {
                statistics[2] += VecRemoveCheck::run(self.tcx, def_id, body.span, &function).cnt();
                statistics[3] +=
                    BorrowedSetCheck::run(self.tcx, def_id, body.span, &function).cnt();
            }
        }

        if args.encoding_checking {
            summary.print();
            return;
        }
        let bug_cnt: usize = statistics.iter().sum();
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
