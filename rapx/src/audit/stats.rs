//! Declaration counts and direct operation sites have different denominators.
use super::{UnsafeApiKind, VisibilityKind, collector::Inventory};
use crate::analysis::safety_flow::{
    FunctionSafetyFlow, UnsafeOperation, is_unsafe_fn, unsafe_block_count,
};
use crate::util::dashboard::{Task, summary};
use rustc_middle::ty::TyCtxt;

#[derive(Default)]
struct Counts {
    functions: usize,
    generic: usize,
    unsafe_functions: usize,
    unsafe_traits: usize,
}

#[derive(Default)]
struct Operations {
    blocks: usize,
    calls: usize,
    derefs: usize,
    statics: usize,
    wrappers: usize,
}

impl Operations {
    fn collect(tcx: TyCtxt<'_>, inventory: &Inventory) -> Self {
        let mut counts = Self::default();
        for &local in &inventory.bodies {
            let id = local.to_def_id();
            let blocks = unsafe_block_count(tcx, tcx.hir_body_owned_by(local).id());
            counts.blocks += blocks;
            let unsafe_fn = is_unsafe_fn(tcx, id);
            if blocks == 0 && !unsafe_fn {
                continue;
            }
            let _task = Task::start(tcx, id, "counting unsafe operations");
            let Some(flow) = FunctionSafetyFlow::collect(tcx, id) else {
                continue;
            };
            if !unsafe_fn && !flow.operations.is_empty() {
                counts.wrappers += 1;
            }
            for operation in flow.reported_operations() {
                match operation {
                    UnsafeOperation::Call(_) => counts.calls += 1,
                    UnsafeOperation::RawDeref(_) => counts.derefs += 1,
                    UnsafeOperation::StaticMut(_) => counts.statics += 1,
                }
            }
        }
        counts
    }
}

pub(super) fn report(tcx: TyCtxt<'_>, name: &str, inventory: &Inventory) {
    let mut public = Counts::default();
    let mut private = Counts::default();
    for api in &inventory.declarations {
        let counts = match api.visibility {
            VisibilityKind::Public => &mut public,
            VisibilityKind::Private => &mut private,
        };
        if api.unsafe_kind == Some(UnsafeApiKind::UnsafeTrait) {
            counts.unsafe_traits += 1;
            continue;
        }
        counts.functions += 1;
        counts.generic += usize::from(tcx.generics_of(api.id).requires_monomorphization(tcx));
        counts.unsafe_functions += usize::from(api.unsafe_kind.is_some());
    }
    let ops = Operations::collect(tcx, inventory);
    let mut out = format!("# API Statistics: `{name}` ({})\n\n", tcx.crate_types()[0]);
    use std::fmt::Write;
    writeln!(out, "| Declarations | Public | Private | Total |").unwrap();
    writeln!(out, "|---|---:|---:|---:|").unwrap();
    for (label, p, q) in [
        ("Functions and methods", public.functions, private.functions),
        (
            "Generic functions and methods",
            public.generic,
            private.generic,
        ),
        (
            "Unsafe functions and methods",
            public.unsafe_functions,
            private.unsafe_functions,
        ),
        ("Unsafe traits", public.unsafe_traits, private.unsafe_traits),
    ] {
        writeln!(out, "| {label} | {p} | {q} | {} |", p + q).unwrap();
    }
    writeln!(out, "\n- Unsafe impls: {}", inventory.unsafe_impls).unwrap();
    let metrics = [
        ("Unsafe blocks", ops.blocks),
        ("Unsafe call sites", ops.calls),
        ("Raw pointer dereferences", ops.derefs),
        ("Mutable static accesses", ops.statics),
        ("Safe functions with direct unsafe operations", ops.wrappers),
    ];
    for (label, count) in metrics {
        writeln!(out, "- {label}: {count}").unwrap();
    }
    rap_info!("\n{out}");
    summary::record(&[
        ("Public functions", public.functions),
        ("Private functions", private.functions),
        ("Unsafe impls", inventory.unsafe_impls),
    ]);
    summary::record(&metrics);
}
