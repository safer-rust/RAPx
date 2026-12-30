//! Identity of compiler intrinsics by `DefId` or lowered MIR variant.

use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{BinOp, NonDivergingIntrinsic},
    ty::TyCtxt,
};
use rustc_span::Symbol;

/// Extract the name of an intrinsic across rustc's intrinsic representations.
pub(crate) fn intrinsic_name(tcx: TyCtxt<'_>, callee: Option<DefId>) -> Option<Symbol> {
    #[cfg(rapx_intrinsic_enum)]
    use rustc_middle::ty::Intrinsic as RustcIntrinsic;
    let intrinsic = tcx.intrinsic(callee?)?;
    #[cfg(rapx_intrinsic_enum)]
    let name = match intrinsic.name {
        RustcIntrinsic::Rustc(name) | RustcIntrinsic::Backend { llvm: name } => name,
    };
    #[cfg(not(rapx_intrinsic_enum))]
    let name = intrinsic.name;
    Some(name)
}

/// Intrinsics matched directly by analysis and verification. Other intrinsics
/// still have an identity and may have a name-based entry in the effect registry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Intrinsic {
    Assume,
    UbChecks,
    PtrMetadata,
    WriteBytes,
    PtrOffsetFrom,
    PtrOffsetFromUnsigned,
    Abort,
    AbortImmediate,
    AssertInhabited,
    SaturatingAdd,
    SaturatingSub,
    SelectUnpredictable,
    CallerLocation,
    BlackBox,
    Offset,
    ArithOffset,
    UncheckedAdd,
    UncheckedSub,
    UncheckedMul,
    ConstEvalSelect,
    SizeOf,
    AlignOf,
    Transmute,
    TransmuteUnchecked,
    SimdReduceAll,
    SimdReduceAny,
    FloatToIntUnchecked,
    AddWithOverflow,
    SubWithOverflow,
    Unreachable,
    AtomicXadd,
    AtomicXsub,
    Other,
}

pub(crate) fn identify(tcx: TyCtxt<'_>, callee: Option<DefId>) -> Option<Intrinsic> {
    use Intrinsic::*;
    Some(match intrinsic_name(tcx, callee)?.as_str() {
        "assume" => Assume,
        "ub_checks" => UbChecks,
        "ptr_metadata" => PtrMetadata,
        "write_bytes" => WriteBytes,
        "ptr_offset_from" => PtrOffsetFrom,
        "ptr_offset_from_unsigned" => PtrOffsetFromUnsigned,
        "abort" => Abort,
        "abort_immediate" => AbortImmediate,
        "assert_inhabited" => AssertInhabited,
        "saturating_add" => SaturatingAdd,
        "saturating_sub" => SaturatingSub,
        "select_unpredictable" => SelectUnpredictable,
        "caller_location" => CallerLocation,
        "black_box" => BlackBox,
        "offset" => Offset,
        "arith_offset" => ArithOffset,
        "unchecked_add" => UncheckedAdd,
        "unchecked_sub" => UncheckedSub,
        "unchecked_mul" => UncheckedMul,
        "const_eval_select" => ConstEvalSelect,
        "size_of" => SizeOf,
        "align_of" => AlignOf,
        "transmute" => Transmute,
        "transmute_unchecked" => TransmuteUnchecked,
        "simd_reduce_all" => SimdReduceAll,
        "simd_reduce_any" => SimdReduceAny,
        "float_to_int_unchecked" => FloatToIntUnchecked,
        "add_with_overflow" => AddWithOverflow,
        "sub_with_overflow" => SubWithOverflow,
        "unreachable" => Unreachable,
        name if name.starts_with("atomic_xadd") => AtomicXadd,
        name if name.starts_with("atomic_xsub") => AtomicXsub,
        _ => Other,
    })
}

pub fn is_intrinsic(tcx: TyCtxt<'_>, callee: DefId) -> bool {
    tcx.intrinsic(callee).is_some()
}

/// Identify atomic intrinsics that write memory; loads and fences are excluded.
pub(crate) fn is_atomic_update(tcx: TyCtxt<'_>, callee: DefId) -> bool {
    intrinsic_name(tcx, Some(callee)).is_some_and(|name| {
        name.as_str().strip_prefix("atomic_").is_some_and(|op| {
            [
                "store", "xchg", "cxchg", "xadd", "xsub", "and", "or", "xor", "nand", "min", "max",
                "umin", "umax",
            ]
            .iter()
            .any(|prefix| op.starts_with(prefix))
        })
    })
}

/// Whether this is the pointer `copy` or `copy_nonoverlapping` intrinsic.
pub(crate) fn is_ptr_copy(tcx: TyCtxt<'_>, callee: DefId) -> bool {
    intrinsic_name(tcx, Some(callee))
        .is_some_and(|name| matches!(name.as_str(), "copy" | "copy_nonoverlapping"))
}

/// Canonical contract path for an intrinsic lowered to a MIR statement.
pub(crate) fn lowered_mir_path(intrinsic: &NonDivergingIntrinsic<'_>) -> &'static str {
    match intrinsic {
        NonDivergingIntrinsic::Assume(_) => "core::intrinsics::assume",
        NonDivergingIntrinsic::CopyNonOverlapping(_) => "core::intrinsics::copy_nonoverlapping",
    }
}

/// Canonical intrinsic path for an unchecked integer operation, which rustc
/// lowers from the intrinsic call to a MIR binary operation.
pub(crate) fn unchecked_binop_path(op: BinOp) -> Option<&'static str> {
    match op {
        BinOp::AddUnchecked => Some("core::intrinsics::unchecked_add"),
        BinOp::SubUnchecked => Some("core::intrinsics::unchecked_sub"),
        BinOp::MulUnchecked => Some("core::intrinsics::unchecked_mul"),
        BinOp::ShlUnchecked => Some("core::intrinsics::unchecked_shl"),
        BinOp::ShrUnchecked => Some("core::intrinsics::unchecked_shr"),
        _ => None,
    }
}

/// Diagnostic `DefId` available for a lowered MIR intrinsic, if any.
pub(crate) fn lowered_mir_def_id(
    tcx: TyCtxt<'_>,
    intrinsic: &NonDivergingIntrinsic<'_>,
) -> Option<DefId> {
    match intrinsic {
        NonDivergingIntrinsic::Assume(_) => None,
        NonDivergingIntrinsic::CopyNonOverlapping(_) => {
            tcx.get_diagnostic_item(rustc_span::sym::ptr_copy_nonoverlapping)
        }
    }
}
