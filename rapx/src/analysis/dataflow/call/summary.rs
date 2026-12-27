//! Call-effect summaries shared by VM execution and dataflow analysis.
mod dependency_semantics;
pub(crate) mod effects;
pub(crate) mod function_var;
pub(crate) mod pointer_semantics;
pub(crate) mod trait_method;

use rustc_middle::{
    mir::Operand,
    ty::{FloatTy, Ty, TyCtxt, TyKind, TypingEnv},
};
use rustc_span::DUMMY_SP;

pub(crate) use dependency_semantics::VerifierCallSemantics;

/// Evaluate a valid constant input to `float_to_int_unchecked` exactly.
pub(crate) fn constant_float_to_int<'tcx>(
    tcx: TyCtxt<'tcx>,
    input: &Operand<'tcx>,
    dest_ty: Ty<'tcx>,
) -> Option<u128> {
    let Operand::Constant(constant) = input else {
        return None;
    };
    let scalar = constant
        .const_
        .eval(tcx, TypingEnv::fully_monomorphized(), DUMMY_SP)
        .ok()?
        .try_to_scalar_int()?;
    let value = match constant.const_.ty().kind() {
        TyKind::Float(FloatTy::F32) => f32::from_bits(scalar.to_bits(scalar.size()) as u32) as f64,
        TyKind::Float(FloatTy::F64) => f64::from_bits(scalar.to_bits(scalar.size()) as u64),
        _ => return None,
    };
    let width = (tcx
        .layout_of(TypingEnv::fully_monomorphized().as_query_input(dest_ty))
        .ok()?
        .size
        .bytes()
        * 8) as i32;
    if !value.is_finite() || !(1..=128).contains(&width) {
        return None;
    }
    match dest_ty.kind() {
        TyKind::Int(_) if value >= -2f64.powi(width - 1) && value < 2f64.powi(width - 1) => {
            Some((value.trunc() as i128) as u128)
        }
        TyKind::Uint(_) if value >= 0.0 && value < 2f64.powi(width) => Some(value.trunc() as u128),
        _ => None,
    }
}

/// Effect summary consumed by the forward visitor.
pub(crate) type CallEffectSummary = Vec<CallEffect>;

/// Path-local effect produced by a retained call.
#[derive(Clone, Debug)]
pub(crate) enum CallEffect {
    /// The return value aliases or is a direct value flow from an argument.
    ReturnAliasArg {
        arg: usize,
    },
    /// The return value is a transparent copy of an argument's *value*
    /// (`MaybeUninit::assume_init`, `ManuallyDrop::into_inner`): same term and
    /// facts, retyped to the destination — no pointer `non_null` forcing.
    ReturnArgValue {
        arg: usize,
    },
    /// A fresh return value with no modeled relation to the arguments.
    ReturnOpaque,
    /// Fold a constant unchecked float-to-int conversion; other inputs remain opaque.
    ReturnFloatToIntUnchecked,
    ReturnSizeOfVal {
        arg: usize,
    },
    ReturnRawEq {
        left_arg: usize,
        right_arg: usize,
    },
    ReturnExactDiv {
        lhs_arg: usize,
        rhs_arg: usize,
    },
    /// `select_unpredictable(cond, x, y)` returns either `x` or `y`: the result
    /// is one of the two candidate values (`args[1]`/`args[2]`), non-deterministic
    /// since the boolean selector (`args[0]`) is unpredictable.
    SelectUnpredictable,
    /// The return value is a pointer extracted from an aggregate/reference arg.
    ReturnWrappingPointerOffset {
        base_arg: usize,
        offset_arg: usize,
    },
    ReturnPtrOffsetFrom {
        ptr_arg: usize,
        base_arg: usize,
    },
    /// The return value is a concrete layout/numeric constant.
    ReturnConst {
        value: u64,
    },
    CopyMemory {
        source_arg: usize,
        destination_arg: usize,
        count_arg: usize,
    },
    SwapMemory {
        left_arg: usize,
        right_arg: usize,
    },
    FillBytes {
        pointer_arg: usize,
        byte_arg: usize,
        count_arg: usize,
    },
    ReturnNullableAllocation {
        size_arg: usize,
        align_arg: usize,
        zeroed: bool,
    },
    /// Free the allocation referenced by the pointer argument.
    Deallocate {
        pointer_arg: usize,
    },
    /// Reallocation returns a new pointer and invalidates the old allocation on success.
    ReturnNullableReallocation {
        pointer_arg: usize,
        old_size_arg: usize,
        size_arg: usize,
        align_arg: usize,
    },
    /// The return value is `min(lhs_arg, rhs_arg)`, satisfying
    /// `return <= lhs_arg` and `return <= rhs_arg`.
    ReturnMin {
        lhs_arg: usize,
        rhs_arg: usize,
    },
    /// The return value is `max(lhs_arg, rhs_arg)`.
    ReturnMax {
        lhs_arg: usize,
        rhs_arg: usize,
    },
    /// The return value is `lhs_arg + rhs_arg`.
    ReturnAdd {
        lhs_arg: usize,
        rhs_arg: usize,
    },
    /// The return value is `lhs_arg * rhs_arg`.
    ReturnMul {
        lhs_arg: usize,
        rhs_arg: usize,
    },
    ReturnBoundedArithmetic {
        lhs_arg: usize,
        rhs_arg: usize,
        op: BoundedArithmeticOp,
    },
    ReturnWithOverflow {
        lhs_arg: usize,
        rhs_arg: usize,
        op: OverflowOp,
    },
    /// The return value is non-zero *iff* `arg` is non-zero (models bit-manipulating
    /// intrinsics like `bswap`/`bitreverse`/`ctpop`/`rotate_*`, which map `0` to
    /// `0` and non-zero to non-zero).
    ReturnNonZeroIff {
        arg: usize,
    },
    ReturnLeadingZeros {
        arg: usize,
    },
    ReturnTrailingZeros {
        arg: usize,
    },
    ReturnAlignOfVal {
        arg: usize,
    },
    ReturnCompareBytes {
        left_arg: usize,
        right_arg: usize,
        count_arg: usize,
    },
    ReturnMaskedPointer {
        pointer_arg: usize,
        mask_arg: usize,
    },
    LoadMemory {
        pointer_arg: usize,
    },
    StoreMemory {
        pointer_arg: usize,
        value_arg: usize,
    },
    AtomicRmw {
        pointer_arg: usize,
    },
    SimdCompare {
        lhs_arg: usize,
        rhs_arg: usize,
        op: SimdCmpOp,
    },
    SimdArithmetic {
        lhs_arg: usize,
        rhs_arg: usize,
        op: SimdArithOp,
    },
    SimdReduce {
        vector_arg: usize,
        initial_arg: Option<usize>,
        op: SimdReduceOp,
    },
    SimdOpaque,
    SimdSplat {
        arg: usize,
    },
    SimdExtract {
        vector_arg: usize,
        index_arg: usize,
    },
    SimdInsert {
        vector_arg: usize,
        index_arg: usize,
        value_arg: usize,
    },
    SimdHavocMemory {
        pointer_arg: usize,
        mask_arg: usize,
    },
    SimdMaskedFallback {
        mask_arg: usize,
        fallback_arg: usize,
    },
    SimdBitmask {
        arg: usize,
    },
    /// The slice-to-Vec conversion creates a new allocation with the source length.
    ReturnVecFromSlice,
    /// `ptr.align_offset(align)` returns an offset such that
    /// `(ptr + offset) % align == 0` and `0 <= offset < align` (or `usize::MAX`
    /// when no such offset exists). Models `*const T::align_offset` /
    /// `*mut T::align_offset` by recording the alignment path-condition so
    /// downstream `ptr.add(offset)` dereferences can discharge `Align`.
    ReturnAlignOffset {
        ptr_arg: usize,
        align_arg: usize,
    },
    /// `<ManuallyDrop<T> as Deref>::deref` / `MaybeDangling::as_ref` return a
    /// reference to the inner value at the *same* address (transparent
    /// wrappers).  The return aliases `arg` (a `&T` pointing at `arg`'s
    /// pointee) and its pointee field values are the argument's field values
    /// with the leading `peel` transparent field-0 hops stripped.
    ReturnTransparentDeref {
        arg: usize,
        peel: usize,
    },
    /// `size_of::<T>()` / `align_of::<T>()` for a *generic* `T` (no concrete
    /// layout): the result is the shared symbolic `sizeof_T` / `align_T`, bound
    /// at apply time from `func`'s type argument.
    ReturnLayoutSymbolic {
        is_size: bool,
    },
}

impl CallEffect {
    pub(crate) fn written_args(&self) -> Vec<usize> {
        match self {
            Self::StoreMemory { pointer_arg, .. }
            | Self::ReturnNullableReallocation { pointer_arg, .. }
            | Self::Deallocate { pointer_arg }
            | Self::AtomicRmw { pointer_arg }
            | Self::SimdHavocMemory { pointer_arg, .. }
            | Self::FillBytes { pointer_arg, .. } => vec![*pointer_arg],
            Self::CopyMemory {
                destination_arg, ..
            } => vec![*destination_arg],
            Self::SwapMemory {
                left_arg,
                right_arg,
            } => vec![*left_arg, *right_arg],
            _ => Vec::new(),
        }
    }

    pub(super) fn write_inputs(&self) -> Vec<usize> {
        match self {
            Self::ReturnNullableReallocation {
                pointer_arg,
                old_size_arg,
                size_arg,
                align_arg,
            } => {
                vec![*pointer_arg, *old_size_arg, *align_arg, *size_arg]
            }
            Self::FillBytes {
                pointer_arg,
                byte_arg,
                count_arg,
            } => {
                vec![*pointer_arg, *byte_arg, *count_arg]
            }
            Self::StoreMemory {
                pointer_arg,
                value_arg,
            } => vec![*pointer_arg, *value_arg],
            Self::SimdHavocMemory {
                pointer_arg,
                mask_arg,
            } => vec![*pointer_arg, *mask_arg],
            Self::AtomicRmw { pointer_arg } => vec![*pointer_arg, 1, 2],
            Self::CopyMemory {
                source_arg,
                destination_arg,
                count_arg,
            } => {
                vec![*source_arg, *destination_arg, *count_arg]
            }
            _ => self.written_args(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum OverflowOp {
    Add,
    Sub,
    Mul,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum SimdCmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum SimdArithOp {
    Add,
    Sub,
    Mul,
    SaturatingAdd,
    SaturatingSub,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum SimdReduceOp {
    Add,
    Mul,
    And,
    Or,
    Xor,
    Max,
    Min,
    All,
    Any,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum BoundedArithmeticOp {
    SaturatingAdd,
    SaturatingSub,
    WrappingAdd,
    WrappingSub,
}
