//! Pointer offset, alignment, and provenance updates for the symbolic VM.

use super::state::{OffsetKind, Provenance, ValueFacts, ValueSource, VmExecutor, VmValue};
use crate::util::mir_utils;
use rustc_middle::{mir::Local, ty::TyKind};
use z3::ast::{Ast, Int};

impl<'z3, 'tcx> VmExecutor<'z3, 'tcx> {
    /// Return `None` for byte alignment, which adds no alignment guarantee.
    pub(crate) fn non_trivial_align(align: Int<'z3>) -> Option<Int<'z3>> {
        (align.simplify().as_u64() != Some(1)).then_some(align)
    }

    /// The provenance allocation's alignment, when it is non-trivial (≠ 1).
    pub(crate) fn alloc_align_of(&self, val: &VmValue<'z3, 'tcx>) -> Option<Int<'z3>> {
        val.provenance
            .as_ref()
            .map(|p| self.alloc(p.alloc_id).align.clone())
            .and_then(Self::non_trivial_align)
    }

    /// Preserve base alignment only when the byte offset is its multiple.
    fn compute_pointer_add_align(
        &self,
        base: &VmValue<'z3, 'tcx>,
        offset: &VmValue<'z3, 'tcx>,
        stride: &Int<'z3>,
    ) -> Option<Int<'z3>> {
        let base_align = base.facts.align_n.as_ref()?;
        if stride.simplify().as_u64() == Some(0) || offset.z3_term.simplify().as_u64() == Some(0) {
            return Some(base_align.clone());
        }
        if let (Some(n), Some(stride_bytes)) = (base_align.simplify().as_u64(), stride.simplify().as_u64()) {
            if n == 0 {
                return None;
            }
            if stride_bytes.is_multiple_of(n)
                || offset.facts.align_n.as_ref().and_then(|align| align.simplify().as_u64())
                    .and_then(|align| align.checked_mul(stride_bytes))
                    .is_some_and(|multiple| multiple.is_multiple_of(n))
            {
                return Some(base_align.clone());
            }
            return None;
        }
        let zero = Int::from_u64(self.z3_ctx, 0);
        let stride_divisible = stride.rem(base_align)._eq(&zero);
        if self.path_state.constraints.assertions.contains(&stride_divisible) || self.path_implies(&stride_divisible) {
            return Some(base_align.clone());
        }
        let offset_align = offset.facts.align_n.as_ref()?;
        let combined = Int::mul(self.z3_ctx, &[offset_align, stride]);
        let divisible = combined.rem(base_align)._eq(&zero);
        (self.path_state.constraints.assertions.contains(&divisible) || self.path_implies(&divisible)).then(|| base_align.clone())
    }

    /// The byte stride for a pointer add/sub: the fixed `stride`, or the pointee's
    /// symbolic size when the stride is element-sized (a generic `T`).
    fn pointer_stride_term(
        &mut self,
        dest: Local,
        base: &VmValue<'z3, 'tcx>,
        stride: Option<u64>,
    ) -> Int<'z3> {
        match stride {
            Some(s) => Int::from_u64(self.z3_ctx, s),
            None => {
                let dest_ty = self.body().local_decls[dest].ty;
                let dest_pointee = mir_utils::pointee_ty(dest_ty).unwrap_or(dest_ty);
                let base_pointee = mir_utils::pointee_ty(base.ty).unwrap_or(base.ty);
                // A generic callee can name the caller's element type with a
                // distinct Ty::Param. Pointer arithmetic uses the incoming
                // pointer's element size when both types are generic.
                let generic_pointer = matches!(
                    (base_pointee.kind(), dest_pointee.kind()),
                    (TyKind::Param(_), TyKind::Param(_))
                );
                let pointee = match base_pointee.kind() {
                    TyKind::Array(element, _) | TyKind::Slice(element) => *element,
                    TyKind::Str => return Int::from_u64(self.z3_ctx, 1),
                    _ if generic_pointer => base_pointee,
                    _ => dest_pointee,
                };
                self.size_sym(pointee)
            }
        }
    }

    /// Apply pointer arithmetic with an element or byte stride and preserve provenance.
    pub(crate) fn apply_pointer_add(
        &mut self,
        dest: Local,
        base: &VmValue<'z3, 'tcx>,
        offset: &VmValue<'z3, 'tcx>,
        stride: Option<u64>,
        dereferenceable: bool,
    ) {
        // `sub` lowers `intrinsics::unchecked_sub(0, n)` to a unary negation `-n`
        // (`eval_binary_op` folds `0 - x` to `-x`).  Recover the positive count
        // and model the result as `base - count*stride` (a negated product) so a
        // later `+ count*stride` in `Allocated`'s byte-coverage query cancels
        // linearly, instead of `base + (-count)*stride` whose `(-count)*stride`
        // product Z3's nonlinear solver cannot factor out.
        let (offset_term, subtract) = if offset.z3_term.num_children() == 1
            && let Some(positive) = offset.z3_term.nth_child(0).and_then(|c| c.as_int())
        {
            (positive, true)
        } else {
            (offset.z3_term.clone(), false)
        };
        let stride_term = self.pointer_stride_term(dest, base, stride);
        let adjusted_offset = if stride == Some(1) {
            offset_term.clone()
        } else {
            Int::mul(self.z3_ctx, &[&offset_term, &stride_term])
        };
        let combine = |l: &Int<'z3>, r: &Int<'z3>| {
            if subtract {
                Int::sub(self.z3_ctx, &[l, r])
            } else {
                Int::add(self.z3_ctx, &[l, r])
            }
        };
        let new_term = combine(&base.z3_term, &adjusted_offset);
        let is_field_offset = matches!(offset.source, ValueSource::FieldOffset)
            && base
                .provenance
                .as_ref()
                .is_some_and(|p| p.offset.as_u64() == Some(0));
        let element_offset = if stride == Some(1) {
            None
        } else {
            match base.provenance.as_ref().and_then(|p| match &p.offset_kind {
                Some(OffsetKind::Element { index, stride })
                    if stride.simplify() == stride_term.simplify() =>
                {
                    Some(index.clone())
                }
                _ => None,
            }) {
                Some(e) => Some(combine(&e, &offset_term)),
                None if base
                    .provenance
                    .as_ref()
                    .is_some_and(|p| p.offset.as_u64() == Some(0)) =>
                {
                    Some(if subtract {
                        -offset_term.clone()
                    } else {
                        offset_term.clone()
                    })
                }
                None => None,
            }
        };
        let offset_kind = if is_field_offset {
            Some(OffsetKind::Field)
        } else if let Some(e) = element_offset {
            Some(OffsetKind::Element {
                index: e,
                stride: stride_term.clone(),
            })
        } else {
            Some(OffsetKind::Byte)
        };
        let adjusted_provenance = base.provenance.as_ref().map(|prov| Provenance {
            alloc_id: prov.alloc_id,
            offset: combine(&prov.offset, &adjusted_offset),
            offset_kind,
        });
        let align_n = self.compute_pointer_add_align(base, offset, &stride_term);
        let val = VmValue {
            z3_term: new_term,
            ty: self.body().local_decls[dest].ty,
            provenance: adjusted_provenance,
            facts: ValueFacts {
                non_null: base.facts.non_null,
                read_only: base.facts.read_only,
                dangling: base.facts.dangling,
                in_bounds: dereferenceable,
                index_bounds: None,
                align_n,
                init: base.facts.init,
                into_raw_id: base.facts.into_raw_id,
            },
            source: ValueSource::None,
        };
        self.set_local(dest, val);
    }
}
