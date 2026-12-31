//! Ranges whose initialization or typed validity was invalidated by a write.
use std::ops::Range;
use z3::ast::{Bool, Int};

use super::*;

/// Offsets are relative to the owning allocation. `None` means unknown extent.
#[derive(Clone, Debug)]
pub(crate) struct InvalidatedRanges(Option<Vec<Range<Int>>>);

impl Default for InvalidatedRanges {
    fn default() -> Self {
        Self(Some(Vec::new()))
    }
}

impl InvalidatedRanges {
    pub(crate) fn is_empty(&self) -> bool {
        self.0.as_ref().is_some_and(Vec::is_empty)
    }

    pub(crate) fn clear(&mut self) {
        *self = Self::default();
    }

    pub(crate) fn invalidate_all(&mut self) {
        self.0 = None;
    }

    fn insert(&mut self, range: Range<Int>) {
        if let Some(ranges) = &mut self.0 {
            ranges.push(range);
            if ranges.len() > crate::limit::MAX_INIT_RANGES {
                self.invalidate_all();
            }
        }
    }

    pub(crate) fn merge(&mut self, other: &Self) {
        match &other.0 {
            None => self.invalidate_all(),
            Some(ranges) => {
                for range in ranges {
                    self.insert(range.clone());
                }
            }
        }
    }

    fn disjoint(&self, start: &Int, size: &Int) -> Bool {
        let end = start + size;
        match &self.0 {
            None => size.le(0),
            Some(ranges) => Bool::and(
                &ranges
                    .iter()
                    .map(|r| {
                        Bool::or(&[
                            size.le(0),
                            r.end.le(&r.start),
                            end.le(&r.start),
                            start.ge(&r.end),
                        ])
                    })
                    .collect::<Vec<_>>(),
            ),
        }
    }
}

impl<'tcx> VmExecutor<'tcx> {
    /// A declared MaybeUninit field accepts an uninitialized payload without
    /// invalidating the enclosing aggregate. Other fields retain their requirements.
    pub(super) fn uninit_allowed_in(&self, ty: Ty<'tcx>, offset: &Int, bytes: &Int) -> bool {
        if crate::def_ids::strips_to_maybe_uninit(ty) {
            return self.path_implies(&Bool::and(&[
                offset.ge(0),
                (offset + bytes).le(self.size_sym_read(ty)),
            ]));
        }
        if !matches!(ty.kind(), TyKind::Tuple(_))
            && !matches!(ty.kind(), TyKind::Adt(def, _) if def.is_struct())
        {
            return false;
        }
        self.aggregate_field_tys(ty)
            .into_iter()
            .enumerate()
            .any(|(index, field)| {
                self.field_offset_term(ty, index)
                    .is_some_and(|start| self.uninit_allowed_in(field, &(offset - start), bytes))
            })
    }

    pub(crate) fn access_may_be_uninit(&self, value: &VmValue<'tcx>, bytes: &Int) -> bool {
        let Some(id) = value.provenance_alloc_id() else {
            return false;
        };
        let root = self.root_alloc(id);
        [id, root].into_iter().any(|id| {
            let invalidated = &self.content(id).facts.invalidated;
            !invalidated.is_empty()
                && !self.path_implies(
                    &invalidated.disjoint(&(&value.z3_term - &self.alloc(id).base), bytes),
                )
        })
    }

    /// Snapshot invalid bytes relative to the copy start before a possibly
    /// overlapping destination write. Unknown extent taints the entire copy.
    pub(super) fn copied_invalid_ranges(
        &self,
        source: &VmValue<'tcx>,
        bytes: &Int,
    ) -> Vec<Range<Int>> {
        let mut result = Vec::new();
        let Some(id) = source.provenance_alloc_id() else {
            return result;
        };
        let root = self.root_alloc(id);
        for view in std::iter::once(id).chain((root != id).then_some(root)) {
            let Some(ranges) = &self.content(view).facts.invalidated.0 else {
                return vec![self.int(0)..bytes.clone()];
            };
            let offset = &source.z3_term - &self.alloc(view).base;
            for range in ranges {
                let start = &range.start - &offset;
                let end = &range.end - &offset;
                let start = start.ge(0).ite(&start, &self.int(0)).simplify();
                let end = end.le(bytes).ite(&end, bytes).simplify();
                if !self.path_implies(&end.le(&start)) {
                    result.push(start..end);
                }
            }
        }
        result
    }

    pub(super) fn invalidate_written_range(
        &mut self,
        id: AllocId,
        pointer: &VmValue<'tcx>,
        bytes: &Int,
    ) {
        if self.path_implies(&bytes.le(0)) {
            return;
        }
        let start = (&pointer.z3_term - &self.alloc(id).base).simplify();
        let end = (&start + bytes).simplify();
        self.content_mut(id).facts.invalidated.insert(start..end);
    }

    pub(super) fn restore_written_range(
        &mut self,
        id: AllocId,
        pointer: &VmValue<'tcx>,
        bytes: &Int,
    ) {
        let Some(ranges) = self.content(id).facts.invalidated.0.clone() else {
            return;
        };
        if ranges.is_empty() || !self.path_implies(&bytes.ge(0)) {
            return;
        }
        let start = &pointer.z3_term - &self.alloc(id).base;
        let end = &start + bytes;
        let mut remaining = Vec::new();
        for range in ranges {
            let left_end = range.end.le(&start).ite(&range.end, &start).simplify();
            let right_start = range.start.ge(&end).ite(&range.start, &end).simplify();
            for part in [range.start..left_end, right_start..range.end] {
                if !self.path_implies(&part.end.le(&part.start)) {
                    remaining.push(part);
                }
            }
        }
        if remaining.len() <= crate::limit::MAX_INIT_RANGES {
            self.content_mut(id).facts.invalidated.0 = Some(remaining);
        }
    }
}
