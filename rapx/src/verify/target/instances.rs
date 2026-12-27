//! Plan symbolic and concrete verification attempts for generic functions.

use super::{FunctionAttempt, FunctionAttemptKind, VerifyTargetCollector};
use crate::util::mir_utils::has_symbolic_array_length;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::{Const, GenericArgs, GenericParamDefKind, Instance};

impl<'tcx> VerifyTargetCollector<'tcx> {
    pub(super) fn build_function_attempts(&mut self, def_id: DefId) -> Vec<FunctionAttempt<'tcx>> {
        use crate::util::mir_utils::{GenericDispatch, generic_dispatch};
        let plan = generic_dispatch(self.tcx, def_id);
        // A symbolic trait proof can also cover a generic array length. Keep
        // explicit length requests and unmodeled return invariants on the
        // dedicated array path, which checks exits for each concrete length.
        let defer_arrays = plan == GenericDispatch::ContractFirst
            && self.config.array_length_limit.is_none()
            && !crate::contract::type_invariants::has_unmodeled_return_array_invariants(
                self.tcx,
                self.tcx.optimized_mir(def_id).return_ty(),
            );
        if !defer_arrays
            && let Some(attempts) = self.array_attempts(def_id, plan != GenericDispatch::Abstract)
        {
            return attempts;
        }
        match plan {
            GenericDispatch::Resolved | GenericDispatch::Abstract => {
                vec![FunctionAttempt::generic(
                    self.build_function_target(def_id, None),
                )]
            }
            GenericDispatch::ContractFirst => vec![FunctionAttempt {
                target: self.build_function_target(def_id, None),
                kind: FunctionAttemptKind::ContractFirst,
            }],
            GenericDispatch::Enumerate => self.mono_attempts(def_id),
        }
    }

    pub(in crate::verify) fn contract_fallbacks(
        &mut self,
        def_id: DefId,
    ) -> Vec<FunctionAttempt<'tcx>> {
        self.array_attempts(def_id, true)
            .unwrap_or_else(|| self.mono_attempts(def_id))
    }

    fn array_attempts(
        &mut self,
        def_id: DefId,
        enumerate_types: bool,
    ) -> Option<Vec<FunctionAttempt<'tcx>>> {
        if self.tcx.is_mir_available(def_id) {
            let params: Vec<_> =
                std::iter::successors(Some(def_id), |id| self.tcx.generics_of(*id).parent)
                    .flat_map(|id| self.tcx.generics_of(id).own_params.iter())
                    .collect();
            let has_type_params = enumerate_types
                && params
                    .iter()
                    .any(|param| matches!(param.kind, GenericParamDefKind::Type { .. }));
            let const_params: Vec<_> = params
                .iter()
                .copied()
                .filter(|param| matches!(param.kind, GenericParamDefKind::Const { .. }))
                .collect();
            if let [param] = const_params.as_slice()
                && self
                    .tcx
                    .type_of(param.def_id)
                    .instantiate_identity()
                    .skip_norm_wip()
                    == self.tcx.types.usize
                && self
                    .tcx
                    .optimized_mir(def_id)
                    .local_decls
                    .iter()
                    .any(|decl| has_symbolic_array_length(decl.ty))
            {
                let mut targets = Vec::new();
                let type_instances = if has_type_params {
                    crate::util::mir_utils::enumerate_mono_instances(
                        self.tcx,
                        def_id,
                        self.config.trait_impl_limit(),
                    )
                } else {
                    vec![Instance::new_raw(
                        def_id,
                        GenericArgs::identity_for_item(self.tcx, def_id),
                    )]
                };
                let mut needs_generic = type_instances.is_empty();
                for type_instance in type_instances {
                    let mut concrete = Vec::new();
                    for length in 0..=self.config.array_length_limit() {
                        let args = GenericArgs::for_item(self.tcx, def_id, |candidate, _| {
                            if candidate.def_id == param.def_id {
                                Const::from_target_usize(self.tcx, length as u64).into()
                            } else {
                                type_instance.args[candidate.index as usize]
                            }
                        });
                        let instance = Instance::new_raw(def_id, args);
                        let mut target = self.build_function_target(def_id, Some(instance));
                        if target.body.is_some() {
                            for annotation in target.loop_annotations.values_mut().flatten() {
                                annotation.bind_length(param.index, length);
                            }
                            concrete.push(FunctionAttempt {
                                target,
                                kind: FunctionAttemptKind::ArrayLength {
                                    parameter: param.name,
                                    length,
                                    type_limited: has_type_params,
                                },
                            });
                        } else {
                            needs_generic = true;
                        }
                    }
                    if self.config.array_length_limit.is_none() {
                        let symbolic = self.build_function_target(def_id, Some(type_instance));
                        if symbolic.body.is_some() {
                            targets.push(FunctionAttempt {
                                target: symbolic,
                                kind: FunctionAttemptKind::SymbolicArrayLength {
                                    type_limited: has_type_params,
                                    fallbacks: concrete.len(),
                                },
                            });
                        }
                    }
                    targets.extend(concrete);
                }
                if needs_generic {
                    targets.push(FunctionAttempt::generic(
                        self.build_function_target(def_id, None),
                    ));
                }
                return Some(targets);
            }
        }
        None
    }

    fn mono_attempts(&mut self, def_id: DefId) -> Vec<FunctionAttempt<'tcx>> {
        let instances = crate::util::mir_utils::enumerate_mono_instances(
            self.tcx,
            def_id,
            self.config.trait_impl_limit(),
        );
        let mut targets = Vec::new();
        let mut needs_generic = instances.is_empty();
        for inst in instances {
            let target = self.build_function_target(def_id, Some(inst));
            if target.body.is_some() {
                targets.push(FunctionAttempt {
                    target,
                    kind: FunctionAttemptKind::Monomorphized,
                });
            } else {
                needs_generic = true;
            }
        }
        if needs_generic {
            targets.push(FunctionAttempt::generic(
                self.build_function_target(def_id, None),
            ));
        }
        targets
    }
}
