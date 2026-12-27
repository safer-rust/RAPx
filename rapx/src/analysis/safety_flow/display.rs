use super::{SafetyFlowAnalysis, UnsafeOperation, is_unsafe_fn, lowered_call_name};
use crate::util::fn_info::impl_self_ty;
use std::fmt::{self, Display};

impl Display for SafetyFlowAnalysis<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.modules.is_empty() {
            return write!(f, "SafetyFlow: no unsafe operations detected.");
        }
        let tcx = self.tcx;
        let (mut functions, mut calls, mut derefs, mut statics) = (0, 0, 0, 0);
        for (module, units) in &self.modules {
            writeln!(f, "SafetyFlow: {module} ({} function(s))", units.len())?;
            functions += units.len();
            for unit in units {
                let safety = if is_unsafe_fn(tcx, unit.caller) {
                    "Unsafe"
                } else {
                    "Safe"
                };
                writeln!(f, "  {} [{safety}]", tcx.def_path_str(unit.caller))?;
                let body = tcx.optimized_mir(unit.caller);
                for op in unit.reported_operations() {
                    let location = op.location();
                    match op {
                        UnsafeOperation::RawDeref(site) => {
                            derefs += 1;
                            write!(f, "    *raw* ptr deref: {:?}", site.pointer)?;
                        }
                        UnsafeOperation::StaticMut(site) => {
                            statics += 1;
                            write!(f, "    !static! mut: {}", tcx.def_path_str(site.static_id))?;
                        }
                        UnsafeOperation::Call(site) => {
                            calls += 1;
                            if let Some(name) = lowered_call_name(body, location) {
                                write!(f, "    -> {name}")?;
                            } else if let Some(id) = site.callee {
                                write!(f, "    -> {}", tcx.def_path_str(id))?;
                            } else {
                                write!(f, "    -> <unsafe fn pointer>")?;
                            }
                        }
                    }
                    writeln!(f, "  ({:?}:{})", location.block, location.statement_index)?;
                }
                let Some(adt) = impl_self_ty(tcx, unit.caller)
                    .and_then(|ty| self.structures.get(&ty))
                    .filter(|adt| adt.methods.contains(&unit.caller))
                else {
                    continue;
                };
                if adt.allows_literal || !adt.public_fields.is_empty() {
                    let kind = if adt.allows_literal {
                        "literal constructor"
                    } else {
                        "public fields"
                    };
                    writeln!(f, "    + {kind}: {}", tcx.def_path_str(adt.def_id))?;
                }
                for &id in &adt.constructors {
                    writeln!(f, "    + constructor: {}", tcx.def_path_str(id))?;
                }
                for &id in &adt.mutators {
                    if id == unit.caller {
                        continue;
                    }
                    writeln!(f, "    ~ mut_self: {}", tcx.def_path_str(id))?;
                }
            }
        }
        write!(
            f,
            "SafetyFlow summary: {functions} function(s), {calls} unsafe call site(s), {derefs} raw ptr deref(s), {statics} static mut access(es)"
        )
    }
}
