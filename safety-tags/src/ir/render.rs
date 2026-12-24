//! Format properties after the host has resolved names for the operands.
use super::*;
impl<T, D> NumericPredicate<T, D> {
    pub fn display_with(&self, operand: impl Fn(&ContractExpr<T, D>) -> String) -> String {
        format!("{} {} {}", operand(&self.lhs), self.op, operand(&self.rhs))
    }
}

impl<T: Copy, D: Copy, R: Copy> Property<T, D, R> {
    pub fn format_call(&self, args: &[String]) -> String {
        let Some(kind) = self.kind() else {
            return if matches!(self, Property::And(_)) {
                "And"
            } else {
                "Or"
            }
            .into();
        };
        match (kind, args) {
            (PropertyKind::LoopEntryRangeEq, [dst, src, start, end]) => {
                format!("mem({dst}, {start}..{end}) == mem({src}, {start}..{end})@loop_entry")
            }
            (PropertyKind::NonOverlapPrefix, [array, prefix, other]) => {
                format!("NonOverlap({array}[..{prefix}], {array}[{other}])")
            }
            (PropertyKind::NonOverlapPrefix, [array, prefix]) => {
                format!("NonOverlap({array}[..{prefix}])")
            }
            (PropertyKind::IndicesInBound, [array, length, prefix]) => {
                format!("{kind:?}({array}[..{prefix}], {length})")
            }
            (_, []) => format!("{kind:?}"),
            _ => format!("{kind:?}({})", args.join(", ")),
        }
    }

    pub fn report_args(
        &self,
        expr: impl Fn(&ContractExpr<T, D>) -> String,
        arg: impl Fn(&PropertyArg<T, D, R>) -> String,
    ) -> Vec<String> {
        if self.kind() == Some(PropertyKind::InBound)
            && let Some(ContractExpr::IndexAccess { slice, index }) =
                self.args().first().and_then(PropertyArg::expr)
        {
            let s = expr(slice);
            let s = s
                .strip_prefix("&mut ")
                .or_else(|| s.strip_prefix('&'))
                .unwrap_or(&s);
            return vec![s.to_owned(), expr(index)];
        }
        if let [PropertyArg::Predicates(preds)] = self.args() {
            return preds.iter().map(|pred| pred.display_with(&expr)).collect();
        }
        self.args().iter().map(arg).collect()
    }
}

/// Host names used by contract reports. The projection index identifies the
/// containing field even when a place crosses several nested types.
pub trait Names<D> {
    fn local(&self, local: usize) -> Option<String>;
    fn field(&self, place: &ContractPlace, step: usize, index: usize) -> String;
    fn definition(&self, id: &D) -> String;
}

impl ContractPlace {
    pub fn render<D>(&self, names: &impl Names<D>) -> String {
        let base = match self.base {
            PlaceBase::Return | PlaceBase::Local(0) => "return".to_string(),
            PlaceBase::Arg(idx) => names
                .local(idx + 1)
                .filter(|s| !s.is_empty())
                .unwrap_or_else(|| format!("arg{}", idx)),
            PlaceBase::Local(n) => names.local(n).unwrap_or_else(|| format!("arg{n}")),
        };
        let base = base.strip_prefix("&mut ").unwrap_or(&base);
        let mut result = base.strip_prefix('&').unwrap_or(base).to_owned();
        for (step, projection) in self.projections.iter().enumerate() {
            match projection {
                ContractProjection::Deref => result = format!("mem({result})"),
                ContractProjection::Field { index } => {
                    let field_name = names.field(self, step, *index);
                    if result.is_empty() {
                        result = field_name;
                    } else {
                        result.push_str(&format!(".{}", field_name));
                    }
                }
                ContractProjection::Downcast { variant_name, .. } => {
                    if variant_name == "Some" {
                        result = format!("unwrap_if_some({result})");
                    } else {
                        result.push_str(&format!(".{variant_name}"));
                    }
                }
                ContractProjection::ForEach => {
                    result = format!("iter({result})");
                }
            }
        }
        result
    }
}

use std::fmt::Display;

impl<T: Display, D> ContractExpr<T, D> {
    pub fn render(&self, names: &impl Names<D>) -> String {
        use ContractExpr::*;
        let show = |value: &Self| value.render(names);
        let operand = |value: &Self| match value {
            Binary {
                op: BinOp::Min | BinOp::Max,
                ..
            } => show(value),
            Binary { .. } | If { .. } => format!("({})", show(value)),
            _ => show(value),
        };
        match self {
            Const(n) => n.to_string(),
            ConstParam { name, .. } => name.clone(),
            Place(p) => p.render(names),
            SizeOf(ty) => format!("size_of({ty})"),
            AlignOf(ty) => format!("align_of({ty})"),
            Len(e, _) => format!("{}.len()", operand(e)),
            IsEmpty(e, _) => format!("{}.is_empty()", operand(e)),
            IndexAccess { slice, index } => format!("{}[{}]", operand(slice), show(index)),
            Binary { op, lhs, rhs } => {
                let left = operand(lhs);
                let right = operand(rhs);
                let op_str = match op {
                    BinOp::Min => return format!("min({left}, {right})"),
                    BinOp::Max => return format!("max({left}, {right})"),
                    BinOp::Add => "+",
                    BinOp::Sub => "-",
                    BinOp::Mul => "*",
                    BinOp::Div => "/",
                    BinOp::Rem => "%",
                    BinOp::BitAnd => "&",
                    BinOp::BitOr => "|",
                    BinOp::BitXor => "^",
                };

                format!("{left} {op_str} {right}")
            }
            Unary { op, expr } => {
                let symbol = match op {
                    UnaryOp::Not => "!",
                    UnaryOp::Neg => "-",
                };
                format!("{symbol}{}", operand(expr))
            }
            If {
                cond,
                then_expr,
                else_expr,
            } => format!(
                "if {} {{ {} }} else {{ {} }}",
                cond.display_with(show),
                show(then_expr),
                show(else_expr)
            ),
            Memory { op, ptr } => {
                use crate::expression::MemoryOp::*;
                let p = show(ptr);
                match op {
                    Addr => format!("addr({p})"),
                    Alive => format!("alive(allocation({p}))"),
                    Base => format!("base(allocation({p}))"),
                    Size => format!("size(allocation({p}))"),
                    End => format!("end(allocation({p}))"),
                }
            }
            StrongRefCount { ptr, field_path } => {
                format!("strong_ref_count({}, {})", show(ptr), field_path.join("."))
            }
            RcOwnerCount { ptr, owner } => {
                format!("rc_owner_count({}, {})", show(ptr), names.definition(owner))
            }
            MethodCall {
                receiver,
                method,
                args,
            } => format!(
                "{}.{}({})",
                operand(receiver),
                names.definition(method),
                args.iter().map(show).collect::<Vec<_>>().join(", ")
            ),
            Unknown => "Unknown".into(),
        }
    }
}

impl<T: Display, D, R: Display> PropertyArg<T, D, R> {
    pub fn render(&self, names: &impl Names<D>) -> String {
        match self {
            Self::Ty(t) => t.to_string(),
            Self::Expr(e) => e.render(names),
            Self::ForEach(e) => format!("iter({})", e.render(names)),
            Self::Predicates(preds) => preds
                .iter()
                .map(|p| p.display_with(|e| e.render(names)))
                .collect::<Vec<_>>()
                .join(" && "),
            Self::Ident(s) => s.clone(),
            Self::Bool(name, value) => format!("{name} = {value}"),
            Self::Region(r) => r.to_string(),
        }
    }
}

impl<T: Copy + Display, D: Copy, R: Copy + Display> Property<T, D, R> {
    fn rendered_args(&self, names: &impl Names<D>) -> Vec<String> {
        self.report_args(|e| e.render(names), |a| a.render(names))
    }
    pub fn display_for_report(&self, names: &impl Names<D>) -> String {
        if let Some(origin) = self.origin() {
            return format!("{}({})", origin.name, origin.args.join(", "));
        }
        self.format_call(&self.rendered_args(names))
    }
    /// Include contract roles and preserve nested boolean calls.
    pub fn contract_call(&self, names: &impl Names<D>) -> String {
        let prefix = match self.contract_kind() {
            ContractKind::Precond => "",
            ContractKind::Hazard => "[hazard] ",
            ContractKind::Option_ => "[option] ",
            ContractKind::Postcond => "[postcond] ",
        };
        if self.origin().is_some() {
            return format!("{prefix}{}", self.display_for_report(names));
        }
        let (tag, parts) = match self {
            Self::Atom(atom) => {
                let args = self.rendered_args(names);
                let call = match (atom.kind, args.as_slice()) {
                    (PropertyKind::SubsliceTransmute, [src, dst]) => {
                        format!("SubsliceTransmute([{src}], [{dst}])")
                    }
                    (PropertyKind::Alive, [ptr, lt]) => {
                        format!("Alive({ptr}, '{})", lt.trim_start_matches('\''))
                    }
                    (kind, []) => format!("{kind:?}()"),
                    _ => self.format_call(&args),
                };
                return format!("{prefix}{call}");
            }
            Self::And(a) => ("And", &a.conjuncts),
            Self::Or(o) => ("Or", &o.disjuncts),
        };
        let calls = parts
            .iter()
            .map(|child| child.contract_call(names))
            .collect::<Vec<_>>();
        format!("{tag}({})", calls.join(", "))
    }
}
