//! Render public call forms and internal obligations for diagnostics.
use super::{DEFAULT_COUNT, PropertyKind};

/// Render operands without interpreting placeholders inside an operand.
pub fn render_template(template: &str, args: &[String]) -> String {
    substitute(template, args)
}

fn substitute(template: &str, args: &[impl AsRef<str>]) -> String {
    let mut out = String::with_capacity(template.len());
    let mut rest = template;
    while let Some((prefix, tail)) = rest.split_once('{') {
        out.push_str(prefix);
        if let Some((position, suffix)) = tail.split_once('}')
            && let Ok(i) = position.parse::<usize>()
        {
            out.push_str(args.get(i).map(AsRef::as_ref).unwrap_or("_"));
            rest = suffix;
        } else {
            out.push('{');
            rest = tail;
        }
    }
    out.push_str(rest);
    out
}

impl PropertyKind {
    /// Format report notation for native checks and compiled address predicates.
    pub fn render_meaning(self, args: &[String]) -> String {
        let template = match (self, args) {
            (Self::Size, [_, keyword]) if keyword == "sized" => "size_of({0}) != 0",
            (Self::Size, [_, keyword]) if keyword == "unsized" => "dynamically_sized({0})",
            (Self::Alive, [_]) => "outlives({0}, return)",
            (Self::Alive | Self::Pinned, [ptr, lt]) => {
                return substitute(
                    self.definition().1,
                    &[ptr, &format!("'{}", lt.trim_start_matches('\''))],
                );
            }
            (Self::Allocated | Self::InBound, [ptr, ty, count, ..])
                if count.contains(" + ") || count.contains(" - ") || count.starts_with("if ") =>
            {
                return substitute(self.definition().1, &[ptr, ty, &format!("({count})")]);
            }
            (Self::Allocated, [_]) => "allocated({0})",
            (Self::Allocated, [_, _]) => "allocated({0}, size_of({1}))",
            (Self::ValidString, [_]) => "valid_utf8({0})",
            (Self::Alias, [_]) => "aliases_live_place({0})",
            (Self::InBound, [_]) => "in_bounds({0})",
            (Self::Typed, [_]) => "type_invariant(mem({0}))",
            (Self::Typed, [_, _]) => "type_invariant(mem({0}), {1})",
            (Self::Init, [_]) => "initialized({0}) && Typed({0})",
            (Self::Init | Self::InBound, [ptr, ty]) => {
                return substitute(self.definition().1, &[ptr, ty, &DEFAULT_COUNT.to_string()]);
            }
            (Self::NonOverlap, [_]) => "pairwise_disjoint({0})",
            (Self::NonOverlap, _) => {
                return render_template(self.definition().1, &[args.join(", ")]);
            }
            (Self::ValidNum, _) => return args.join(" && "),
            (Self::ContainNoType, [ty, excluded @ ..]) => {
                return excluded
                    .iter()
                    .map(|item| substitute(self.definition().1, &[ty, item]))
                    .collect::<Vec<_>>()
                    .join(" && ");
            }
            (Self::WriteAccess, _) => "!writable({0})",
            (Self::NonOverlapPrefix, [_, _]) => "pairwise_disjoint({0}[..{1}])",
            (Self::NonOverlapPrefix, [_, _, _]) => "disjoint({0}[..{1}], {0}[{2}])",
            (Self::IndicesInBound, [_, _, _]) => "forall i in {0}[..{2}]: index_in_bounds(i, {1})",
            _ => self.definition().1,
        };
        render_template(template, args)
    }
}
