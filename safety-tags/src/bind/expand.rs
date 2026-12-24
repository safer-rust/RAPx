//! Expand compound tags and derive one-way consequences from bundled rules.
use crate::{
    ArgKind, ContractKind, PropertyKind,
    compound::{
        CompoundArg, CompoundBody, CompoundSpec, SUBSUMPTION, USER_PROPERTIES, parse_compounds,
    },
    ir::{AtomProperty, Property, PropertyArg},
    spec,
};
use std::{
    collections::{HashMap, HashSet},
    sync::OnceLock,
};
use syn::{
    Expr,
    visit_mut::{self, VisitMut},
};

/// A namespace with optional per-crate overrides. Registration parses the
/// entire source before updating the table. Cycle checks include builtins.
#[derive(Clone, Debug)]
pub struct Registry(HashMap<String, CompoundSpec>);
impl Registry {
    pub fn builtins() -> &'static Self {
        static TABLE: OnceLock<Registry> = OnceLock::new();
        TABLE.get_or_init(|| {
            let mut registry = Self(HashMap::new());
            registry.insert_all(spec::compound::definitions());
            registry
                .register(USER_PROPERTIES)
                .expect("invalid user compound");
            registry
        })
    }
    pub fn register(&mut self, source: &str) -> syn::Result<usize> {
        let specs = parse_compounds(source)?;
        let count = specs.len();
        self.insert_all(specs);
        Ok(count)
    }
    fn insert_all(&mut self, specs: Vec<CompoundSpec>) {
        self.0
            .extend(specs.into_iter().map(|spec| (spec.name.clone(), spec)));
    }
    pub fn lookup(&self, name: &str) -> Option<&CompoundSpec> {
        self.0.get(name)
    }
    pub fn checked(&self, name: &str) -> Result<Option<&CompoundSpec>, String> {
        let Some(spec) = self.lookup(name) else {
            return Ok(None);
        };
        if let Some(path) = crate::compound::find_cycle_in(name, &self.0) {
            return Err(format!(
                "contract compound cycle detected: {}",
                path.join(" -> ")
            ));
        }
        Ok(Some(spec))
    }
}
/// Substitute compound formal parameters with the concrete call-site arguments inside
/// a literal expression (e.g. turn `size_of(T) * n` into `size_of(u32) * len`,
/// or `unwrap_if_some(p)` into `unwrap_if_some(head)`).
///
/// Only a bare single-segment path that exactly matches a formal parameter name
/// is replaced, so builtin function names (`size_of`), method names
/// (`len`) and field names are never rewritten.
struct Subst<'a> {
    params: &'a [String],
    args: &'a [Expr],
}

impl VisitMut for Subst<'_> {
    fn visit_expr_mut(&mut self, node: &mut Expr) {
        if let Expr::Path(path) = node
            && path.qself.is_none()
            && path.path.leading_colon.is_none()
            && path.path.segments.len() == 1
        {
            let ident = path.path.segments[0].ident.to_string();
            if let Some(i) = self.params.iter().position(|n| *n == ident)
                && let Some(arg) = self.args.get(i)
            {
                // The substituted argument comes from the call site and
                // never refers to this compound's formals, so stop recursing.
                *node = arg.clone();
                return;
            }
        }
        visit_mut::visit_expr_mut(self, node);
    }
}

/// Whether a compound parameter annotation matches a primitive argument role.
fn compound_param_ty_matches_arg_kind(def_ty: &str, kind: ArgKind) -> bool {
    matches!(
        (def_ty, kind),
        ("Ptr", ArgKind::Target)
            | ("Ty", ArgKind::Ty)
            | ("Expr", ArgKind::Expr)
            | ("Ident", ArgKind::Ident | ArgKind::Lifetime)
    )
}

impl CompoundSpec {
    // Reporting and binding must elide the same optional leaves and operands.
    fn resolve_args(
        &self,
        args: &[CompoundArg],
        exprs: &[Expr],
    ) -> Result<Option<Vec<Expr>>, String> {
        let mut resolved = Vec::with_capacity(args.len());
        for (idx, arg) in args.iter().enumerate() {
            match arg {
                CompoundArg::Param(i) => {
                    let Some(value) = exprs.get(*i) else {
                        // Omit a leaf like Size(T, 0) when T is omitted.
                        // Truncate only a trailing sequence of omitted parameters.
                        if args[idx..]
                            .iter()
                            .any(|a| !matches!(a,CompoundArg::Param(j) if *j>=exprs.len()))
                        {
                            return Ok(None);
                        }
                        break;
                    };
                    resolved.push(value.clone());
                }
                CompoundArg::Lit(text) => {
                    let mut value = syn::parse_str(text)
                        .map_err(|err| format!("invalid compound argument {text}: {err}"))?;
                    Subst {
                        params: &self.params,
                        args: exprs,
                    }
                    .visit_expr_mut(&mut value);
                    resolved.push(value);
                }
            }
        }
        Ok(Some(resolved))
    }

    fn render_body(
        &self,
        body: &CompoundBody,
        exprs: &[Expr],
        names: &[String],
        in_and: bool,
    ) -> Option<String> {
        match body {
            CompoundBody::Call { tag, args } => {
                let resolved = self.resolve_args(args, exprs).ok()??;
                let operands = args
                    .iter()
                    .zip(&resolved)
                    .map(|(arg, expr)| match arg {
                        CompoundArg::Param(i) => names[*i].clone(),
                        CompoundArg::Lit(_) => crate::compound::render_expr_src(expr),
                    })
                    .collect::<Vec<_>>();
                Some(format!("{tag}({})", operands.join(", ")))
            }
            CompoundBody::And(parts) | CompoundBody::Or(parts) => {
                let and = matches!(body, CompoundBody::And(_));
                let terms = parts
                    .iter()
                    .filter_map(|part| self.render_body(part, exprs, names, and))
                    .collect::<Vec<_>>();
                let text = terms.join(if and { " && " } else { " || " });
                match terms.len() {
                    0 => None,
                    1 => Some(text),
                    _ if in_and && !and => Some(format!("({text})")),
                    _ => Some(text),
                }
            }
        }
    }

    /// Preserve the outermost call and its instantiated one-level definition.
    pub fn attach_origin<T: Copy, D: Copy, R: Copy>(
        &self,
        props: &mut [Property<T, D, R>],
        args: &[Expr],
        display: impl Fn(&str, &Expr) -> String,
    ) {
        let names: Vec<_> = self
            .param_tys
            .iter()
            .zip(args)
            .map(|(role, arg)| display(role, arg))
            .collect();
        let meaning = self.render_body(&self.body, args, &names, false);
        for prop in props {
            prop.set_origin(self.name.clone(), names.clone(), meaning.clone());
        }
    }

    /// Bind leaf calls in the host scope. The caller checks the registry for cycles
    /// before resolving a leaf that may itself name a compound.
    pub fn expand<T: Copy, D: Copy, R: Copy>(
        &self,
        exprs: &[Expr],
        bind: impl Fn(&str, &[Expr]) -> Vec<Property<T, D, R>>,
        warn: impl Fn(String),
    ) -> Result<Vec<Property<T, D, R>>, String> {
        if !(self.required..=self.params.len()).contains(&exprs.len()) {
            let expected = if self.required == self.params.len() {
                self.required.to_string()
            } else {
                format!("{}-{}", self.required, self.params.len())
            };
            return Err(format!(
                "contract compound `{}` expects {expected} argument(s), got {}",
                self.name,
                exprs.len()
            ));
        }
        self.expand_body(&self.body, exprs, &bind, &warn)
    }

    fn expand_body<T: Copy, D: Copy, R: Copy>(
        &self,
        body: &CompoundBody,
        exprs: &[Expr],
        bind: &impl Fn(&str, &[Expr]) -> Vec<Property<T, D, R>>,
        warn: &impl Fn(String),
    ) -> Result<Vec<Property<T, D, R>>, String> {
        match body {
            CompoundBody::And(parts) | CompoundBody::Or(parts) => {
                let mut result = Vec::new();
                for part in parts {
                    let children = self.expand_body(part, exprs, bind, warn)?;
                    if matches!(body, CompoundBody::And(_)) {
                        result.extend(children)
                    } else if !children.is_empty() {
                        result.push(Property::conjunction(children))
                    }
                }
                if matches!(body, CompoundBody::Or(_)) {
                    Ok(vec![Property::new_or(result)])
                } else {
                    Ok(result)
                }
            }
            CompoundBody::Call { tag, args } => {
                if let Some(spec) = spec::find_spec(tag)
                    && spec.kind != PropertyKind::Unknown
                    && spec.accepts_arity(args.len())
                {
                    let form = spec.select_form(args.len(), |pos, role| match args[pos] {
                        CompoundArg::Param(i) => self.param_tys.get(i).is_none_or(|ty| {
                            ty.is_empty() || compound_param_ty_matches_arg_kind(ty, role)
                        }),
                        CompoundArg::Lit(_) => true,
                    });
                    if matches!(form, Err(spec::FormError::NoMatch)) {
                        warn(format!(
                            "contract compound type mismatch: `{tag}` expects one of {:?}, compound parameters {:?} have types {:?}",
                            spec.forms, self.params, self.param_tys
                        ));
                    }
                }
                let Some(resolved) = self.resolve_args(args, exprs)? else {
                    return Ok(Vec::new());
                };
                Ok(bind(tag, &resolved))
            }
        }
    }
}

/// Cached builtin subsumption map (see [`subsumption_closure`]).
fn builtin_subsumptions_map() -> &'static HashMap<String, CompoundSpec> {
    static BUILTIN: OnceLock<HashMap<String, CompoundSpec>> = OnceLock::new();
    BUILTIN.get_or_init(|| {
        parse_compounds(SUBSUMPTION)
            .expect("invalid bundled subsumption rules")
            .into_iter()
            .map(|c| (c.name.clone(), c))
            .collect()
    })
}

/// Apply the builtin subsumption rules to an asserted fact: a stronger
/// primitive also asserts its weaker consequences — a one-way weakening, unlike
/// the `≡` compound equivalences above.  The rules are declared declaratively
/// in `std-subsumption.rs` with the same `Name(params) { body }` syntax; the
/// head is an existing primitive tag and the body a pure conjunction of weaker
/// primitive calls whose parameters map positionally to the head's arguments
/// (e.g. `Init(p, T, n) ⇒ Typed(p, T)`).  Pointer-validity primitives
/// (`NonNull`/`Allocated`/`InBound`) are deliberately *not* implied: they are
/// orthogonal requirements stated explicitly by contracts.
///
/// Returns the *transitive closure* of the subsumption relation applied to
/// `atom`, deduplicated: each weaker consequence appears exactly once.
pub fn subsumption_closure<T: Copy, D: Copy, R: Copy>(
    atom: &AtomProperty<T, D, R>,
) -> Vec<AtomProperty<T, D, R>> {
    let Some(head_tag) = spec::tag_name_for_kind(atom.kind) else {
        return Vec::new();
    };

    // BFS over the subsumption graph, tracking `(tag, args)` pairs at the
    // declared level, where `args` stay positionally relative to the original
    // `atom` (substitution keeps them as `Param(i)`/`Lit`).  `CompoundArg` is
    // `Eq + Hash`, so the pair is a valid dedup key.
    let mut out: Vec<AtomProperty<T, D, R>> = Vec::new();
    let mut seen: HashSet<(String, Vec<CompoundArg>)> = HashSet::new();
    let mut queue: Vec<(String, Vec<CompoundArg>)> = Vec::new();
    if let Some(spec) = builtin_subsumptions_map().get(head_tag) {
        queue.extend(flatten_subsumption_body(&spec.body));
    }
    let mut cursor = 0;
    while cursor < queue.len() {
        let (tag, args) = queue[cursor].clone();
        cursor += 1;
        if !seen.insert((tag.clone(), args.clone())) {
            continue;
        }
        if let Some(kind) = spec::find_spec(&tag).map(|s| s.kind)
            && let Some(resolved) = resolve_subsumption_args(&args, atom)
        {
            out.push(AtomProperty {
                kind,
                args: resolved,
                contract_kind: ContractKind::Precond,
                origin: None,
            });
        }
        // Enqueue this tag's own consequences, substituting its params with the
        // actual `args` passed to it (kept relative to `atom`).
        if let Some(spec) = builtin_subsumptions_map().get(&tag) {
            for (child_tag, child_args) in flatten_subsumption_body(&spec.body) {
                let substituted: Vec<CompoundArg> = child_args
                    .into_iter()
                    .map(|a| match a {
                        CompoundArg::Param(j) => args
                            .get(j)
                            .cloned()
                            .unwrap_or(CompoundArg::Lit(String::new())),
                        lit @ CompoundArg::Lit(_) => lit,
                    })
                    .collect();
                queue.push((child_tag, substituted));
            }
        }
    }
    out
}

/// Resolve a subsumption body's `(tag, args)` — whose `args` are `Param(i)`
/// indices into `atom`'s own arguments — into concrete `PropertyArg`s.
fn resolve_subsumption_args<T: Copy, D: Copy, R: Copy>(
    args: &[CompoundArg],
    atom: &AtomProperty<T, D, R>,
) -> Option<Vec<PropertyArg<T, D, R>>> {
    let mut resolved: Vec<PropertyArg<T, D, R>> = Vec::with_capacity(args.len());
    for a in args {
        match a {
            CompoundArg::Param(i) => {
                let pa = atom.args.get(*i)?;
                resolved.push(pa.clone())
            }
            CompoundArg::Lit(s) => {
                panic!("unsupported literal in bundled subsumption rule: {s}");
            }
        }
    }
    Some(resolved)
}

/// Flatten a subsumption body (a pure conjunction of primitive calls) into a
/// list of `(tag, args)` pairs.
fn flatten_subsumption_body(body: &CompoundBody) -> Vec<(String, Vec<CompoundArg>)> {
    match body {
        CompoundBody::And(parts) => parts.iter().flat_map(flatten_subsumption_body).collect(),
        CompoundBody::Call { tag, args } => vec![(tag.clone(), args.clone())],
        CompoundBody::Or(_) => {
            panic!("bundled subsumption rules require conjunctions")
        }
    }
}
