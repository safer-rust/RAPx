use std::collections::BTreeMap;

/// Category of an unsafe API item collected during audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum UnsafeApiKind {
    UnsafeFn,
    UnsafeMethod,
    UnsafeTraitFn,
    UnsafeTrait,
}

impl UnsafeApiKind {
    pub const ALL: [UnsafeApiKind; 4] = [
        UnsafeApiKind::UnsafeFn,
        UnsafeApiKind::UnsafeMethod,
        UnsafeApiKind::UnsafeTraitFn,
        UnsafeApiKind::UnsafeTrait,
    ];

    pub const fn index(self) -> usize {
        match self {
            UnsafeApiKind::UnsafeFn => 0,
            UnsafeApiKind::UnsafeMethod => 1,
            UnsafeApiKind::UnsafeTraitFn => 2,
            UnsafeApiKind::UnsafeTrait => 3,
        }
    }

    pub fn label(self) -> &'static str {
        match self {
            UnsafeApiKind::UnsafeFn => "unsafe fn",
            UnsafeApiKind::UnsafeMethod => "unsafe method",
            UnsafeApiKind::UnsafeTraitFn => "unsafe trait fn",
            UnsafeApiKind::UnsafeTrait => "unsafe trait",
        }
    }
}

/// Visibility classification for an unsafe API item.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum VisibilityKind {
    Public,
    Private,
}

impl VisibilityKind {
    pub fn label(self) -> &'static str {
        match self {
            VisibilityKind::Public => "pub",
            VisibilityKind::Private => "private",
        }
    }
}

/// Safety documentation status for an unsafe API item.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DocStatus {
    /// Has `# Safety` section with content.
    HasSafetyDoc,
    /// Has doc comments, but lacks a `# Safety` section.
    DocWithoutSafety,
    /// Has no doc comments.
    NoDoc,
}

impl DocStatus {
    pub fn label(self) -> &'static str {
        match self {
            DocStatus::HasSafetyDoc => "Has `# Safety`",
            DocStatus::DocWithoutSafety => "Missing `# Safety`",
            DocStatus::NoDoc => "No Doc",
        }
    }
}

/// Single collected unsafe API item with its documentation audit result.
#[derive(Debug, Clone)]
pub struct UnsafeApiEntry {
    pub def_path: String,
    pub module_path: String,
    pub kind: UnsafeApiKind,
    pub visibility: VisibilityKind,
    pub status: DocStatus,
    pub location: String,
}

/// Aggregated counters for any slice of unsafe API entries.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SummaryStats {
    pub total: usize,
    pub has_safety: usize,
    pub doc_without_safety: usize,
    pub no_doc: usize,
}

impl SummaryStats {
    pub fn record(&mut self, status: DocStatus) {
        self.total += 1;
        match status {
            DocStatus::HasSafetyDoc => self.has_safety += 1,
            DocStatus::DocWithoutSafety => self.doc_without_safety += 1,
            DocStatus::NoDoc => self.no_doc += 1,
        }
    }

    pub fn missing_safety(&self) -> usize {
        self.doc_without_safety + self.no_doc
    }

    pub fn safety_coverage_pct(&self) -> f64 {
        if self.total == 0 {
            100.0
        } else {
            (self.has_safety as f64) * 100.0 / (self.total as f64)
        }
    }
}

#[derive(Debug, Clone)]
pub struct GroupSummary<'a> {
    pub name: &'a str,
    pub stats: SummaryStats,
}

/// Single-pass aggregated view over an `AuditReport`, borrowing crate/module names and entries.
#[derive(Debug, Clone)]
pub struct AuditSummary<'a> {
    pub crate_name: &'a str,
    pub overall: SummaryStats,
    pub public: SummaryStats,
    pub private: SummaryStats,
    pub by_kind: Vec<(UnsafeApiKind, GroupSummary<'a>)>,
    pub by_module: Vec<GroupSummary<'a>>,
    pub missing: Vec<&'a UnsafeApiEntry>,
}

/// Complete audit report for a crate.
#[derive(Debug, Clone)]
pub struct AuditReport {
    pub crate_name: String,
    pub entries: Vec<UnsafeApiEntry>,
}

impl AuditReport {
    /// Compute all summary statistics in a single pass over `self.entries` without cloning paths.
    pub fn summarize(&self) -> AuditSummary<'_> {
        let mut overall = SummaryStats::default();
        let mut public = SummaryStats::default();
        let mut private = SummaryStats::default();
        let mut kind_stats: [SummaryStats; 4] = Default::default();
        let mut module_map: BTreeMap<&str, SummaryStats> = BTreeMap::new();
        let mut missing = Vec::new();

        for entry in &self.entries {
            overall.record(entry.status);
            match entry.visibility {
                VisibilityKind::Public => public.record(entry.status),
                VisibilityKind::Private => private.record(entry.status),
            }
            kind_stats[entry.kind.index()].record(entry.status);
            module_map
                .entry(entry.module_path.as_str())
                .or_default()
                .record(entry.status);

            if !matches!(entry.status, DocStatus::HasSafetyDoc) {
                missing.push(entry);
            }
        }

        let by_kind = UnsafeApiKind::ALL
            .into_iter()
            .zip(kind_stats)
            .map(|(kind, stats)| {
                (
                    kind,
                    GroupSummary {
                        name: kind.label(),
                        stats,
                    },
                )
            })
            .collect();

        let mut by_module: Vec<GroupSummary<'_>> = module_map
            .into_iter()
            .map(|(name, stats)| GroupSummary { name, stats })
            .collect();
        by_module.sort_by(|a, b| {
            b.stats
                .missing_safety()
                .cmp(&a.stats.missing_safety())
                .then_with(|| b.stats.total.cmp(&a.stats.total))
                .then_with(|| a.name.cmp(b.name))
        });

        missing.sort_by(|a, b| {
            a.visibility
                .cmp(&b.visibility)
                .then_with(|| {
                    let rank = |s: DocStatus| match s {
                        DocStatus::NoDoc => 0,
                        DocStatus::DocWithoutSafety => 1,
                        DocStatus::HasSafetyDoc => 2,
                    };
                    rank(a.status).cmp(&rank(b.status))
                })
                .then_with(|| a.module_path.cmp(&b.module_path))
                .then_with(|| a.def_path.cmp(&b.def_path))
        });

        AuditSummary {
            crate_name: self.crate_name.as_str(),
            overall,
            public,
            private,
            by_kind,
            by_module,
            missing,
        }
    }
}
