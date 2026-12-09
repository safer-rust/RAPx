use crate::audit::safety_doc::model::{AuditSummary, SummaryStats};
use std::fmt::Write;

#[derive(Clone, Copy)]
enum Align {
    Left,
    Right,
}

/// Log the safety documentation audit summary in column-aligned Markdown format:
/// - Overall summary and breakdown tables via `rap_info!`
/// - Missing `# Safety` API list via `rap_warn!` when any entries are missing
pub fn output_console(summary: &AuditSummary<'_>) {
    let mut out = String::new();

    let overall = &summary.overall;
    let pub_stats = &summary.public;
    let priv_stats = &summary.private;

    let _ = writeln!(
        out,
        "# Safety Documentation Audit: `{}`\n",
        summary.crate_name
    );
    let _ = writeln!(out, "- Total Unsafe APIs: {}", overall.total);
    let _ = writeln!(
        out,
        "- Overall `# Safety` Coverage: {:.1}% ({}/{})",
        overall.safety_coverage_pct(),
        overall.has_safety,
        overall.total
    );
    let _ = writeln!(
        out,
        "- Public Coverage: {:.1}% ({}/{})",
        pub_stats.safety_coverage_pct(),
        pub_stats.has_safety,
        pub_stats.total
    );
    let _ = writeln!(
        out,
        "- Private Coverage: {:.1}% ({}/{})\n",
        priv_stats.safety_coverage_pct(),
        priv_stats.has_safety,
        priv_stats.total
    );

    const STATS_ALIGNS: [Align; 6] = [
        Align::Left,
        Align::Right,
        Align::Right,
        Align::Right,
        Align::Right,
        Align::Right,
    ];

    // 1. Summary by Visibility
    let _ = writeln!(out, "## Summary by Visibility\n");
    let vis_rows = vec![
        stats_row("All", overall),
        stats_row("pub", pub_stats),
        stats_row("private", priv_stats),
    ];
    write_table(
        &mut out,
        &[
            "Scope",
            "Total",
            "Has `# Safety`",
            "Missing `# Safety`",
            "No Doc",
            "Coverage",
        ],
        &STATS_ALIGNS,
        &vis_rows,
    );
    let _ = writeln!(out);

    // 2. Breakdown by Unsafe API Kind
    let _ = writeln!(out, "## Breakdown by Unsafe API Kind\n");
    let mut kind_rows: Vec<Vec<String>> = summary
        .by_kind
        .iter()
        .filter(|(_, group)| group.stats.total > 0)
        .map(|(kind, group)| stats_row(&format!("`{}`", kind.label()), &group.stats))
        .collect();
    if kind_rows.is_empty() {
        kind_rows.push(vec![
            "*(none)*".to_string(),
            "0".to_string(),
            "0".to_string(),
            "0".to_string(),
            "0".to_string(),
            "100.0%".to_string(),
        ]);
    }
    write_table(
        &mut out,
        &[
            "API Kind",
            "Total",
            "Has `# Safety`",
            "Missing `# Safety`",
            "No Doc",
            "Coverage",
        ],
        &STATS_ALIGNS,
        &kind_rows,
    );
    let _ = writeln!(out);

    // 3. Breakdown by Module
    let _ = writeln!(out, "## Breakdown by Module\n");
    if summary.by_module.is_empty() {
        let _ = writeln!(out, "_No unsafe APIs found._\n");
    } else {
        let module_rows: Vec<Vec<String>> = summary
            .by_module
            .iter()
            .map(|module| stats_row(&format!("`{}`", escape_md_cell(module.name)), &module.stats))
            .collect();
        write_table(
            &mut out,
            &[
                "Module",
                "Total",
                "Has `# Safety`",
                "Missing `# Safety`",
                "No Doc",
                "Coverage",
            ],
            &STATS_ALIGNS,
            &module_rows,
        );
        let _ = writeln!(out);
    }

    // 4. Missing `# Safety` Documentation List
    if summary.missing.is_empty() {
        let _ = writeln!(out, "## Missing `# Safety` Documentation (0)\n");
        let _ = writeln!(out, "All unsafe APIs have `# Safety` documentation.");
        rap_info!("\n{out}");
    } else {
        rap_info!("\n{out}");

        let mut warn_out = String::new();
        let _ = writeln!(
            warn_out,
            "## Missing `# Safety` Documentation in `{}` ({})\n",
            summary.crate_name,
            summary.missing.len()
        );
        let missing_rows: Vec<Vec<String>> = summary
            .missing
            .iter()
            .map(|entry| {
                vec![
                    format!("`{}`", entry.visibility.label()),
                    format!("`{}`", entry.kind.label()),
                    format!("`{}`", escape_md_cell(&entry.def_path)),
                    entry.status.label().to_string(),
                    format!("`{}`", escape_md_cell(&entry.location)),
                ]
            })
            .collect();
        write_table(
            &mut warn_out,
            &["Visibility", "Kind", "API", "Status", "Location"],
            &[
                Align::Left,
                Align::Left,
                Align::Left,
                Align::Left,
                Align::Left,
            ],
            &missing_rows,
        );
        rap_warn!("\n{warn_out}");
    }
}

fn stats_row(label: &str, stats: &SummaryStats) -> Vec<String> {
    vec![
        label.to_string(),
        stats.total.to_string(),
        stats.has_safety.to_string(),
        stats.doc_without_safety.to_string(),
        stats.no_doc.to_string(),
        format!("{:.1}%", stats.safety_coverage_pct()),
    ]
}

fn write_table(out: &mut String, headers: &[&str], aligns: &[Align], rows: &[Vec<String>]) {
    let cols = headers.len();
    let mut widths: Vec<usize> = headers.iter().map(|h| h.chars().count().max(3)).collect();
    for row in rows {
        for (i, cell) in row.iter().enumerate().take(cols) {
            widths[i] = widths[i].max(cell.chars().count());
        }
    }

    // Header row
    out.push('|');
    for (i, h) in headers.iter().enumerate() {
        let _ = write!(out, " {:<w$} |", h, w = widths[i]);
    }
    out.push('\n');

    // Separator row
    out.push('|');
    for (i, align) in aligns.iter().enumerate().take(cols) {
        match align {
            Align::Left => {
                let _ = write!(out, " {} |", "-".repeat(widths[i]));
            }
            Align::Right => {
                let _ = write!(
                    out,
                    " {}: |",
                    "-".repeat(widths[i].saturating_sub(1).max(2))
                );
            }
        }
    }
    out.push('\n');

    // Data rows
    for row in rows {
        out.push('|');
        for (i, align) in aligns.iter().enumerate().take(cols) {
            let cell = row.get(i).map(String::as_str).unwrap_or("");
            match align {
                Align::Left => {
                    let _ = write!(out, " {:<w$} |", cell, w = widths[i]);
                }
                Align::Right => {
                    let _ = write!(out, " {:>w$} |", cell, w = widths[i]);
                }
            }
        }
        out.push('\n');
    }
}

fn escape_md_cell(s: &str) -> String {
    s.replace('|', "\\|").replace('\n', " ")
}
