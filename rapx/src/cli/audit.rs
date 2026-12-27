use clap::Args;

/// Arguments for the `audit` command.
#[derive(Debug, Clone, Args)]
pub struct AuditArgs {
    /// Count API declarations and direct unsafe operations
    #[arg(long)]
    pub api_stats: bool,
    /// Check `# Safety` documentation coverage for unsafe APIs
    #[arg(short = 's', long = "safety-doc")]
    pub safety_doc: bool,
    #[command(flatten)]
    pub filter: crate::target_filter::TargetFilterArgs,
}
