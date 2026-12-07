use clap::Args;

/// Arguments for the `audit` command.
#[derive(Debug, Clone, Args)]
pub struct AuditArgs {
    /// explicitly select `# Safety` documentation coverage (the default)
    #[arg(short = 's', long = "safety-doc")]
    pub safety_doc: bool,
    #[command(flatten)]
    pub filter: crate::target_filter::TargetFilterArgs,
}
