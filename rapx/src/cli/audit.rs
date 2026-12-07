use clap::Args;

/// Arguments for the `audit` command.
#[derive(Debug, Clone, Args)]
#[command(arg_required_else_help = true)]
pub struct AuditArgs {
    /// audit `# Safety` documentation coverage for unsafe APIs and print a Markdown report
    #[arg(short = 's', long = "safety-doc")]
    pub safety_doc: bool,
}
