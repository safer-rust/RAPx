mod analyze;
mod audit;
mod check;
pub mod help;

use clap::{Args, Subcommand};

pub use crate::verify::config::{PostfixRepeat, VerifyConfig, VerifyMode};
pub use analyze::*;
pub use audit::*;
pub use check::*;

/// Select checks for `cargo rapx deslopify`.
#[derive(Args, Debug, Clone)]
pub struct DeslopifyArgs {
    /// Report struct fields that are never read.
    #[arg(long, short = 'f')]
    pub field: bool,
    /// Report unused crate-local functions and methods.
    #[arg(long = "fn")]
    pub function: bool,
    /// Report function parameters that are never read.
    #[arg(long, short = 'p')]
    pub param: bool,
    /// Report provably unreachable MIR blocks.
    #[arg(long, short = 'b')]
    pub bogus: bool,
    #[command(flatten)]
    pub filter: crate::target_filter::TargetFilterArgs,
}

/// Accept the documented single-dash spellings alongside normal long flags.
pub fn normalize_deslopify_flags(args: &mut [String]) {
    for arg in args {
        *arg = match arg.as_str() {
            "-field" => "--field".to_string(),
            "-fn" => "--fn".to_string(),
            "-param" => "--param".to_string(),
            "-bogus" => "--bogus".to_string(),
            _ => continue,
        };
    }
}

#[derive(Args, Debug, Clone)]
pub struct RapxArgs {
    #[command(subcommand)]
    pub command: Commands,
    #[arg(long, help = "specify the timeout seconds in running rapx")]
    pub timeout: Option<u64>,
    #[arg(long, help = "specify the tested package in the workspace")]
    pub test_crate: Option<String>,
}

// NOTE: docstring is automatically used to generate help messages,
// so please use it to explain the command instead of `help` attribute in `arg` macro.
#[derive(Debug, Clone, Subcommand)]
pub enum Commands {
    /// perform various analyses on the crate, e.g., alias analysis, callgraph generation
    #[command(arg_required_else_help = true)]
    Analyze {
        #[command(subcommand)]
        kind: AnalysisKind,
    },
    /// check potential vulnerabilities in the crate,
    /// e.g., use-after-free, memory leak
    Check(CheckArgs),
    /// detect code optimization opportunities
    Opt,
    /// verify annotated functions in the crate, e.g., identify `#[rapx::verify]` targets
    Verify(VerifyConfig),
    /// audit safety and documentation metrics on the crate, e.g., safety documentation coverage
    Audit(AuditArgs),
    /// Find redundant fields, functions, parameters, and unreachable MIR blocks.
    Deslopify(DeslopifyArgs),
}

impl RapxArgs {
    pub fn init_env(&self) {
        let Commands::Check(CheckArgs {
            uaf: Some(level), ..
        }) = &self.command
        else {
            return;
        };
        unsafe {
            std::env::set_var("MOP", level.to_string());
        }
    }
}
