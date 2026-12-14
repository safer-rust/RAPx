mod analyze;
mod audit;
mod check;
pub mod help;

use clap::{Args, Subcommand};

pub use crate::verify::config::{PostfixRepeat, VerifyConfig, VerifyMode};
pub use analyze::*;
pub use audit::*;
pub use check::*;

/// Select checks for `cargo rapx perf`.
#[derive(Args, Debug, Clone, Default)]
pub struct PerfArgs {
    /// Run only UTF-8 checks and group calls by verdict.
    #[arg(long = "encoding_checking")]
    pub encoding_checking: bool,
}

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
    /// Report unused private structs and single-field struct candidates.
    #[arg(long = "struct")]
    pub structure: bool,
    /// Report unsafe operations with equivalent safe APIs and no extra runtime checks.
    #[arg(long = "unsafe")]
    pub r#unsafe: bool,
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
            "-struct" => "--struct".to_string(),
            "-unsafe" => "--unsafe".to_string(),
            _ => continue,
        };
    }
}

#[derive(Args, Debug, Clone)]
pub struct RapxArgs {
    /// Enable aggressive analysis; verification continues without entry contracts.
    #[arg(long, global = true)]
    pub aggressive: bool,
    #[command(subcommand)]
    pub command: Commands,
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
    /// Audit unsafe APIs and their # Safety documentation
    Audit(AuditArgs),
    /// Check use-after-free, double-free, and memory leaks
    Check(CheckArgs),
    /// Find redundant code and unreachable blocks
    Deslopify(DeslopifyArgs),
    /// Find performance improvement opportunities
    Perf(PerfArgs),
    /// Verify safety obligations using contracts
    Verify(VerifyConfig),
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
