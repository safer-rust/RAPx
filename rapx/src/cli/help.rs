//! Help text and styling shared by the `rapx` and `cargo-rapx` commands.

use clap::builder::{
    Styles,
    styling::{Effects, Style},
};

pub const RAPX_LOGO: &str = color_print::cstr!(
    r#"                         <magenta>█ █</>
<cyan>██████   █████   ██████</>   <magenta>█</>
<cyan>██   ██ ██   ██  ██   ██</> <magenta>█ █</>
<cyan>██████  ███████  ██████</>
<cyan>██  ██  ██   ██  ██</>
<cyan>██   ██ ██   ██  ██</>
Rust Agentic Programming eXtensions"#
);

pub fn cargo_rapx_help_template() -> String {
    let heading = RAPX_STYLING.get_header();
    let interactive = styled_str("Interactive Mode", heading, true);
    let command_line = styled_str("Command Line", heading, true);
    let cargo_rapx = styled_str("cargo rapx", RAPX_STYLING.get_literal(), true);
    format!(
        "\
{{before-help}}{{usage-heading}}
  {interactive} (recommended)
    {cargo_rapx} (in a terminal)

  {command_line}
    {{usage}}

Run cargo rapx help [COMMAND] for commands and options.

Commands:
{{subcommands}}
"
    )
}

pub const RAPX_VERSION: &str = concat!(
    "version ",
    env!("CARGO_PKG_VERSION"),
    "\n",
    "developed by ",
    env!("CARGO_PKG_AUTHORS"),
);

pub const RAPX_STYLING: Styles = clap_cargo::style::CLAP_STYLING;

pub fn styled_str(s: &str, style: &Style, bold: bool) -> String {
    let style = if bold {
        // clap_cargo::style::LITERAL
        style.effects(Effects::BOLD)
    } else {
        *style
    };
    format!("\x1b[{}{}\x1b[0m", style.render(), s)
}

pub fn styled_cargo_rapx_usage() -> String {
    let style = RAPX_STYLING.get_literal();
    format!(
        "{} {}",
        styled_str("cargo rapx", style, true),
        styled_str("[OPTIONS] <COMMAND> [-- [CARGO_FLAGS]]", style, false)
    )
}

pub fn styled_rapx_usage() -> String {
    let style = RAPX_STYLING.get_literal();
    format!(
        "{} {} {}",
        styled_str("RAPXFLAGS=\"[OPTIONS] <COMMAND>\"", style, false),
        styled_str("rapx", style, true),
        styled_str("[RUSTFLAGS]", style, false)
    )
}
