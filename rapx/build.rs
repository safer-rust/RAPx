fn main() {
    let sysroot = get_sysroot();
    emit_check_cfg("rapx_tool_attr_options");
    emit_check_cfg("rapx_intrinsic_enum");
    emit_check_cfg("rapx_error_output_in_output");
    emit_check_cfg("rapx_post_analysis_no_rigid_aliases");
    emit_check_cfg("rapx_mir_terminator_required");
    emit_check_cfg("rapx_ty_kind_ref");
    emit_check_cfg("rapx_mir_storage_alloc");
    emit_check_cfg("rapx_foreign_item_symbol_alias_option");

    emit_cfg(
        "rapx_tool_attr_options",
        rustc_src_contains_path(
            &sysroot,
            "compiler/rustc_attr_ir/src/attr.rs",
            "Tool { item:",
        ),
    );
    emit_cfg(
        "rapx_intrinsic_enum",
        rustc_src_contains_path(
            &sysroot,
            "compiler/rustc_middle/src/ty/intrinsic.rs",
            "pub enum Intrinsic {",
        ),
    );
    emit_cfg(
        "rapx_error_output_in_output",
        rustc_src_contains_path(
            &sysroot,
            "compiler/rustc_session/src/output.rs",
            "pub enum ErrorOutputType",
        ),
    );
    emit_cfg(
        "rapx_post_analysis_no_rigid_aliases",
        rustc_src_contains_path(
            &sysroot,
            "compiler/rustc_middle/src/ty/mod.rs",
            "pub fn post_analysis_no_rigid_aliases(",
        ),
    );
    emit_cfg(
        "rapx_mir_terminator_required",
        rustc_src_contains_path(
            &sysroot,
            "compiler/rustc_middle/src/mir/mod.rs",
            "pub terminator: Terminator<'tcx>",
        ),
    );
    emit_cfg(
        "rapx_ty_kind_ref",
        rustc_src_contains_path(
            &sysroot,
            "compiler/rustc_middle/src/ty/sty.rs",
            "pub fn kind_ref(self)",
        ),
    );
    emit_cfg(
        "rapx_mir_storage_alloc",
        rustc_src_contains_path(
            &sysroot,
            "compiler/rustc_middle/src/mir/syntax.rs",
            "StorageAlloc(Local)",
        ),
    );
    emit_cfg(
        "rapx_foreign_item_symbol_alias_option",
        rustc_src_contains_path(
            &sysroot,
            "compiler/rustc_middle/src/middle/codegen_fn_attrs.rs",
            "pub foreign_item_symbol_alias: Option<",
        ),
    );
}

fn emit_check_cfg(name: &str) {
    println!("cargo::rustc-check-cfg=cfg({name})");
}

fn emit_cfg(name: &str, condition: bool) {
    if condition {
        println!("cargo::rustc-cfg={name}");
    }
}

/// Check whether a specific file in the rustc source tree contains a string.
fn rustc_src_contains_path(sysroot: &str, relative_path: &str, needle: &str) -> bool {
    let path = format!("{sysroot}/lib/rustlib/rustc-src/rust/{relative_path}");
    println!("cargo::rerun-if-changed={path}");
    std::fs::read_to_string(path)
        .map(|s| s.contains(needle))
        .unwrap_or(false)
}

fn get_sysroot() -> String {
    use std::process::Command;
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string());
    Command::new(&rustc)
        .arg("--print")
        .arg("sysroot")
        .output()
        .ok()
        .and_then(|o| String::from_utf8(o.stdout).ok())
        .map(|s| s.trim().to_string())
        .unwrap_or_default()
}
