#![allow(clippy::bool_assert_comparison)]
use fs4::fs_std::FileExt;
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::Command;

fn project_path(dir: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join(dir)
}

/// Count `  Path [` lines inside a function's output block.
fn path_count_for(output: &str, fn_name: &str) -> usize {
    let header = format!("Function: \"{}\":", fn_name);
    let mut in_block = false;
    let mut count = 0;
    for line in output.lines() {
        if line.contains(&header) {
            in_block = true;
            continue;
        }
        if in_block {
            if line.contains("Function:") {
                break;
            }
            if line.trim().starts_with("Path [") {
                count += 1;
            }
        }
    }
    count
}

struct LockGuard {
    // Held for its flock; dropped (fd closed) when the guard goes out of scope.
    _file: std::fs::File,
}

impl LockGuard {
    fn new(path: PathBuf) -> Self {
        // A per-fixture lock keyed by the fixture path, kept in the system temp
        // dir and never deleted.  Deleting it would open the classic
        // inode-switch race: a waiter holds a lock on the (now-unlinked) inode
        // while a newcomer creates and locks a fresh inode, so both proceed.
        let lock_name = format!("rapx-test-{:016x}.lock", hash_path(&path));
        let lock_path = std::env::temp_dir().join(lock_name);
        let file = std::fs::File::options()
            .create(true)
            .write(true)
            .open(&lock_path)
            .expect("Failed to open lock file");
        file.lock_exclusive().expect("Failed to acquire lock");
        Self { _file: file }
    }
}

fn hash_path(path: &Path) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    path.hash(&mut hasher);
    hasher.finish()
}

#[inline(always)]
fn run_with_args(dir: &str, args: &[&str]) -> String {
    let project_path = project_path(dir);
    let _lock = LockGuard::new(project_path.join(".rapx-test.lock"));

    let mut command = cargo_rapx_command();
    command.env("CARGO_TERM_COLOR", "never");
    if args.first() == Some(&"verify") && !args.contains(&"--path-limit") {
        if let Ok(limit) = std::env::var("VERIFY_PATH_LIMIT") {
            let separator = args
                .iter()
                .position(|arg| *arg == "--")
                .unwrap_or(args.len());
            command.args(&args[..separator]);
            command.arg("--path-limit").arg(&limit);
            command.args(&args[separator..]);
        } else {
            command.args(args);
        }
    } else {
        command.args(args);
    }
    let output = command
        .current_dir(&project_path)
        .output()
        .expect("Failed to execute cargo rapx");

    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    assert_no_parse_error(&stderr);
    stderr
}

/// Every test case runs through `run_with_args`; a RAPx attribute that fails to
/// parse is only logged and then silently dropped, which would otherwise let a
/// regression (like a broken `#[rapx::invariant(...)]`) go unnoticed while the
/// function still verifies as SOUND. Fail hard here instead.
fn assert_no_parse_error(output: &str) {
    for pattern in [
        "Failed to parse RAPx",
        "contract expression not supported by grammar",
        "contract predicate not supported by grammar",
        "contract place not parseable",
    ] {
        assert!(
            !output.contains(pattern),
            "RAPx contract parse error detected ({pattern}):\n{output}"
        );
    }
}

fn cargo_rapx_command() -> Command {
    if let Some(path) = option_env!("CARGO_BIN_EXE_cargo-rapx") {
        let path = PathBuf::from(path);
        let mut command = Command::new(&path);
        command.arg("rapx");
        prepend_local_bin_to_path(&mut command, path.parent());
        return command;
    }

    let mut command = Command::new("cargo");
    command.arg("rapx");
    command
}

fn prepend_local_bin_to_path(command: &mut Command, cargo_rapx_dir: Option<&Path>) {
    let local_rapx_dir = option_env!("CARGO_BIN_EXE_rapx")
        .and_then(|path| PathBuf::from(path).parent().map(Path::to_path_buf))
        .or_else(|| cargo_rapx_dir.map(Path::to_path_buf));
    let Some(local_rapx_dir) = local_rapx_dir else {
        return;
    };

    let mut paths = vec![local_rapx_dir];
    if let Some(path) = std::env::var_os("PATH") {
        paths.extend(std::env::split_paths(&path));
    }
    if let Ok(path) = std::env::join_paths(paths) {
        command.env("PATH", OsString::from(path));
    }
}

fn assert_contain(output: &str, pattern: &str) {
    assert!(
        output.contains(pattern),
        "Missing pattern:\n{}\nFull output:\n{}",
        pattern,
        output
    );
}

fn assert_not_contain(output: &str, pattern: &str) {
    assert!(
        !output.contains(pattern),
        "Unexpected pattern:\n{}\nFull output:\n{}",
        pattern,
        output
    );
}

fn assert_unproved_exclusive(output: &str, function: &str, allowed: &[&str]) {
    assert_unproved_exclusive_with_result(output, function, allowed, "UNSOUND");
}

/// Assert that `function` is UNSOUND and that `property` is unproved
/// (`Failed`/`Unknown`, in plain, `[hazard]`, or `[option]` form). Unlike
/// [`assert_unproved_exclusive`], it does NOT require that *only* `property`
/// fails — the failing set may cascade (e.g. an unannotated raw-pointer field
/// fails `NonNull`/`ValidPtr`/`Align`/`Alias` together), so the test pins only
/// the primary signal.
fn assert_unproved(output: &str, function: &str, property: &str) {
    assert_contain(output, &format!("function: {function}"));
    let block = extract_block_after(output, &format!("function: {function}"));
    assert_property_failed(&block, property, function);
    assert_contain(block, "result: UNSOUND");
}

/// Assert `property` appears as `Failed`/`Unknown` in `block`, matching the
/// plain, `[hazard]`-prefixed, and `[option]`-prefixed report forms.
fn assert_property_failed(block: &str, property: &str, function: &str) {
    let matches_plain = block.contains(&format!("{property} | Failed"))
        || block.contains(&format!("{property} | Unknown"));
    let matches_with_args = block.lines().any(|line| {
        line.contains(&format!("{property}("))
            && (line.contains(" | Failed") || line.contains(" | Unknown"))
    });
    let matches_hazard = block.contains(&format!("[hazard] {property} | Failed"))
        || block.contains(&format!("[hazard] {property} | Unknown"));
    let matches_option = block.contains(&format!("[option] {property} | Failed"))
        || block.contains(&format!("[option] {property} | Unknown"));
    assert!(
        matches_plain || matches_with_args || matches_hazard || matches_option,
        "Expected {property} | Failed/Unknown for {function}\nBlock:\n{block}"
    );
}

fn assert_function_result(output: &str, function: &str, result_pat: &str) {
    assert_contain(output, &format!("function: {function}"));
    let block = extract_block_after(output, &format!("function: {function}"));
    assert!(
        block.contains(&format!("result: {result_pat}")),
        "Expected result: {result_pat} for {function}\nBlock:\n{block}"
    );
}

fn assert_successful_verdict(output: &str, function: &str) {
    assert_contain(output, &format!("function: {function}"));
    let block = extract_block_after(output, &format!("function: {function}"));
    assert!(
        block.contains("result: SOUND") || block.contains("result: LIKELY SOUND"),
        "Expected SOUND or LIKELY SOUND for {function}\nBlock:\n{block}"
    );
}

/// Like assert_unproved_exclusive but expects a different result string (e.g. "HAZARD").
fn assert_unproved_exclusive_with_result(
    output: &str,
    function: &str,
    allowed: &[&str],
    result_pat: &str,
) {
    assert_contain(output, &format!("function: {function}"));
    let block = extract_block_after(output, &format!("function: {function}"));

    // At least the primary (first) property must appear as Failed/Unknown.
    // Hazard properties are printed with a [hazard] prefix; match either form.
    if let Some(primary) = allowed.first() {
        assert_property_failed(&block, primary, function);
    }

    // No property outside the allowed set may appear as Failed/Unknown.
    let mut actual: Vec<&str> = Vec::new();
    for line in block.lines() {
        for sfx in ["| Failed", "| Unknown"] {
            let Some(idx) = line.find(sfx) else { continue };
            // Skip [option] and [hazard] lines — they don't count as unproved preconditions.
            let prefix = line[..idx].trim_end();
            if prefix.contains("[hazard]") || prefix.contains("[option]") {
                continue;
            }
            let prop = prefix.rsplit(' ').next().unwrap_or("");
            if !prop.is_empty() && prop != "Unknown" {
                actual.push(prop);
            }
        }
    }
    actual.sort();
    actual.dedup();
    let unexpected: Vec<_> = actual.iter().filter(|p| !allowed.contains(p)).collect();
    assert!(
        unexpected.is_empty(),
        "Unexpected Failed/Unknown for {function}: {unexpected:?}\nAllowed: {allowed:?}\nBlock:\n{block}"
    );
    assert_contain(block, &format!("result: {result_pat}"));
}

const VERIFY_SUMMARY: &str = "[rapx::verify] Summary for ";

fn extract_block_after<'a>(text: &'a str, marker: &str) -> &'a str {
    let Some(pos) = text.match_indices(marker).find_map(|(pos, _)| {
        let after = &text[pos + marker.len()..];
        after
            .split('\n')
            .next()
            .is_some_and(|tail| tail.trim().is_empty())
            .then_some(pos)
    }) else {
        return "";
    };
    let rest = &text[pos + marker.len()..];
    let rest = rest
        .split_once(VERIFY_SUMMARY)
        .map_or(rest, |(block, _)| block);
    match rest.find("function: ") {
        Some(end) => &rest[..end],
        None => rest,
    }
}

const CMD_CHECK_UAF: &[&str] = &["check", "-f"];
const CMD_CHECK_MEMLEAK: &[&str] = &["check", "-m"];
const CMD_ANALYZE_ALIAS: &[&str] = &["analyze", "alias"];
const CMD_ANALYZE_ALIAS_MFP: &[&str] = &["analyze", "alias", "--strategy", "mfp"];
const CMD_ANALYZE_HEAPOWNER: &[&str] = &["analyze", "heapowner"];
const CMD_ANALYZE_PATHS: &[&str] = &["analyze", "paths"];
const CMD_ANALYZE_PATHS_REPEAT_1: &[&str] = &["analyze", "paths", "--postfix-repeat", "1"];
const CMD_ANALYZE_PATHS_REPEAT_2: &[&str] = &["analyze", "paths", "--postfix-repeat", "2"];
const CMD_ANALYZE_SAFETYFLOW: &[&str] = &["analyze", "safetyflow"];
const CMD_ANALYZE_CALLGRAPH: &[&str] = &["analyze", "callgraph"];
const CMD_ANALYZE_ADG: &[&str] = &["analyze", "adg", "--dump", "api_graph.yml"];
const CMD_VERIFY_SCAN: &[&str] = &["verify", "--mode", "scan", "--aggressive"];

// ── Verify backend ──────────────────────────────────────────────
const CMD_VERIFY_TARGETED: &[&str] = &["verify", "--mode", "targeted", "--aggressive"];
const CMD_VERIFY_REPEAT_0: &[&str] = &[
    "verify",
    "--mode",
    "targeted",
    "--postfix-repeat",
    "0",
    "--aggressive",
];
const CMD_VERIFY_REPEAT_1: &[&str] = &[
    "verify",
    "--mode",
    "targeted",
    "--postfix-repeat",
    "1",
    "--aggressive",
];
const CMD_VERIFY_REPEAT_2: &[&str] = &[
    "verify",
    "--mode",
    "targeted",
    "--postfix-repeat",
    "2",
    "--aggressive",
];

macro_rules! verify_sound {
    ($dir:literal, $func:literal) => {{
        let output = $crate::run_with_args($dir, CMD_VERIFY_TARGETED);
        $crate::assert_successful_verdict(&output, $func);
    }};
}

macro_rules! verify_unsound {
    ($dir:literal, $func:literal, $prop:literal) => {{
        let output = $crate::run_with_args($dir, CMD_VERIFY_TARGETED);
        $crate::assert_unproved_exclusive(&output, $func, &[$prop]);
    }};
}

macro_rules! sound_tests {
    ($($name:ident: $dir:literal => $func:literal),* $(,)?) => {
        $(
            #[test]
            fn $name() {
                verify_sound!($dir, $func);
            }
        )*
    };
}

macro_rules! unsound_tests {
    ($($name:ident: $dir:literal => $func:literal => $prop:literal),* $(,)?) => {
        $(
            #[test]
            fn $name() {
                verify_unsound!($dir, $func, $prop);
            }
        )*
    };
}

/// Declare one test per entry that runs `verify` once on `dir` and asserts
/// every listed function's checked paths pass. Use for a fixture holding several sound
/// functions, so it is verified once instead of once per function.
macro_rules! sound_tests_multi {
    ($($name:ident: $dir:literal => [$($func:literal),+ $(,)?]),+ $(,)?) => {
        $(
            #[test]
            fn $name() {
                let output = $crate::run_with_args($dir, CMD_VERIFY_TARGETED);
                $(
                    $crate::assert_successful_verdict(&output, $func);
                )+
            }
        )+
    };
}

/// Declare one test per entry that runs `verify` once on `dir` and asserts
/// every listed function is UNSOUND with the given property as its only
/// unproved one. Use for a fixture holding several unsound functions sharing
/// one property.
macro_rules! unsound_tests_multi {
    ($($name:ident: $dir:literal => [$($func:literal => $prop:literal),+ $(,)?]),+ $(,)?) => {
        $(
            #[test]
            fn $name() {
                let output = $crate::run_with_args($dir, CMD_VERIFY_TARGETED);
                $(
                    $crate::assert_unproved_exclusive(&output, $func, &[$prop]);
                )+
            }
        )+
    };
}

macro_rules! verify_unsound_hazard {
    ($dir:literal, $func:literal, $prop:literal) => {{
        let output = $crate::run_with_args($dir, CMD_VERIFY_TARGETED);
        $crate::assert_unproved_exclusive_with_result(&output, $func, &[$prop], "UNSOUND");
    }};
}

macro_rules! unsound_hazard_tests {
    ($($name:ident: $dir:literal => $func:literal => $prop:literal),* $(,)?) => {
        $(
            #[test]
            fn $name() {
                verify_unsound_hazard!($dir, $func, $prop);
            }
        )*
    };
}

/// Declare many UNSOUND tests that pin only the *primary* property. Unlike
/// [`unsound_tests!`], which requires the given property to be the *only*
/// unproved one, this only asserts the property fails (the failing set may
/// cascade, e.g. an unannotated raw-pointer field fails `NonNull`/`ValidPtr`/
/// `Align`/`Alias` together).
macro_rules! unsound_weak_tests {
    ($($name:ident: $dir:literal => $func:literal => $prop:literal),* $(,)?) => {
        $(
            #[test]
            fn $name() {
                let output = $crate::run_with_args($dir, CMD_VERIFY_TARGETED);
                $crate::assert_unproved(&output, $func, $prop);
            }
        )*
    };
}

macro_rules! check_contain_test {
    ($name:ident, $dir:literal, $cmd:ident, $pattern:literal) => {
        #[test]
        fn $name() {
            let output = run_with_args($dir, $cmd);
            assert_contain(&output, $pattern);
        }
    };
}

macro_rules! check_not_contain_test {
    ($name:ident, $dir:literal, $cmd:ident, $pattern:literal) => {
        #[test]
        fn $name() {
            let output = run_with_args($dir, $cmd);
            assert_not_contain(&output, $pattern);
        }
    };
}

include!("suites/check.rs");
include!("suites/analyze.rs");
include!("suites/verify_units.rs");
include!("suites/verify_units/regressions.rs");
include!("suites/verify_units/align.rs");
include!("suites/verify_units/allocated.rs");
include!("suites/verify_units/pointer_validity.rs");
include!("suites/verify_units/inbound.rs");
include!("suites/verify_units/init.rs");
include!("suites/verify_units/validnum.rs");
include!("suites/verify_units/typed.rs");
include!("suites/verify_units/alive.rs");
include!("suites/verify_units/alias.rs");
include!("suites/verify_units/nonoverlap.rs");
include!("suites/verify_units/layout.rs");
include!("suites/verify_units/strings.rs");
include!("suites/verify_units/mir_and_calls.rs");
include!("suites/verify_units/loop_repeat.rs");
include!("suites/verify_units/recursive.rs");
include!("suites/verify_units/contracts_and_calls.rs");
include!("suites/verify_units/ensures.rs");
include!("suites/verify_units/target_selection.rs");
include!("suites/verify_units/thread_safe.rs");
include!("suites/loop_annotations.rs");
include!("suites/verify_cases.rs");
include!("suites/perf.rs");
include!("suites/deslopify.rs");

#[test]
fn std_contracts_valid() {
    let json = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("src/contract/assets/std-api-requires.json"),
    )
    .expect("failed to read contracts JSON");
    let db: std::collections::HashMap<String, Vec<serde_json::Value>> =
        serde_json::from_str(&json).expect("failed to parse contracts JSON");

    for (key, entries) in &db {
        for entry in entries {
            if entry.get("any").is_some() {
                assert!(
                    entry["any"].is_array(),
                    "{key}: any entry missing 'any' array"
                );
            } else {
                assert!(entry["tag"].is_string(), "{key}: missing or invalid tag");
                assert!(entry["args"].is_array(), "{key}: missing or invalid args");
            }
        }
    }
    assert!(!db.is_empty(), "contract database is empty");
}
