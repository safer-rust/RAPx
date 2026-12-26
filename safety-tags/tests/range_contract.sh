#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
cargo +stable run --locked -q -p safety-tags --example kani_range > "$dir/check_range.rs"
kani "$dir/check_range.rs"
