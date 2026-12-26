#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
if [ "$#" -eq 0 ]; then
    set -- kani verus
fi
for tool in "$@"; do
    case "$tool" in
        kani|verus) ;;
        *) echo "Expected kani or verus" >&2; exit 2 ;;
    esac
    cargo +stable run --locked -q -p safety-tags --example "${tool}_range" > "$dir/check_$tool.rs"
    "$tool" "$dir/check_$tool.rs"
done
