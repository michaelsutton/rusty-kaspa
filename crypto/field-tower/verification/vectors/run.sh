#!/usr/bin/env bash
# Checks results of the Rust code against the Lean definitions, and its charges against the proven bounds. Needs `lake build` first.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
file=$(mktemp)
trap 'rm -f -- "$file"' EXIT
# CARGO_FLAGS can add flags, for example --ignore-rust-version.
VECTORS=$file cargo test --release ${CARGO_FLAGS:-} -p kaspa-txscript --test reduce_vectors -- --ignored
lake env lean --run vectors/CheckVectors.lean "$file"
