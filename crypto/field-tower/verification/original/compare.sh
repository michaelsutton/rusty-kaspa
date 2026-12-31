#!/usr/bin/env bash
# Compares this version with the original gate loop of commit 0524437 on random plans.
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../../.." && pwd -P)
baseline=0524437c313db960310ab0350fb61a252a3c8016
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
mkdir -p "$tmp/original/src" "$tmp/src"
if [[ -n ${ORIGINAL:-} ]]; then
    cp -- "$ORIGINAL"/*.rs "$tmp/original/src/"
else
    for file in $(git -C "$root" ls-tree --name-only "$baseline" crypto/field-tower/src/); do
        git -C "$root" show "$baseline:$file" >"$tmp/original/src/${file##*/}"
    done
fi
cat >"$tmp/original/Cargo.toml" <<'TOML'
[package]
name = "original"
version = "0.0.0"
edition = "2024"
[features]
residues = ["dep:ruint"]
[dependencies]
ruint = { version = "1", optional = true }
TOML
cat >"$tmp/Cargo.toml" <<TOML
[package]
name = "compare"
version = "0.0.0"
edition = "2024"
[workspace]
[dependencies]
original = { path = "original", features = ["residues"] }
changed = { path = "$tmp/changed", package = "changed", features = ["residues"] }
TOML
mkdir -p "$tmp/changed/src"
cp -- "$root"/crypto/field-tower/src/*.rs "$tmp/changed/src/"
sed 's/name = "original"/name = "changed"/' "$tmp/original/Cargo.toml" >"$tmp/changed/Cargo.toml"
cp -- "$root/crypto/field-tower/verification/original/compare.rs" "$tmp/src/main.rs"
CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$tmp/target} cargo run --release --manifest-path "$tmp/Cargo.toml"
