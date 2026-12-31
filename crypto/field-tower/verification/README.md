# Field tower arithmetic in Lean and Rust

The [Rust residue API](../src/residues.rs) accepts a modulus, a tower descriptor and two operands as byte slices. Verification covers construction and arithmetic through the canonical result bytes or the specified error. The [generic tower](../src/lib.rs) also supports other coefficient backends that meet the [arithmetic](aeneas/BaseSpec.lean) and [encoding](aeneas/CodecSpec.lean) contracts.

Txscript enables the crate’s `residues` feature. [Txscript caller](../../txscript/src/field.rs), [crate features](../Cargo.toml)

## Coverage

| Stage | Verified behavior | Review |
| --- | --- | --- |
| Standalone tower model | Coefficient ordering, sparse storage, promotion and arithmetic at arbitrary valid depths | [Mathematical statements](TowerTheorems.lean) |
| Bytes to coefficients | Modulus and descriptor validation, total degree cap of 256, accepted operand widths, canonical decoding and error order | [Descriptor](aeneas/DescriptorTheorems.lean), [codec](aeneas/CodecTheorems.lean) |
| Arithmetic | Addition, subtraction and multiplication at equal or mixed levels, including optimized branches, termination, indexing and scratch bounds | [Generic API](aeneas/PublicTheorems.lean) |
| Coefficients to bytes | Low-first canonical encoding, exact result width and both round trips on complete coefficients | [Codec](aeneas/CodecTheorems.lean) |
| Production API | Exact result or error for arbitrary byte slices, tower reuse after success or failure, and scheduled operation counts | [Production API](aeneas/ResidueTheorems.lean) |
| Reductions | Each step of the deferred schedule of `OpFieldReduce` keeps the result of one gate at a time: collecting the terms over the active columns, inputs of several levels, and adding products before one reduction | [Schedule](LinearReduction.lean), [levels](MixedLevels.lean), [sums](DeferredSums.lean) |
| Price of a reduction | For a plan that reads its inputs, lower than the separate gates from six gate evaluations on. The counted blocks, cells and sums do not depend on the bits of a mask | [Prices](ReductionPrice.lean) |
| 31-bit kernels | Products, sums of up to 2^32 products, sums and differences of canonical operands have the coefficients of the generic tower that the stored levels describe, for operands of any two levels. The [extracted Rust code](aeneas/KernelRefinement.lean) computes them | [Words](WordKernel.lean), [tower](KernelTower.lean) |
| Encodings | A backend may pack a whole level into one coefficient, such as a binary field into bits. If its operations are those of the level (`Packs`), its reductions have the result of single coefficients. [The level check](aeneas/LevelCheck.lean) accepts the plans that a check by width accepts, if the widths differ | [Encodings](Encodings.lean) |
| Scripts that use reductions | At equal prices, the schedule does not change the verdict of a script over one tower | [Verdict](ScriptVerdict.lean) |
| Independent Anneal check | `reduction_index` with overflow checks disabled. The separate multiply-accumulate check remains open | [Specification](index/Spec.lean), [diagnostic](#inspect-the-open-anneal-multiplication-goals) |

## Reading guide

1. Start with [TowerSpec.lean](TowerSpec.lean) and [TowerTheorems.lean](TowerTheorems.lean) for the mathematical operations and their guarantees.
2. Read [PublicSpec.lean](aeneas/PublicSpec.lean) and [PublicTheorems.lean](aeneas/PublicTheorems.lean) for the generic byte API, including mixed-level operations and error cases.
3. Read `deferred_eq_byGates`, `reduce_correct`, `mixed_deferred`, `deferredSum_eq_sum`, `blockSum_eq_sum` and `charge_lt_separate` for the reductions.
4. Read `recognize_correct`, `apply_mul_correct` and `sum_correct` in [KernelRefinement.lean](aeneas/KernelRefinement.lean) for the kernels.
5. Read [ResidueSpec.lean](aeneas/ResidueSpec.lean) and [ResidueTheorems.lean](aeneas/ResidueTheorems.lean) for the production API. The first statement covers `ResidueTower::define` followed by `ResidueTower::apply`.

## Remaining assumptions and scope

- Moduli of 1 to 8 bytes use the verified native `u64` backend. For 9 to 512 bytes, verification covers the Rust adapters and assumes the [external `ruint` contracts](aeneas/README.md#external-ruint-contracts).
- The results rely on the pinned [Charon and Aeneas translation](aeneas/README.md#reproduce) and its runtime models. Physical memory and stack availability are outside the model.
- The proofs about the kernels and the level check cover the extracted Rust code of [word.rs](../src/word.rs) and `Reduction::result_level`. The proofs about the schedule cover the algorithm, not the Rust code of [linear.rs](../src/linear.rs), [reduce.rs](../src/reduce.rs) and [sums.rs](../src/sums.rs). Tests compare that code with separate operations and with the gate loop of commit 0524437 ([original/compare.sh](original/compare.sh)). [vectors/run.sh](vectors/run.sh) checks results over one tower against the Lean definitions, and that the charge is within the bounds of the theorems.
- The steps of the deferred schedule have separate theorems. No single theorem composes them.
- The theorems on prices use counts and prices that were copied from the Rust code by hand. The time of the work is measured, not proven.
- Otherwise verification ends at `ResidueTower`. Txscript error mapping, script-unit pricing and whole-VM resource accounting are outside its scope.

## Reproduce the results

CI runs the standalone Lean specifications and the Aeneas replay together. [CI workflow](../../../.github/workflows/ci.yaml)

Run the standalone mathematics with Lean 4.36.0 from the repository root.

```sh
(cd crypto/field-tower/verification && lake build)
```

Check the reductions of the Rust code against the Lean definitions and against the original gate loop.

```sh
crypto/field-tower/verification/vectors/run.sh
crypto/field-tower/verification/original/compare.sh
```

Run the pinned Aeneas replay on x86-64 Linux. It extracts the tower, the production residue API, its adapters and the 31-bit kernels. The replay compiles the Lean proofs and audits theorem dependencies against the allowed Lean axioms. [Setup and replay instructions](aeneas/README.md#reproduce)

```sh
crypto/field-tower/verification/aeneas/setup.sh
crypto/field-tower/verification/aeneas/verify.sh
```

The separate Anneal runner uses Lean 4.35.0 and cargo-anneal 0.2.0-alpha.19. Set `LEAN` to the Lean 4.35.0 executable when it is outside `PATH`. The `--lean-only` option checks the standalone mathematics with that toolchain. [Anneal scalar request](index/request.json)

```sh
cargo install --locked cargo-anneal@0.2.0-alpha.19
cargo anneal setup
crypto/field-tower/verification/verify.sh
```

Run the Rust tests from the repository root. The residue tests check even moduli of every byte width from 1 through 512. The workspace suites also include field and hash chain scripts, Groth16 and the STWO fixture.

```sh
cargo test --locked -p kaspa-field-tower --features residues
cargo test --locked --release -p kaspa-field-tower -p kaspa-txscript --lib --tests
```

## Inspect the open Anneal multiplication goals

This optional diagnostic appends the Mod17 test backend to a temporary copy of the library. It selects `Tower::<Mod17, u8>::add_product` with runtime overflow checks enabled. The generated Profile v2 proof template has open goals, so the command is expected to exit nonzero after capture.

```sh
tmp=$(mktemp -d)
mkdir -p "$tmp/client/src"
cat >"$tmp/client/Cargo.toml" <<'TOML'
[package]
name = "kaspa-field-tower"
version = "0.0.0"
edition = "2024"
TOML
cat crypto/field-tower/src/lib.rs crypto/field-tower/tests/support/mod17.rs >"$tmp/client/src/lib.rs"
cargo anneal init --manifest-path "$tmp/client/Cargo.toml" --profile v2 --proof-dir "$tmp/proof"
cargo anneal verify --manifest-path "$tmp/client/Cargo.toml" --overflow-checks \
  --instantiate '{"path":"Tower::<B, E>::add_product","args":["Mod17","u8"]}' \
  --proof-dir "$tmp/proof" --artifacts "$tmp/artifacts"
```

Inspect the selected function paths in `capture/capture.json` and the captured bodies in `capture/Captured.lean` under `$tmp/artifacts`. This diagnostic uses the default `Base::add_mul` with Mod17. [Test backend](../tests/support/mod17.rs), [Rust kernel](../src/lib.rs)
