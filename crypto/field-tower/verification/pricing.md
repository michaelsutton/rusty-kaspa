# Field pricing for TN14

In the recorded TN14 rerun, all 168 metered scripts within the benchmark budget reached the 2× target. Before the adjustment, 150 reached it. The lowest median margin was 2.12× at 9 bytes and degree 32. All measurements are from one machine.

## What changed

The [field opcodes](../../txscript/src/field.rs) charge for the selected backend’s capacity in 64-bit limbs. The seven backends use 1, 2, 4, 8, 16, 32 or 64 limbs. A 17-byte modulus uses four limbs for pricing and still uses 17 bytes per encoded coefficient.

Dense towers repeat the base product many times. Each dense quadratic layer multiplies the product count by six, so a degree-16 tower built from four such layers schedules 1,296 base products. In the [previous benchmark](https://github.com/michaelsutton/rusty-kaspa/blob/19a43d6fa17a03d4a1f6543d24415df73d9f5edf/crypto/field-tower/verification/pricing.md), all 18 cases below target used two or four limbs. The minimum was 1.69× at nine bytes and degree 32.

The TN14 adjustment adds 25% to the base product charge on the two- and four-limb backends. Rounding up each product changes the two-limb charge from 218 to 273 units and the four-limb charge from 564 to 705 units. The fixed call and per-coefficient charges, definition, addition, subtraction and other backend rates retain their previous values. Raising prices can make existing transactions exceed their committed budgets.

## Verified operation counts

For a successfully constructed tower, Lean proves that the extracted `ResidueTower::operation_counts` selects the prefix of the requested byte width. It returns that prefix’s coefficient count and, for multiplication, the scheduled number of base products. A layer of degree $k$ with $n$ stored nonzero reduction terms multiplies the lower-level schedule by $k^2+(k-1)n$, with saturation at the counter’s maximum. The schedule uses a same-width multiplication before mixed-width shortcuts. Txscript’s unit formulas and the CPU margins below are separate from this theorem. [Count specification](aeneas/DescriptorSpec.lean), [production theorem statements](aeneas/ResidueTheorems.lean), [unit formulas](../../txscript/src/field.rs)

## Measurements

A margin of 1× means the charge matches the CPU cost at the measured Schnorr rate. The margin is `(units / 100,000) × Schnorr time / elapsed time`. Applying the new prices to the previous timings projected a 2.11× minimum for affected VM scripts. Rerunning them gave **2.12×**. The benchmark fits as many multiplications as possible into a fixed budget, so some scripts now execute fewer of them.

| Modulus bytes | Base multiplication units | Dense degree-16 multiplication units | Lowest VM margin |
| ---: | ---: | ---: | ---: |
| 9 | 2,182 → 2,237 | 298,652 → 369,932 | 1.69× → 2.12× |
| 16 | 2,182 → 2,237 | 298,652 → 369,932 | 1.77× → 2.22× |
| 17 | 3,372 → 3,513 | 760,572 → 943,308 | 2.23× → 2.83× |
| 32 | 3,372 → 3,513 | 760,572 → 943,308 | 1.83× → 2.28× |

Each cell shows the previous value followed by the new value. The margin column takes the minimum over the tested degrees and both parities at that width. The lowest individual trial margin for any in-budget script was 2.11×.

- The [VM benchmark](../../txscript/benches/field_pricing.rs) tested 176 scripts and checked every charge. 56 of the 168 in-budget scripts used the adjusted rates. Both parities at (bytes, degree) = (33, 64), (65, 32), (257, 8) and (257, 16) exceed 45 million units for setup plus one multiplication under both schedules. These eight ran as diagnostics only.
- The [isolated benchmark](../../txscript/src/field/pricing.rs) measured 596 operations. Exactly 58 multiplication cases changed price. The lowest margin across all isolated cases was 2.40× at 32 bytes and degree 16.
- The 70-query STWO replay retained 6,058,157 compute mass across 17 transactions. M31 uses the one-limb backend. Removing the transaction-size and output-script charges leaves 439.10 million committed script units, including 20.08 million for setup and 29.89–29.98 million per five-query batch. This excludes the per-input free allowance.

## Reproduction

Run from the repository root in release mode. Set `FIELD_PRICING_REVERSE=1` for the second pass of the isolated benchmark and append `-- --reverse` for the second VM pass.

```sh
cargo test --locked --release -p kaspa-txscript --lib field::pricing:: -- --ignored --nocapture --test-threads=1
cargo bench --locked -p kaspa-txscript --bench field_pricing
```

Linux x86-64, Intel Core Ultra 9 285, Rust 1.95.0, pinned to one performance core. Each figure uses three trials in forward, reverse and forward order. Each trial takes the median of five timed batches for isolated calls and seven for VM scripts. Margins use the median of the three ratios with each trial’s own prebuilt Schnorr reference, charged at [100,000 units](../../../consensus/core/src/mass/units.rs). These are CPU comparisons on one machine. They do not bound all inputs or measure the throughput of whole blocks.

- Isolated calls check 16 deterministic fixtures per case against `BigUint` before timing. Definition includes teardown. Arithmetic includes operand decoding, allocation and result encoding. The charge is looked up outside the timed loop. Extra cases use a high byte of 1 immediately above each transition.
- Each VM case runs one deterministic script repeatedly with a fresh engine. It defines the field once, pushes the initial element, then repeats a push and multiplication up to 2,048 times within a 45 million unit test budget. When a single operation with setup costs more, the benchmark runs it once with a higher limit and reports the full charge. Each script must consume exactly the predicted units. The sweep uses degrees 1 through 16 in powers of two, plus degree 32 for moduli up to 65 bytes and degree 64 for moduli up to 33 bytes.

## OpFieldReduce

A reduction pays for the steps in [`ReduceCounts`](../src/linear.rs) and one unit for each byte of its plan. The engine prices one gate at a time and, if the plan is linear in its state and has at least 16 columns, deferred reductions. It charges the lower price and runs that schedule. The price depends on the plan, on the field, and on whether there is a mask and whether the seeds are empty. It does not depend on values or on the bits of the mask.

Moduli between 2^24 and 2^31, such as M31, BabyBear and KoalaBear, have [kernels](../src/word.rs) for the base field and for binomial towers of degree 2, 3, 4, 2 × 2, 3 × 2 and 2 × 3. These include the extension fields of Stwo, RISC Zero and SP1.

| Step | Kernels | Up to 4 bytes | 5 to 8 bytes | L limbs |
| --- | ---: | ---: | ---: | --- |
| Call | 2,000 | 4,500 | 4,500 | 4,500 |
| Coefficient decoded, encoded or moved | 6 | 24 | 24 | 30 + 4L + 2L² |
| Product added to a sum | 6 | 9 | 10 | 30 + 8L + 6L² |
| Sum reduced | 60 | 200 | 300 | 30 + 120L + 6L² |
| Product reduced | 6 | 29 | 45 | 51 + 81L + 15L² |
| Coefficient added | 5 | 10 | 10 | 20 + 10L |
| Start of a gate or a sum on up to 256 cells | 200 | 150 | 150 | 150 |
| Cell visited | 15 | 30 | 30 | 30 |

- A deferred reduction pays for 16 starts in addition.
- With a mask or in reverse order, a deferred reduction also pays for finding the columns and for moving the cells of each matrix or vector. Reversing a plan without a factor needs neither.
- A modulus that does not fill its backend, such as one of 1 to 3, 5 to 7 or 48 bytes, pays 31 more for each coefficient.
- On moduli of up to 8 bytes without a kernel, a reduced product costs twice as much if the first level is not quadratic, because only quadratic levels are multiplied without recursion.

[ReductionPrice.lean](ReductionPrice.lean) proves that a plan that reads its inputs is cheaper than the separate opcodes from six gate evaluations on, that is rows × columns × gates. Smaller plans can cost more than before, by up to 4,400 units, because of the price of a call. [`prices_are_fixed`](../../txscript/tests/field_reduce.rs) pins the charges.

[reduce_pricing.rs](../../txscript/tests/reduce_pricing.rs) measures the margin over one Schnorr check, with random values and masks, reversed orders and up to 65,528 columns. In 8,997 cases on a shared Intel Xeon at 2.6 GHz, the lowest margin was 1.78× and the median 3.30×. 151 were below 2×. The lowest are products of 16-byte moduli in towers whose first level is not quadratic. A second run over larger towers of that kind reached 1.70× at 32 bytes, and 1.60× if a relation is zero. The separate multiplication reached 1.79× there. Please repeat this on the reference machine.

| STWO replay, 70 queries, blowup 2 | Transactions | Compute mass | Transient mass |
| --- | ---: | ---: | ---: |
| Earlier prices | 17 | 5,800,457 | 5,547,548 |
| The same scripts with kernels | 17 | 3,508,257 | 5,547,548 |
