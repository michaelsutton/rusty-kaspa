//! Field backend benchmarks:
//! `cargo bench -p kaspa-txscript --bench fields --features internal-benches`.
//! Each binary field is measured through both backends: `arithmetic`, the
//! generic one-byte-per-coefficient path forced through `define_arithmetic`,
//! and `packed`, the specialization. The default build routes `packed` through
//! the hardware clmul kernel; `--no-default-features --features internal-benches`
//! selects the portable kernel (compare across runs with criterion's
//! `--save`/`--baseline`). The `arithmetic` backend is unaffected by that choice.

#![allow(clippy::arithmetic_side_effects)]

use std::hint::black_box;
use std::time::Duration;

use criterion::{BatchSize, BenchmarkId, Criterion, criterion_group, criterion_main};
use kaspa_txscript::field::{Field, FieldOp};
use rand::{RngCore, SeedableRng, rngs::StdRng};

// 248 is the widest byte-aligned degree below the u8 level limit; 249..=255 also work.
const WIDTHS: [usize; 5] = [8, 64, 128, 192, 248];

// Reduction polynomial x^k + x^4 + x^3 + x + 1, packed as ceil(k / 8) bytes.
fn packed_levels(k: usize) -> Vec<u8> {
    let mut reduction = vec![0u8; k / 8];
    *reduction.last_mut().unwrap() = 0x1b;
    [&[k as u8][..], &reduction].concat()
}

// The same field in the generic one-byte-per-coefficient format.
fn generic_levels(packed: &[u8]) -> Vec<u8> {
    let mut out = vec![packed[0]];
    out.extend(unpack(&packed[1..], packed[0] as usize));
    out
}

fn element(rng: &mut StdRng, k: usize) -> Vec<u8> {
    let mut bytes = vec![0u8; k.div_ceil(8)];
    rng.fill_bytes(&mut bytes);
    if !k.is_multiple_of(8)
        && let Some(last) = bytes.last_mut()
    {
        *last &= (1 << (k % 8)) - 1;
    }
    bytes
}

// Packed bits, bit i in byte i / 8, into one byte per coefficient.
fn unpack(packed: &[u8], k: usize) -> Vec<u8> {
    (0..k).map(|i| (packed[i / 8] >> (i % 8)) & 1).collect()
}

// One byte per coefficient back into packed form.
fn pack(generic: &[u8]) -> Vec<u8> {
    let mut packed = vec![0u8; generic.len().div_ceil(8)];
    for (i, byte) in generic.iter().enumerate() {
        packed[i / 8] |= (byte & 1) << (i % 8);
    }
    packed
}

fn bench_binary_field(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(1);
    let mut group = c.benchmark_group("binary_field");
    group.measurement_time(Duration::from_secs(2));
    group.warm_up_time(Duration::from_millis(300));
    for k in WIDTHS {
        let packed_descriptor = packed_levels(k);
        let generic_descriptor = generic_levels(&packed_descriptor);
        let mut packed = Field::define(&[2], &packed_descriptor).unwrap();
        let mut arithmetic = Field::define_arithmetic(&[2], &generic_descriptor).unwrap();
        let packed_pairs: Vec<_> = (0..64).map(|_| (element(&mut rng, k), element(&mut rng, k))).collect();
        let generic_pairs: Vec<_> = packed_pairs.iter().map(|(a, b)| (unpack(a, k), unpack(b, k))).collect();
        // Gates outside the measured loop: the backends agree on every pair and
        // operation, one is the multiplicative identity and every element is
        // its own additive inverse.
        let a = &packed_pairs[0].0;
        let mut one = vec![0u8; a.len()];
        one[0] = 1;
        assert_eq!(packed.apply(FieldOp::Mul, a, &one).unwrap(), *a);
        assert_eq!(packed.apply(FieldOp::Add, a, a).unwrap(), vec![0u8; a.len()]);
        for (name, op) in [("add", FieldOp::Add), ("mul", FieldOp::Mul)] {
            for ((pa, pb), (ga, gb)) in packed_pairs.iter().zip(&generic_pairs) {
                let expected = pack(&arithmetic.apply(op, ga, gb).unwrap());
                assert_eq!(packed.apply(op, pa, pb).unwrap(), expected, "k {k} {name}");
            }
            // Rotating operands keep the portable kernel's data-dependent
            // branches unpredictable, as in real traffic. The input is an
            // index so only the result allocation lands in the timed region.
            group.bench_with_input(BenchmarkId::new(format!("{name}/arithmetic"), k), &generic_pairs, |bench, pairs| {
                let mut next = 0usize;
                bench.iter_batched(
                    || {
                        next = (next + 1) % pairs.len();
                        next
                    },
                    |i| black_box(arithmetic.apply(black_box(op), black_box(&pairs[i].0), black_box(&pairs[i].1)).unwrap()),
                    BatchSize::SmallInput,
                );
            });
            group.bench_with_input(BenchmarkId::new(format!("{name}/packed"), k), &packed_pairs, |bench, pairs| {
                let mut next = 0usize;
                bench.iter_batched(
                    || {
                        next = (next + 1) % pairs.len();
                        next
                    },
                    |i| black_box(packed.apply(black_box(op), black_box(&pairs[i].0), black_box(&pairs[i].1)).unwrap()),
                    BatchSize::SmallInput,
                );
            });
        }
        group.bench_with_input(BenchmarkId::new("define/arithmetic", k), &generic_descriptor, |bench, descriptor| {
            bench.iter(|| black_box(Field::define_arithmetic(black_box(&[2]), black_box(descriptor)).unwrap()));
        });
        group.bench_with_input(BenchmarkId::new("define/packed", k), &packed_descriptor, |bench, descriptor| {
            bench.iter(|| black_box(Field::define(black_box(&[2]), black_box(descriptor)).unwrap()));
        });
    }
    group.finish();
}

criterion_group!(benches, bench_binary_field);
criterion_main!(benches);
