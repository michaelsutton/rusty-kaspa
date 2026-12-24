//! Packed binary field benchmarks:
//! `cargo bench -p kaspa-txscript --bench field_binary --features internal-benches`.
//! The default build exercises the hardware clmul kernel; rerun with
//! `--no-default-features --features internal-benches` for the portable kernel,
//! and compare across runs with criterion's `--save`/`--baseline`.

#![allow(clippy::arithmetic_side_effects)]

use std::hint::black_box;
use std::time::Duration;

use criterion::{BatchSize, BenchmarkId, Criterion, criterion_group, criterion_main};
use kaspa_txscript::field::{Field, FieldOp};
use rand::{RngCore, SeedableRng, rngs::StdRng};

// 248 is the widest byte-aligned degree below the u8 level limit; 249..=255 also work.
const WIDTHS: [usize; 5] = [8, 64, 128, 192, 248];

// Reduction polynomial x^k + x^4 + x^3 + x + 1, packed as ceil(k / 8) bytes.
fn levels(k: usize) -> Vec<u8> {
    let mut reduction = vec![0u8; k / 8];
    *reduction.last_mut().unwrap() = 0x1b;
    [&[k as u8][..], &reduction].concat()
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

fn bench_binary_field(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(1);
    let mut group = c.benchmark_group("binary_field");
    group.measurement_time(Duration::from_secs(2));
    group.warm_up_time(Duration::from_millis(300));
    for k in WIDTHS {
        let descriptor = levels(k);
        let mut field = Field::define(&[2], &descriptor).unwrap();
        let pairs: Vec<_> = (0..64).map(|_| (element(&mut rng, k), element(&mut rng, k))).collect();
        // Sanity gates outside the measured loop: one is the multiplicative
        // identity and every element is its own additive inverse.
        let a = &pairs[0].0;
        let mut one = vec![0u8; a.len()];
        one[0] = 1;
        assert_eq!(field.apply(FieldOp::Mul, a, &one).unwrap(), *a);
        assert_eq!(field.apply(FieldOp::Add, a, a).unwrap(), vec![0u8; a.len()]);
        for (name, op) in [("add", FieldOp::Add), ("mul", FieldOp::Mul)] {
            group.bench_with_input(BenchmarkId::new(name, k), &pairs, |bench, pairs| {
                // Rotating operands keep the portable kernel's data-dependent
                // branches unpredictable, as in real traffic. The input is an
                // index so only the result allocation lands in the timed region.
                let mut next = 0usize;
                bench.iter_batched(
                    || {
                        next = (next + 1) % pairs.len();
                        next
                    },
                    |i| black_box(field.apply(black_box(op), black_box(&pairs[i].0), black_box(&pairs[i].1)).unwrap()),
                    BatchSize::SmallInput,
                );
            });
        }
        group.bench_with_input(BenchmarkId::new("define", k), &descriptor, |bench, descriptor| {
            bench.iter(|| black_box(Field::define(black_box(&[2]), black_box(descriptor)).unwrap()));
        });
    }
    group.finish();
}

criterion_group!(benches, bench_binary_field);
criterion_main!(benches);
