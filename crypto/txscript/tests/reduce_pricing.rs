#![allow(clippy::arithmetic_side_effects)]
//! Measures the price of OpFieldReduce against one Schnorr check at 100,000 script units.

use kaspa_consensus_core::{hashing::sighash::SigHashReusedValuesUnsync, mass::ScriptUnits, tx::PopulatedTransaction};
use kaspa_txscript::{TxScriptEngine, caches::Cache, opcodes::codes::*, script_builder::ScriptBuilder};
use std::{hint::black_box, time::Instant};

const MATRIX: u8 = 0;
const VECTOR: u8 = 1;
const SCALAR: u8 = 2;
const ABSENT: u8 = 3;

type Shape = (&'static str, u8, u8, &'static [[u8; 3]]);
const SHAPES: [Shape; 6] = [
    ("s + a*b", MATRIX, VECTOR, &[[2, 1, 2], [0, 0, 3]]),
    ("s*x + b", SCALAR, MATRIX, &[[2, 0, 1], [0, 3, 2]]),
    ("s*a", MATRIX, ABSENT, &[[2, 0, 1]]),
    ("s + a", MATRIX, ABSENT, &[[0, 0, 1]]),
    ("s + (a-b)*b - a", MATRIX, VECTOR, &[[1, 1, 2], [2, 3, 2], [0, 0, 4], [1, 5, 1]]),
    (
        "13 gates",
        MATRIX,
        VECTOR,
        &[
            [2, 0, 1],
            [0, 3, 2],
            [2, 0, 2],
            [1, 5, 1],
            [2, 4, 6],
            [0, 7, 0],
            [0, 8, 4],
            [1, 8, 6],
            [2, 9, 10],
            [2, 1, 4],
            [2, 2, 6],
            [1, 12, 13],
            [0, 11, 14],
        ],
    ),
];

fn fastest(mut run: impl FnMut()) -> f64 {
    let start = Instant::now();
    run();
    let reps = (20_000 / start.elapsed().as_nanos().max(1)).max(1);
    (0..9).fold(f64::INFINITY, |best, _| {
        let start = Instant::now();
        (0..reps).for_each(|_| run());
        best.min(start.elapsed().as_nanos() as f64 / reps as f64)
    })
}

fn schnorr() -> f64 {
    let secp = secp256k1::Secp256k1::new();
    let pair = secp256k1::Keypair::from_seckey_slice(&secp, &[7; 32]).unwrap();
    let message = secp256k1::Message::from_digest([9; 32]);
    let (signature, key) = (pair.sign_schnorr(message), pair.x_only_public_key().0);
    fastest(|| signature.verify(black_box(&message), black_box(&key)).unwrap())
}

fn tower(p: &[u8], top: usize) -> Vec<u8> {
    let (mut out, mut degree) = (vec![], 1);
    while degree < top {
        let mut relation = vec![0; 2 * degree * p.len()];
        relation[0] = 2;
        if degree > 1 {
            relation[(degree / 2) * p.len()] = 1;
        }
        out.push(2);
        out.extend(relation);
        degree *= 2;
    }
    out
}

fn measure(p: &[u8], shape: &Shape, [ds, da, db]: [usize; 3], n: usize, m: usize) -> (u64, f64) {
    let (_, a_mode, b_mode, gates) = *shape;
    let level = |degree: usize| degree.ilog2() as u8;
    let elements = |mode: u8, degree: usize| {
        let count = [n * m, n, 1, 0][usize::from(mode)];
        let mut largest = p.to_vec();
        largest[0] -= 2;
        largest.repeat(count * degree)
    };
    let mut plan = [(m as u16).to_le_bytes(), (n as u16).to_le_bytes()].concat();
    plan.extend([level(ds), level(da), if b_mode == ABSENT { 0 } else { level(db) }, a_mode | b_mode << 2]);
    plan.extend(gates.iter().flatten());
    let seeds = p.iter().map(|_| 1).collect::<Vec<u8>>().repeat(m * ds);
    let script = |call: &[u8]| {
        let mut script = ScriptBuilder::new();
        script.add_data(p).unwrap().add_data(&tower(p, ds)).unwrap().add_op(OpFieldDefine).unwrap();
        for input in [&seeds, &elements(a_mode, da), &elements(b_mode, db), &vec![], &plan] {
            script.add_data(input).unwrap();
        }
        for _ in 0..CALLS {
            script.add_ops(&[Op4, OpPick, Op4, OpPick, Op4, OpPick, Op4, OpPick, Op4, OpPick]).unwrap().add_ops(call).unwrap();
        }
        script.drain()
    };
    const CALLS: u64 = 8;
    let (cache, reused) = (Cache::new(10), SigHashReusedValuesUnsync::new());
    let run = |script: &[u8]| {
        let mut vm = TxScriptEngine::<PopulatedTransaction, SigHashReusedValuesUnsync>::from_script_with_script_units_limit(
            script,
            &reused,
            &cache,
            ScriptUnits(u64::MAX),
            Default::default(),
        )
        .with_pq_opcodes(true);
        let result = vm.execute();
        assert!(result.is_ok() || vm.used_script_units().0 > 0, "{result:?}");
        vm.used_script_units().0
    };
    let (with, without) = (script(&[OpFieldReduce, OpDrop]), script(&[Op2Drop, Op2Drop, OpDrop]));
    let units = run(&with) - run(&without);
    let time = fastest(|| _ = black_box(run(&with))) - fastest(|| _ = black_box(run(&without)));
    (units / CALLS, (time / CALLS as f64).max(100.0))
}

#[test]
#[ignore = "timing"]
fn margins() {
    let widths = std::env::var("BYTES").unwrap_or("1,4,8,9,16,17,32,33,64".into());
    let mut cases = vec![];
    for width in widths.split(',').map(|width| width.parse::<usize>().unwrap()) {
        for shape in &SHAPES {
            for degrees in [[1, 1, 1], [4, 4, 1], [4, 1, 4], [4, 4, 4], [16, 16, 16]] {
                for (n, m) in [(1, 1), (4, 1), (15, 1), (16, 1), (64, 1), (512, 1), (1, 16), (16, 16)] {
                    if width * degrees[0] * degrees[1] * degrees[2] * n * m <= 60_000 {
                        cases.push((width, shape, degrees, n, m, 0, f64::INFINITY));
                    }
                }
            }
        }
    }
    // Separate passes keep a slow period of the machine from deciding a case.
    let mut base = f64::INFINITY;
    for _ in 0..4 {
        base = base.min(schnorr());
        for (width, shape, degrees, n, m, units, time) in &mut cases {
            let mut p = vec![0xff; *width];
            p[*width - 1] = 0x7f;
            let (charge, sample) = measure(&p, shape, *degrees, *n, *m);
            (*units, *time) = (charge, time.min(sample));
        }
    }
    println!("schnorr {base:.0} ns");
    let mut results: Vec<_> = cases
        .iter()
        .map(|(width, shape, degrees, n, m, units, time)| {
            let margin = *units as f64 / 100_000.0 * base / time;
            (margin, format!("{:16} {width:>3} bytes, degrees {degrees:?}, {m} x {n}: {units} units, {time:.0} ns", shape.0))
        })
        .collect();
    results.sort_by(|a, b| a.0.total_cmp(&b.0));
    println!(
        "{} cases, {} below 2x, median {:.2}x",
        results.len(),
        results.iter().filter(|r| r.0 < 2.0).count(),
        results[results.len() / 2].0
    );
    for (margin, case) in results.iter().take(std::env::var("SHOW").map_or(20, |v| v.parse().unwrap())) {
        println!("{margin:>6.2}x  {case}");
    }
}
