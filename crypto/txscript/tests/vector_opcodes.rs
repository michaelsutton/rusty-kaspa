#![allow(clippy::arithmetic_side_effects)]

use kaspa_consensus_core::{hashing::sighash::SigHashReusedValuesUnsync, mass::ScriptUnits, tx::PopulatedTransaction};
use kaspa_txscript::{TxScriptEngine, caches::Cache, opcodes::codes::*, script_builder::ScriptBuilder};
use kaspa_txscript_errors::TxScriptError;
use rand::{Rng, SeedableRng, rngs::StdRng};

const P: u32 = (1 << 31) - 1;

fn run(script: &[u8], limit: u64) -> (Result<(), TxScriptError>, u64) {
    let (cache, reused) = (Cache::new(10), SigHashReusedValuesUnsync::new());
    let mut vm = TxScriptEngine::<PopulatedTransaction, SigHashReusedValuesUnsync>::from_script_with_script_units_limit(
        script,
        &reused,
        &cache,
        ScriptUnits(limit),
        Default::default(),
    )
    .with_pq_opcodes(true);
    (vm.execute(), vm.used_script_units().0)
}

fn encode(values: &[u32]) -> Vec<u8> {
    values.iter().flat_map(|v| v.to_le_bytes()).collect()
}

fn random(rng: &mut StdRng, count: usize) -> Vec<u8> {
    encode(&(0..count).map(|_| rng.gen_range(0..P)).collect::<Vec<_>>())
}

/// Starts a script that defines the QM31 tower.
fn qm31() -> ScriptBuilder {
    let mut s = ScriptBuilder::new();
    let levels = [&[2u8][..], &encode(&[P - 1, 0]), &[2], &encode(&[2, 1, 0, 0])].concat();
    s.add_data(&P.to_le_bytes()).unwrap().add_data(&levels).unwrap().add_op(OpFieldDefine).unwrap();
    s
}

fn push(s: &mut ScriptBuilder, items: &[&[u8]], numbers: &[i64], op: u8) {
    for item in items {
        s.add_data(item).unwrap();
    }
    for number in numbers {
        s.add_i64(*number).unwrap();
    }
    s.add_op(op).unwrap();
}

fn invalid(script: &[u8]) -> bool {
    matches!(run(script, u64::MAX).0, Err(TxScriptError::InvalidState(_)))
}

#[test]
fn dot_matches_the_scalar_opcodes() {
    let mut rng = StdRng::seed_from_u64(1);
    for (da, db) in [(1, 1), (1, 4), (4, 1), (2, 4), (4, 4)] {
        let (n, m) = (7usize, 3usize);
        let (a, b) = (random(&mut rng, da * n * m), random(&mut rng, db * n));
        let mut s = qm31();
        push(&mut s, &[&a, &b], &[n as i64, m as i64], OpFieldDot);
        for (r, row) in a.chunks(4 * da * n).enumerate() {
            s.add_data(&vec![0; 4 * da.max(db)]).unwrap();
            for (x, y) in row.chunks(4 * da).zip(b.chunks(4 * db)) {
                push(&mut s, &[x, y], &[], OpFieldMul);
                s.add_op(OpFieldAdd).unwrap();
            }
            if r > 0 {
                s.add_op(OpCat).unwrap();
            }
        }
        s.add_op(OpEqual).unwrap();
        assert_eq!(run(s.script(), u64::MAX).0, Ok(()), "degrees {da} and {db}");
    }
}

#[test]
fn bit_product_matches_the_scalar_opcodes() {
    let mut rng = StdRng::seed_from_u64(2);
    let (n, m) = (5usize, 2usize);
    for bits in [0i64, 0b10110, 0b01001, 0b11111] {
        let (init, bases) = (random(&mut rng, 4 * m), random(&mut rng, 2 * n * m));
        let mut s = qm31();
        push(&mut s, &[&init, &bases], &[bits, n as i64, m as i64], OpFieldBitProduct);
        for (r, (init, bases)) in init.chunks(16).zip(bases.chunks(8 * n)).enumerate() {
            s.add_data(init).unwrap();
            for (_, base) in bases.chunks(8).enumerate().filter(|(i, _)| bits >> i & 1 == 1) {
                push(&mut s, &[base], &[], OpFieldMul);
            }
            if r > 0 {
                s.add_op(OpCat).unwrap();
            }
        }
        s.add_op(OpEqual).unwrap();
        assert_eq!(run(s.script(), u64::MAX).0, Ok(()), "selector {bits:b}");
    }
}

#[test]
fn gather_selects_elements_without_a_field() {
    let indices = |values: &[u16]| values.iter().flat_map(|v| v.to_le_bytes()).collect::<Vec<_>>();
    let gather = |src: &[u8], values: &[u16], width: i64, expected: &[u8]| {
        let mut s = ScriptBuilder::new();
        push(&mut s, &[src, &indices(values)], &[width], OpGather);
        push(&mut s, &[expected], &[], OpEqual);
        run(s.script(), u64::MAX).0
    };
    assert_eq!(gather(b"aabbcc", &[2, 0, 2, u16::MAX], 2, b"ccaacc\0\0"), Ok(()));
    assert_eq!(gather(b"abc", &[1], 1, b"b"), Ok(()));
    assert_eq!(gather(b"", &[u16::MAX], 3, &[0; 3]), Ok(()));
    for (src, values, width) in
        [(&b"aabb"[..], &[2u16][..], 2), (b"aabb", &[], 2), (b"aab", &[0], 2), (b"aabb", &[0], 0), (b"aabb", &[0], -1)]
    {
        assert!(matches!(gather(src, values, width, b""), Err(TxScriptError::InvalidState(_))), "{values:?} width {width}");
    }
    let mut odd = ScriptBuilder::new();
    push(&mut odd, &[b"aabb", &[0, 0, 0]], &[2], OpGather);
    assert!(invalid(odd.script()));
}

#[test]
fn field_vector_opcodes_reject_bad_operands() {
    let (one, element) = (encode(&[1]), encode(&[1, 2, 3, 4]));
    let dot = |a: &[u8], b: &[u8], n: i64, m: i64| {
        let mut s = qm31();
        push(&mut s, &[a, b], &[n, m], OpFieldDot);
        invalid(s.script())
    };
    assert!(!dot(&one, &element, 1, 1));
    for (n, m) in [(0, 1), (1, 0), (-1, 1), (1, -1), (2, 1), (1, 2), (i64::MAX, i64::MAX)] {
        assert!(dot(&one, &element, n, m), "{n} by {m}");
    }
    assert!(dot(&encode(&[P]), &element, 1, 1));
    assert!(dot(&one, &encode(&[1, 2, 3, P]), 1, 1));

    let product = |bits: i64, n: i64, m: i64| {
        let mut s = qm31();
        push(&mut s, &[&element, &one], &[bits, n, m], OpFieldBitProduct);
        invalid(s.script())
    };
    assert!(!product(0, 1, 1) && !product(1, 1, 1));
    for (bits, n, m) in [(-1, 1, 1), (2, 1, 1), (0, 0, 1), (0, 1, 0), (0, 64, 1), (0, 2, 1), (0, i64::MAX, i64::MAX)] {
        assert!(product(bits, n, m), "selector {bits}, {n} by {m}");
    }

    for (op, numbers) in [(OpFieldDot, &[1i64, 1][..]), (OpFieldBitProduct, &[0, 1, 1])] {
        let mut undefined = ScriptBuilder::new();
        push(&mut undefined, &[&one, &one], numbers, op);
        assert!(invalid(undefined.script()));
        let mut short = qm31();
        push(&mut short, &[&one], numbers, op);
        assert!(matches!(run(short.script(), u64::MAX).0, Err(TxScriptError::InvalidStackOperation(2, 1))));
    }
}

#[test]
fn vector_opcodes_charge_before_they_work() {
    // The last coefficient is not canonical, so work that starts would fail with another error.
    let bad = encode(&[1, 2, 3, P]);
    let mut scripts = [qm31(), qm31()];
    push(&mut scripts[0], &[&bad, &bad], &[1, 1], OpFieldDot);
    push(&mut scripts[1], &[&bad, &bad], &[1, 1, 1], OpFieldBitProduct);
    for script in scripts {
        let (result, used) = run(script.script(), u64::MAX);
        assert!(matches!(result, Err(TxScriptError::InvalidState(_))));
        assert!(matches!(run(script.script(), used - 1).0, Err(TxScriptError::ExceededCommittedScriptUnits { .. })));
    }
}

#[test]
fn vector_results_are_bounded_before_they_are_charged() {
    // Each row is one base element, and each result is a 16-byte element.
    let m = 1_000_000 / 16 + 1;
    let mut s = qm31();
    s.add_data(&[0; 4]).unwrap();
    for _ in 0..16 {
        s.add_op(OpDup).unwrap().add_op(OpCat).unwrap();
    }
    s.add_i64(0).unwrap().add_i64(4 * m).unwrap().add_op(OpSubstr).unwrap();
    push(&mut s, &[&[0; 16]], &[1, m], OpFieldDot);
    assert_eq!(run(s.script(), u64::MAX).0, Err(TxScriptError::ElementTooBig(16 * m as usize, 1_000_000)));

    let mut s = ScriptBuilder::new();
    s.add_data(&[1; 500]).unwrap().add_data(&[0; 512]).unwrap();
    for _ in 0..3 {
        s.add_op(OpDup).unwrap().add_op(OpCat).unwrap();
    }
    push(&mut s, &[], &[500], OpGather);
    assert_eq!(run(s.script(), u64::MAX).0, Err(TxScriptError::ElementTooBig(2_048 * 500, 1_000_000)));
}
