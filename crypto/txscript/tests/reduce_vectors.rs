#![allow(clippy::arithmetic_side_effects)]
//! Writes random reductions that `field-tower/verification/vectors/run.sh` checks in Lean.

use kaspa_consensus_core::{hashing::sighash::SigHashReusedValuesUnsync, mass::ScriptUnits, tx::PopulatedTransaction};
use kaspa_field_tower::{FieldOp, Gate, InputMode, Reduction, ResidueTower};
use kaspa_txscript::{TxScriptEngine, caches::Cache, opcodes::codes::*, script_builder::ScriptBuilder};
use rand::{Rng, SeedableRng, rngs::StdRng};
use std::fmt::Write;

/// The first modulus has a kernel.
const MODULI: [u32; 2] = [(1 << 31) - 1, u32::MAX - 4];

fn bytes(values: &[u32]) -> Vec<u8> {
    values.iter().flat_map(|value| value.to_le_bytes()).collect()
}

fn text(values: impl IntoIterator<Item = u64>) -> String {
    values.into_iter().map(|value| value.to_string()).collect::<Vec<_>>().join(" ")
}

#[test]
#[ignore = "writes a file"]
fn write_vectors() {
    let path = std::env::var("VECTORS").expect("VECTORS names the file");
    let mut rng = StdRng::seed_from_u64(7);
    let mut fields = MODULI.map(|modulus| {
        let levels = [&[2][..], &bytes(&[modulus - 1, 0]), &[2], &bytes(&[2, 1, 0, 0])].concat();
        (modulus, ResidueTower::define(&modulus.to_le_bytes(), &levels).unwrap(), levels)
    });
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
        (vm.execute(), vm.used_script_units().0)
    };
    let mut out = String::new();
    let mut written = 0;
    while written < 1_000 {
        let (modulus, tower, levels) = &mut fields[written % 2];
        let modulus = *modulus;
        let modes = [rng.gen_range(0..3), rng.gen_range(0..4)];
        let count = rng.gen_range(1..8usize);
        let late = rng.gen_range(0..4) > 0;
        let mut gates: Vec<[u8; 3]> = (0..count)
            .map(|i| {
                let mut source = || match rng.gen_range(0..3 + i) {
                    0 if late && i + 2 < count => 1,
                    register => register as u8,
                };
                let [lhs, rhs] = [source(), source()];
                [rng.gen_range(0..3), if late && i + 1 == count { 0 } else { lhs }, rhs]
            })
            .collect();
        if rng.gen_range(0..6) == 0 {
            gates = vec![[2, 0, 1], [0, 3, 2]];
        }
        // The price theorems assume that the plan reads its inputs.
        if (1..3).any(|input| modes[input - 1] != 3 && !gates.iter().any(|gate| gate[1..].contains(&(input as u8)))) {
            continue;
        }
        let (rows, cols) =
            (rng.gen_range(1..4u16), if rng.gen_range(0..3) == 0 { rng.gen_range(1..16) } else { rng.gen_range(16..40u16) });
        let a = rng.gen_range(0..3u8);
        let b = if modes[1] == 3 { 0 } else { rng.gen_range(0..3u8) };
        let state = rng.gen_range(a.max(b)..3);
        let mut input = |mode: usize, level: u8| {
            let elements = [usize::from(rows * cols), cols.into(), 1, 0][mode];
            (0..elements << level)
                .map(|_| if rng.gen_range(0..5) == 0 { modulus - 1 } else { rng.gen_range(0..modulus) })
                .collect::<Vec<_>>()
        };
        let (left, right) = (input(modes[0], a), input(modes[1], b));
        let seeds: Vec<u32> = if rng.gen_range(0..3) == 0 {
            vec![]
        } else {
            (0..usize::from(rows) << state).map(|_| rng.gen_range(0..modulus)).collect()
        };
        let mut mask: Vec<u8> = vec![];
        if rng.gen_range(0..2) == 0 {
            mask = (0..cols.div_ceil(8)).map(|_| rng.r#gen()).collect();
            if cols % 8 != 0 {
                *mask.last_mut().unwrap() &= (1 << (cols % 8)) - 1;
            }
        }
        let reverse = rng.r#gen::<bool>();
        let mode = |mode: usize| [InputMode::Matrix, InputMode::Vector, InputMode::Scalar, InputMode::Absent][mode];
        let ops = [FieldOp::Add, FieldOp::Sub, FieldOp::Mul];
        let decoded: Vec<Gate> = gates.iter().map(|&[op, lhs, rhs]| Gate { op: ops[usize::from(op)], lhs, rhs }).collect();
        let plan = Reduction { rows, cols, levels: [state, a, b], modes: modes.map(mode), reverse, gates: &decoded };
        let operands = [bytes(&seeds), bytes(&left), bytes(&right), mask.clone()];
        let Ok(result) = tower.reduce(&plan, &operands[0], &operands[1], &operands[2], &mask, true) else { continue };

        let flags = modes[0] as u8
            | (modes[1] as u8) << 2
            | u8::from(!mask.is_empty()) << 4
            | u8::from(reverse) << 5
            | u8::from(seeds.is_empty()) << 6;
        let mut encoded = [rows.to_le_bytes(), cols.to_le_bytes()].concat();
        encoded.extend([state, a, b, flags]);
        encoded.extend(gates.iter().flatten());
        let script = |call: &[u8]| {
            let mut script = ScriptBuilder::new();
            script
                .add_data(&modulus.to_le_bytes())
                .unwrap()
                .add_data(levels)
                .unwrap()
                .add_op(OpFieldDefine)
                .unwrap()
                .add_data(&result)
                .unwrap();
            for operand in operands.iter().chain([&encoded]) {
                script.add_data(operand).unwrap();
            }
            script.add_ops(call).unwrap();
            script.drain()
        };
        let (verdict, units) = run(&script(&[OpFieldReduce, OpEqual]));
        assert_eq!(verdict, Ok(()), "the opcode and the tower must agree");
        let (_, idle) = run(&script(&[Op2Drop, Op2Drop, OpDrop, OpDup, OpEqual]));
        let units = units - idle;
        let coefficients: Vec<u64> = result.chunks(4).map(|c| u32::from_le_bytes(c.try_into().unwrap()).into()).collect();
        let head =
            [rows.into(), cols.into(), state.into(), a.into(), b.into(), modes[0] as u64, modes[1] as u64, reverse.into(), units];
        writeln!(
            out,
            "{modulus}|{}|{}|{}|{}|{}|{}|{}",
            text(head),
            text(gates.iter().flatten().map(|v| u64::from(*v))),
            text(seeds.iter().map(|v| u64::from(*v))),
            text(left.iter().map(|v| u64::from(*v))),
            text(right.iter().map(|v| u64::from(*v))),
            text(mask.iter().map(|v| u64::from(*v))),
            text(coefficients)
        )
        .unwrap();
        written += 1;
    }
    std::fs::write(path, out).unwrap();
}
