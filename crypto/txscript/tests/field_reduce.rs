#![allow(clippy::arithmetic_side_effects)]

use kaspa_consensus_core::{hashing::sighash::SigHashReusedValuesUnsync, mass::ScriptUnits, tx::PopulatedTransaction};
use kaspa_txscript::{
    TxScriptEngine,
    caches::Cache,
    opcodes::codes::{OpEqual, OpFieldDefine, OpFieldReduce},
    script_builder::ScriptBuilder,
};
use kaspa_txscript_errors::TxScriptError;

const ADD: u8 = 0;
const SUB: u8 = 1;
const MUL: u8 = 2;
const A_SCALAR: u8 = 0x02;
const B_VECTOR: u8 = 0x04;
const B_SCALAR: u8 = 0x08;
const B_ABSENT: u8 = 0x0c;
const MASKED: u8 = 0x10;
const REVERSE: u8 = 0x20;
const ZERO_SEEDS: u8 = 0x40;
const BASE_FIELD: (&[u8], &[u8]) = (&[251], &[]);
const M31: u32 = (1 << 31) - 1;

fn plan(rows: u16, cols: u16, levels: [u8; 3], flags: u8, gates: &[[u8; 3]]) -> Vec<u8> {
    let mut bytes = Vec::from(rows.to_le_bytes());
    bytes.extend(cols.to_le_bytes());
    bytes.extend(levels);
    bytes.push(flags);
    bytes.extend(gates.iter().flatten().copied());
    bytes
}

fn m31_bytes(values: &[u32]) -> Vec<u8> {
    values.iter().flat_map(|value| value.to_le_bytes()).collect()
}

fn qm31_levels() -> Vec<u8> {
    [&[2][..], &m31_bytes(&[M31 - 1, 0]), &[2], &m31_bytes(&[2, 1, 0, 0])].concat()
}

fn script(field: Option<(&[u8], &[u8])>, inputs: [&[u8]; 5]) -> ScriptBuilder {
    let mut builder = ScriptBuilder::new();
    if let Some((modulus, levels)) = field {
        builder.add_data(modulus).unwrap().add_data(levels).unwrap().add_op(OpFieldDefine).unwrap();
    }
    for input in inputs {
        builder.add_data(input).unwrap();
    }
    builder.add_op(OpFieldReduce).unwrap();
    builder
}

fn run(script: &[u8], pq_enabled: bool, limit: u64) -> (Result<(), TxScriptError>, u64) {
    let cache = Cache::new(10);
    let reused = SigHashReusedValuesUnsync::new();
    let mut vm = TxScriptEngine::<PopulatedTransaction, SigHashReusedValuesUnsync>::from_script_with_script_units_limit(
        script,
        &reused,
        &cache,
        ScriptUnits(limit),
        Default::default(),
    )
    .with_pq_opcodes(pq_enabled);
    let result = vm.execute();
    (result, vm.used_script_units().0)
}

fn assert_result(mut script: ScriptBuilder, expected: &[u8]) {
    let script = script.add_data(expected).unwrap().add_op(OpEqual).unwrap().drain();
    assert_eq!(run(&script, true, u64::MAX).0, Ok(()));
}

#[test]
fn dot_product_mixes_m31_and_qm31() {
    let plan = plan(1, 3, [2, 2, 0], B_VECTOR, &[[MUL, 1, 2], [ADD, 0, 3]]);
    let seed = m31_bytes(&[1, 2, 3, 4]);
    let a = m31_bytes(&[M31 - 1, 3, 5, 7, 2, 4, 6, 8, 9, 11, 13, 15]);
    let b = m31_bytes(&[2, 3, 4]);
    let script = script(Some((&M31.to_le_bytes(), &qm31_levels())), [&seed, &a, &b, &[], &plan]);
    assert_result(script, &m31_bytes(&[41, 64, 83, 102]));
}

#[test]
fn reverse_horner_uses_matrix_rows_and_broadcast_scalar() {
    let plan = plan(2, 4, [0; 3], A_SCALAR | MASKED | REVERSE, &[[MUL, 0, 1], [ADD, 3, 2]]);
    let script = script(Some(BASE_FIELD), [&[2, 1], &[3], &[1, 2, 4, 8, 5, 6, 7, 8], &[0b1101], &plan]);
    // In each row the shared mask selects original columns 3, 2, 0 in that order.
    assert_result(script, &[139, 125]);
}

#[test]
fn bit_product_uses_lsb_first_mask_across_bytes() {
    let plan = plan(1, 9, [0; 3], B_ABSENT | MASKED, &[[MUL, 0, 1]]);
    let script = script(Some(BASE_FIELD), [&[7], &[2, 9, 3, 9, 9, 9, 9, 4, 5], &[], &[0b1000_0101, 1], &plan]);
    assert_result(script, &[87]); // 7 * 2 * 3 * 4 * 5 mod 251
}

#[test]
fn subtracts_products_in_a_wide_base_field() {
    let modulus = u128::MAX >> 1;
    let a = [5u128.to_le_bytes(), 9u128.to_le_bytes()].concat();
    let plan = plan(1, 2, [0; 3], B_SCALAR, &[[MUL, 1, 2], [SUB, 0, 3]]);
    let script = script(Some((&modulus.to_le_bytes(), &[])), [&2u128.to_le_bytes(), &a, &3u128.to_le_bytes(), &[], &plan]);
    assert_result(script, &(modulus - 40).to_le_bytes()); // 2 - 5 * 3 - 9 * 3
}

#[test]
fn requires_pq_and_a_field_definition() {
    let plan = plan(1, 1, [0; 3], B_ABSENT, &[[ADD, 0, 1]]);
    let script = script(None, [&[1], &[1], &[], &[], &plan]).drain();
    assert!(matches!(run(&script, false, u64::MAX).0, Err(TxScriptError::InvalidOpcode(_))));
    assert!(matches!(run(&script, true, u64::MAX).0, Err(TxScriptError::InvalidState(_))));
}

#[test]
fn rejects_malformed_plans() {
    let add = [ADD, 0, 1];
    let mut partial_gate = plan(1, 2, [0; 3], B_ABSENT, &[add]);
    partial_gate.push(ADD);
    for (case, invalid) in [
        ("zero rows", plan(0, 2, [0; 3], B_ABSENT, &[add])),
        ("zero columns", plan(1, 0, [0; 3], B_ABSENT, &[add])),
        ("too many cells", plan(256, 256, [0; 3], B_ABSENT, &[add])),
        ("reserved flags", plan(1, 2, [0; 3], B_ABSENT | 0x80, &[add])),
        ("seeds with a zero start", plan(1, 2, [0; 3], B_ABSENT | ZERO_SEEDS, &[add])),
        ("no gates", plan(1, 2, [0; 3], B_ABSENT, &[])),
        ("too many gates", plan(1, 2, [0; 3], B_ABSENT, &[add; 17])),
        ("partial gate", partial_gate),
        ("unknown gate", plan(1, 2, [0; 3], B_ABSENT, &[[3, 0, 1]])),
        ("same-gate reference", plan(1, 2, [0; 3], B_ABSENT, &[[ADD, 0, 3]])),
        ("forward reference", plan(1, 2, [0; 3], B_ABSENT, &[[ADD, 4, 0], add])),
        ("absent input reference", plan(1, 2, [0; 3], B_ABSENT, &[[ADD, 0, 2]])),
        ("absent input level", plan(1, 2, [0, 0, 1], B_ABSENT, &[add])),
        ("undefined input level", plan(1, 2, [0, 1, 0], B_ABSENT, &[add])),
    ] {
        let script = script(Some(BASE_FIELD), [&[1], &[1, 2], &[], &[], &invalid]).drain();
        let result = run(&script, true, u64::MAX).0;
        assert!(matches!(result, Err(TxScriptError::InvalidState(_))), "{case}: {result:?}");
    }

    let wrong_output_level = plan(1, 1, [0, 2, 0], B_ABSENT, &[add]);
    let script = script(
        Some((&M31.to_le_bytes(), &qm31_levels())),
        [&m31_bytes(&[1]), &m31_bytes(&[1, 2, 3, 4]), &[], &[], &wrong_output_level],
    )
    .drain();
    assert!(matches!(run(&script, true, u64::MAX).0, Err(TxScriptError::InvalidState(_))));
}

#[test]
fn validates_input_lengths_and_canonical_values_even_when_masked() {
    let masked = plan(1, 2, [0; 3], B_ABSENT | MASKED, &[[ADD, 0, 1]]);
    let unmasked = plan(1, 2, [0; 3], B_ABSENT, &[[ADD, 0, 1]]);
    assert_result(script(Some(BASE_FIELD), [&[1], &[2, 3], &[], &[1], &masked]), &[3]);

    let cases: [(&str, [&[u8]; 5]); 9] = [
        ("seed length", [&[1, 0], &[2, 3], &[], &[1], &masked]),
        ("missing seeds", [&[], &[2, 3], &[], &[1], &masked]),
        ("matrix length", [&[1], &[2], &[], &[1], &masked]),
        ("absent input length", [&[1], &[2, 3], &[1], &[1], &masked]),
        ("noncanonical masked-out matrix cell", [&[1], &[2, 251], &[], &[1], &masked]),
        ("missing mask", [&[1], &[2, 3], &[], &[], &masked]),
        ("overlong mask", [&[1], &[2, 3], &[], &[1, 0], &masked]),
        ("nonzero mask padding", [&[1], &[2, 3], &[], &[0b101], &masked]),
        ("unexpected mask", [&[1], &[2, 3], &[], &[1], &unmasked]),
    ];
    for (case, inputs) in cases {
        let script = script(Some(BASE_FIELD), inputs).drain();
        let result = run(&script, true, u64::MAX).0;
        assert!(matches!(result, Err(TxScriptError::InvalidState(_))), "{case}: {result:?}");
    }
}

#[test]
fn charges_the_same_budget_for_every_mask() {
    let plan = plan(1, 3, [0; 3], B_ABSENT | MASKED, &[[MUL, 0, 1]]);
    let all = script(Some(BASE_FIELD), [&[1], &[2, 3, 4], &[], &[7], &plan]).drain();
    let (result, used) = run(&all, true, u64::MAX);
    assert_eq!(result, Ok(()));
    // Definition, plan setup and bytes, five coefficients, three gate starts, cells and products, then one output byte.
    let prepaid = 6_000 + 4_500 + 11 + 5 * 55 + 3 * (150 + 30 + 29);
    assert_eq!(used, prepaid + 1);

    // With too little budget, precharging must fail before decoding the noncanonical element.
    let invalid = script(Some(BASE_FIELD), [&[1], &[2, 251, 4], &[], &[7], &plan]).drain();
    assert_eq!(
        run(&invalid, true, prepaid - 1).0,
        Err(TxScriptError::ExceededCommittedScriptUnits { used: prepaid, limit: prepaid - 1 })
    );
    assert!(matches!(run(&invalid, true, prepaid).0, Err(TxScriptError::InvalidState(_))));
    for mask in [0, 5, 7] {
        let masked = script(Some(BASE_FIELD), [&[1], &[2, 3, 4], &[], &[mask], &plan]).drain();
        assert_eq!(run(&masked, true, used), (Ok(()), used), "mask {mask:#x}");
        assert_eq!(
            run(&masked, true, used - 1).0,
            Err(TxScriptError::ExceededCommittedScriptUnits { used, limit: used - 1 }),
            "mask {mask:#x}"
        );
    }
}

#[test]
fn long_plans_match_separate_reductions() {
    let columns = 40u16;
    let value = |i: u32| (i + 1).wrapping_mul(0x9e37_79b9) % M31;
    let element = |i: u32| m31_bytes(&[value(4 * i), value(4 * i + 1), value(4 * i + 2), value(4 * i + 3)]);
    let matrix: Vec<Vec<u8>> = (0..columns.into()).map(element).collect();
    let (scalar, seed) = (element(1_000), element(2_000));
    // The last plan is not linear in the state.
    let sum = [[MUL, 1, 2], [ADD, 0, 3]];
    let horner = [[MUL, 0, 2], [ADD, 3, 1]];
    let difference = [[ADD, 1, 2], [MUL, 3, 1], [SUB, 0, 4]];
    let general = [
        [MUL, 0, 1],
        [ADD, 3, 2],
        [MUL, 0, 2],
        [SUB, 5, 1],
        [MUL, 4, 6],
        [ADD, 7, 0],
        [ADD, 8, 4],
        [SUB, 8, 6],
        [MUL, 9, 10],
        [MUL, 1, 4],
        [MUL, 2, 6],
        [SUB, 12, 13],
        [ADD, 11, 14],
    ];
    for gates in [&sum[..], &horner, &difference, &general] {
        for flags in [B_SCALAR, B_SCALAR | REVERSE] {
            let long = plan(1, columns, [2; 3], flags, gates);
            let short = plan(1, 1, [2; 3], flags, gates);
            let mut order: Vec<_> = matrix.iter().collect();
            if flags & REVERSE != 0 {
                order.reverse();
            }
            let mut expected = ScriptBuilder::new();
            expected.add_data(&M31.to_le_bytes()).unwrap().add_data(&qm31_levels()).unwrap().add_op(OpFieldDefine).unwrap();
            expected.add_data(&seed).unwrap();
            for column in order {
                for input in [&column[..], &scalar, &[], &short] {
                    expected.add_data(input).unwrap();
                }
                expected.add_op(OpFieldReduce).unwrap();
            }
            for input in [&seed[..], &matrix.concat(), &scalar, &[], &long] {
                expected.add_data(input).unwrap();
            }
            let script = expected.add_op(OpFieldReduce).unwrap().add_op(OpEqual).unwrap().drain();
            assert_eq!(run(&script, true, u64::MAX).0, Ok(()), "{gates:?} {flags:#x}");
        }
    }
}

/// The exact charge of each kind of modulus, plan and schedule. A change of any of them is a consensus change.
#[test]
fn prices_are_fixed() {
    let modulus = |width: usize| [&[0xfb][..], &vec![0xff; width - 1]].concat();
    let m31 = M31.to_le_bytes().to_vec();
    let level = |p: &[u8], coefficients: &[u8]| {
        let mut out = vec![];
        for coefficient in coefficients {
            out.push(*coefficient);
            out.extend(vec![0; p.len() - 1]);
        }
        out
    };
    let tower = |p: &[u8], degree: u8| [&[degree][..], &level(p, &[5]), &vec![0; (usize::from(degree) - 1) * p.len()]].concat();
    let sum = [[MUL, 1, 2], [ADD, 0, 3]];
    let horner = [[MUL, 0, 1], [ADD, 3, 2]];
    let square = [[MUL, 0, 0], [SUB, 3, 1]];
    let mut actual = vec![];
    let mut charge = |p: &[u8], levels: &[u8], degree: usize, gates: &[[u8; 3]], cols: u16, flags: u8| {
        let a_mode = if gates == horner { A_SCALAR } else { 0 };
        let level = u8::from(degree > 1) * if levels == qm31_levels() { 2 } else { 1 };
        let plan = plan(1, cols, [level; 3], flags | a_mode, gates);
        let cells = |count: u16| vec![0; usize::from(count) * degree * p.len()];
        let (a, b) = (cells(if a_mode == 0 { cols } else { 1 }), cells(cols));
        let mask = if flags & MASKED != 0 { vec![0; usize::from(cols).div_ceil(8)] } else { vec![] };
        let inputs: [&[u8]; 5] = [&cells(1), &a, &b, &mask, &plan];
        let define = ScriptBuilder::new().add_data(p).unwrap().add_data(levels).unwrap().add_op(OpFieldDefine).unwrap().drain();
        let (result, used) = run(&script(Some((p, levels)), inputs).drain(), true, u64::MAX);
        assert!(matches!(result, Ok(()) | Err(TxScriptError::EvalFalse)), "{result:?}");
        actual.push(used - run(&define, true, u64::MAX).1 - (degree * p.len()) as u64);
    };
    let qm31 = qm31_levels();
    for gates in [&sum, &horner, &square] {
        for cols in [15, 16, 256, 257] {
            charge(&m31, &[], 1, gates, cols, 0);
            charge(&m31, &qm31, 4, gates, cols, 0);
        }
        for flags in [MASKED, REVERSE, MASKED | REVERSE] {
            charge(&m31, &qm31, 4, gates, 257, flags);
        }
        // Widths that do and do not fill a backend, and towers with and without a quadratic first level.
        for width in [1, 4, 7, 8, 15, 16, 32, 48, 64, 128, 256, 512] {
            let p = modulus(width);
            charge(&p, &[], 1, gates, 257, 0);
            charge(&p, &tower(&p, 2), 2, gates, 17, 0);
            charge(&p, &tower(&p, 3), 3, gates, 17, MASKED);
        }
    }
    assert_eq!(actual, PRICES);
}

#[rustfmt::skip]
const PRICES: [u64; 141] = [
    11_267, 24_461, 8224, 14_664, 21_904, 95_304, 22_111, 95_790, 169_254, 95_790,
    169_254, 38_107, 12_265, 22_727, 22_111, 10_033, 16_217, 38_464, 12_649, 23_444,
    22_468, 10_417, 16_934, 65_230, 18_523, 37_580, 49_234, 16_291, 31_070, 88_674,
    25_857, 53_498, 245_470, 61_261, 138_416, 229_474, 59_029, 131_906, 758_754, 181_533,
    422_930, 2_808_034, 651_181, 1_541_810, 10_869_474, 2_489_037, 5_926_898,
    10_931, 23_117, 9717, 24_338, 24_333, 128_429, 24_895, 131_726, 172_808, 171_818,
    172_808, 32_955, 15_531, 25_290, 24_895, 14_291, 23_430, 35_424, 16_999, 31_274,
    27_364, 15_759, 29_414, 63_758, 32_949, 62_885, 55_698, 31_709, 59_444, 102_882,
    59_043, 117_776, 268_766, 145_023, 304_121, 260_706, 143_783, 300_680, 830_178, 433_551,
    931_448, 2_984_418, 1_494_239, 3_252_824, 11_354_082, 5_540_223, 12_134_936,
    11_267, 24_461, 11_714, 25_778, 118_994, 341_858, 119_441, 343_175, 343_175, 343_175,
    343_175, 135_437, 17_399, 27_930, 119_441, 15_167, 24_582, 139_549, 18_759, 33_914,
    123_553, 16_527, 30_566, 217_207, 40_743, 72_041, 201_211, 38_511, 68_693, 310_757,
    70_565, 137_123, 663_133, 170_961, 349_835, 647_137, 168_729, 346_487, 1_789_049, 501_281,
    1_055_231, 5_949_481, 1_711_281, 3_632_783, 21_776_777, 6_310_865, 13_428_143,
];
