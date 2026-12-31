//! A backend with its own width and encoding: elements of a binary field packed as bits.
#![cfg(feature = "residues")]

use core::convert::Infallible;
use kaspa_field_tower::{Base, FieldOp, Gate, InputMode, Reduction, ResidueTower, SumBase, Tower};

/// GF(2)[x] / (x^degree + relation). Bit i is the coefficient of x^i.
struct Packed {
    degree: usize,
    relation: u128,
}

impl Packed {
    fn times_x(&self, a: u128) -> u128 {
        let top = a >> (self.degree - 1) & 1;
        let mask = u128::MAX >> (128 - self.degree);
        (a << 1 & mask) ^ (top * self.relation)
    }
}

impl Base for Packed {
    type E = u128;

    fn width(&self) -> usize {
        self.degree.div_ceil(8)
    }
    fn decode(&self, bytes: &[u8]) -> Option<u128> {
        let mut word = [0; 16];
        word[..bytes.len()].copy_from_slice(bytes);
        let value = u128::from_le_bytes(word);
        (value <= u128::MAX >> (128 - self.degree)).then_some(value)
    }
    fn encode(&self, e: &u128, out: &mut Vec<u8>) {
        out.extend_from_slice(&e.to_le_bytes()[..self.width()]);
    }
    fn zero(&self) -> u128 {
        0
    }
    fn add(&self, a: &u128, b: &u128) -> u128 {
        a ^ b
    }
    fn sub(&self, a: &u128, b: &u128) -> u128 {
        a ^ b
    }
    fn mul(&self, a: &u128, b: &u128) -> u128 {
        (0..self.degree).rev().fold(0, |sum, i| self.times_x(sum) ^ (((b >> i) & 1) * a))
    }
}

impl SumBase for Packed {
    type Sum = u128;
    type Kernel = Infallible;

    fn one(&self) -> u128 {
        1
    }
    fn sum_zero(&self) -> u128 {
        0
    }
    fn sum_add_mul(&self, sum: &mut u128, a: &u128, b: &u128) {
        *sum ^= self.mul(a, b);
    }
    fn sum_reduce(&self, sum: &u128) -> u128 {
        *sum
    }
}

fn unpack(bytes: &[u8], degree: usize) -> Vec<u8> {
    let element = |bytes: &[u8]| (0..degree).map(|i| bytes[i / 8] >> (i % 8) & 1).collect::<Vec<_>>();
    bytes.chunks_exact(degree.div_ceil(8)).flat_map(element).collect()
}

/// The same plans over packed elements and over one byte for each bit.
#[test]
fn packed_elements_match_bytes() {
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut random = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let gates = |gates: &[(FieldOp, u8, u8)]| gates.iter().map(|&(op, lhs, rhs)| Gate { op, lhs, rhs }).collect::<Vec<_>>();
    let plans = [
        ([InputMode::Matrix, InputMode::Vector], gates(&[(FieldOp::Mul, 1, 2), (FieldOp::Add, 0, 3)])),
        ([InputMode::Scalar, InputMode::Matrix], gates(&[(FieldOp::Mul, 0, 1), (FieldOp::Sub, 3, 2)])),
        ([InputMode::Matrix, InputMode::Vector], gates(&[(FieldOp::Mul, 0, 1), (FieldOp::Mul, 3, 0), (FieldOp::Add, 4, 2)])),
    ];
    for (degree, relation) in [(3usize, 0b011u128), (8, 0x1b), (12, 0x09), (128, 0x87)] {
        // One level above the packed field: y^2 = y + x.
        let width = degree.div_ceil(8);
        let mut upper = vec![0; 2 * width];
        (upper[0], upper[width]) = (2, 1);
        let mut packed = Tower::new(Packed { degree, relation }, &[&[2][..], &upper].concat()).unwrap();
        let first = [&[degree as u8][..], &unpack(&relation.to_le_bytes()[..width], degree)].concat();
        let mut bytes = ResidueTower::define(&[2], &[&first[..], &[2], &unpack(&upper, degree)].concat()).unwrap();

        for (rows, cols) in [(1u16, 1u16), (3, 5), (2, 20)] {
            for (modes, gates) in &plans {
                for levels in [[0, 0, 0], [1, 1, 0], [1, 0, 1], [1, 1, 1]] {
                    let mut element = || (u128::from(random()) << 64 | u128::from(random())) & (u128::MAX >> (128 - degree));
                    let mut elements = |count: usize, level: u8| {
                        (0..count << level).flat_map(|_| element().to_le_bytes()[..width].to_vec()).collect::<Vec<_>>()
                    };
                    let count = |mode| match mode {
                        InputMode::Matrix => usize::from(rows * cols),
                        InputMode::Vector => usize::from(cols),
                        InputMode::Scalar | InputMode::Absent => 1,
                    };
                    let seeds = elements(rows.into(), levels[0]);
                    let (a, b) = (elements(count(modes[0]), levels[1]), elements(count(modes[1]), levels[2]));
                    let plan = Reduction { rows, cols, levels, modes: *modes, reverse: levels[1] == 1, gates };
                    let mask = if levels[2] == 0 { vec![] } else { [0x5d, 0x3e, 0x0b][..usize::from(cols).div_ceil(8)].to_vec() };
                    let mask: Vec<u8> = mask.iter().map(|byte| if cols < 8 { byte & ((1 << cols) - 1) } else { *byte }).collect();
                    // The packed field is level 0 of its tower and level 1 over GF(2).
                    let above = Reduction { levels: levels.map(|level| level + 1), ..plan };
                    let expected =
                        bytes.reduce(&above, &unpack(&seeds, degree), &unpack(&a, degree), &unpack(&b, degree), &mask, false);
                    for defer in [false, true] {
                        let result = packed.reduce(&plan, &seeds, &a, &b, &mask, defer).unwrap();
                        assert_eq!(unpack(&result, degree), *expected.as_ref().unwrap(), "{degree} {rows} {cols} {levels:?}");
                    }
                }
            }
        }
    }
}
