//! Runs random plans on the original `ResidueTower::reduce` and on this version.

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() >> 20) as usize % n
    }

    /// Coefficients at and below the modulus, sometimes one that is not canonical.
    fn elements(&mut self, p: &[u8], count: usize) -> Vec<u8> {
        let mut out = vec![];
        for _ in 0..count {
            let mut value = p.to_vec();
            if self.below(2_000) > 0 {
                let i = value.iter().position(|b| *b > 0).unwrap();
                value[..i].fill(0xff);
                value[i] -= 1;
                if self.below(3) > 0 {
                    let top = value.len() - 1;
                    value[..top].fill_with(|| self.next() as u8);
                    value[top] = self.below(usize::from(p[top])) as u8;
                }
            }
            out.extend(value);
        }
        out
    }
}

fn small(p: &[u8], values: &[u8]) -> Vec<u8> {
    values.iter().flat_map(|value| [&[*value][..], &vec![0; p.len() - 1]].concat()).collect()
}

fn main() {
    let mut rng = Rng(0x1234_5678_9abc_def1);
    let (mut equal, mut errors, mut deferred) = (0, 0, 0);
    // 17, Mersenne-31, BabyBear, KoalaBear, a 32-bit, Goldilocks and wider moduli.
    let moduli = [
        vec![17],
        vec![0xff, 0xff, 0xff, 0x7f],
        vec![1, 0, 0, 0x78],
        vec![1, 0, 0, 0x7f],
        vec![0xfb, 0xff, 0xff, 0xff],
        vec![1, 0, 0, 0, 0xff, 0xff, 0xff, 0xff],
        vec![0xff; 16],
        vec![0xed; 32],
        vec![0xef; 48],
    ];
    for p in &moduli {
        let towers = [
            ([&[2][..], &small(p, &[2, 0]), &[2], &small(p, &[2, 1, 0, 0])].concat(), [1, 2, 4]),
            ([&[3][..], &small(p, &[1, 5, 3]), &[2], &small(p, &[1, 0, 2, 0, 3, 0])].concat(), [1, 3, 6]),
        ];
        for (levels, degrees) in &towers {
            let mut old = original::ResidueTower::define(p, levels).unwrap();
            let mut new = changed::ResidueTower::define(p, levels).unwrap();
            for case in 0..6_000 {
                let count = 1 + rng.below(8);
                let late = rng.below(4) > 0;
                let mut gates: Vec<[u8; 3]> = (0..count)
                    .map(|i| {
                        let mut source = || match rng.below(3 + i) {
                            0 if late && i + 2 < count => 1,
                            register => register as u8,
                        };
                        let [lhs, rhs] = [source(), source()];
                        [rng.below(3) as u8, if late && i + 1 == count { 0 } else { lhs }, rhs]
                    })
                    .collect();
                match case % 6 {
                    0 => gates = vec![[2, 0, 1], [0, 3, 2]],
                    1 => gates = vec![[2, 1, 2], [0, 0, 3]],
                    2 => gates = vec![[2, 0, 1]],
                    _ => {}
                }
                let modes = [if case % 6 == 0 { 2 } else { rng.below(3) }, rng.below(4)];
                let (rows, cols) = (if rng.below(100) == 0 { 257 } else { 1 + rng.below(5) }, if rng.below(3) == 0 { 1 + rng.below(16) } else { 16 + rng.below(60) });
                let a = rng.below(3);
                let b = if modes[1] == 3 { 0 } else { rng.below(3) };
                let state = a.max(b) + rng.below(3 - a.max(b));
                let mut input = |mode: usize, level: usize| rng.elements(p, [rows * cols, cols, 1, 0][mode] * degrees[level]);
                let (left, right) = (input(modes[0], a), input(modes[1], b));
                let seeds = rng.elements(p, rows * degrees[state]);
                let mut mask: Vec<u8> = vec![];
                if rng.below(2) == 0 {
                    mask = (0..cols.div_ceil(8)).map(|_| rng.next() as u8).collect();
                    if cols % 8 != 0 {
                        *mask.last_mut().unwrap() &= (1 << (cols % 8)) - 1;
                    }
                }
                let reverse = rng.below(2) == 0;
                macro_rules! plan {
                    ($krate:ident, $gates:ident) => {{
                        use $krate::{FieldOp, Gate, InputMode, Reduction};
                        $gates = gates
                            .iter()
                            .map(|&[op, lhs, rhs]| {
                                let op = [FieldOp::Add, FieldOp::Sub, FieldOp::Mul][usize::from(op)];
                                Gate { op, lhs, rhs }
                            })
                            .collect::<Vec<_>>();
                        let mode = |i| [InputMode::Matrix, InputMode::Vector, InputMode::Scalar, InputMode::Absent][i];
                        let levels = [state as u8, a as u8, b as u8];
                        Reduction { rows: rows as u16, cols: cols as u16, levels, modes: modes.map(mode), reverse, gates: &$gates }
                    }};
                }
                let (old_gates, new_gates);
                let old_plan = plan!(original, old_gates);
                let new_plan = plan!(changed, new_gates);
                let expected = old.reduce(&old_plan, &seeds, &left, &right, &mask).map_err(|e| format!("{e:?}"));
                for defer in [false, true] {
                    let result = new.reduce(&new_plan, &seeds, &left, &right, &mask, defer).map_err(|e| format!("{e:?}"));
                    assert_eq!(result, expected, "{p:?} {gates:?} {rows} x {cols}, defer {defer}");
                }
                match expected {
                    Ok(_) => {
                        equal += 1;
                        deferred += usize::from(new.reduce_counts(&new_plan, false, !mask.is_empty(), true).is_some());
                    }
                    Err(_) => errors += 1,
                }
            }
        }
    }
    println!("{equal} equal results, {deferred} of them with deferred reductions, and {errors} equal errors");
    assert!(equal > 50_000 && deferred > 20_000 && errors > 100);
}
