//! Faster products for moduli between 2^24 and 2^31 and binomial towers of degree 2, 3, 4, 2 x 2, 3 x 2 and 2 x 3.
//! The results are those of the generic tower. Release builds check overflows, which these sums cannot reach:
//! p^2 is below 2^62, and a slot holds at most 4 p^2 or has 128 bits.
//! The loops use indices because the extraction to Lean supports them.
#![allow(clippy::needless_range_loop)]

use super::{FieldOp, Terms, reduce::Operand};

#[derive(Clone, Copy)]
struct Modulus {
    p: u64,
    inverse: u64,
    word: u64,
}

impl Modulus {
    #[inline(always)]
    fn reduce(self, x: u64) -> u64 {
        let quotient = (u128::from(x).wrapping_mul(u128::from(self.inverse)) >> 64) as u64;
        let rest = x.wrapping_sub(quotient.wrapping_mul(self.p));
        rest.min(rest.wrapping_sub(self.p))
    }

    #[inline(always)]
    fn reduce_wide(self, x: u128) -> u64 {
        let high = self.reduce((x >> 64) as u64);
        self.reduce(high.wrapping_mul(self.word).wrapping_add(self.reduce(x as u64)))
    }

    #[inline(always)]
    fn add(self, a: u64, b: u64) -> u64 {
        let sum = a.wrapping_add(b);
        sum.min(sum.wrapping_sub(self.p))
    }

    #[inline(always)]
    fn sub(self, a: u64, b: u64) -> u64 {
        let difference = a.wrapping_sub(b);
        difference.min(difference.wrapping_add(self.p))
    }
}

/// The number of slots of a product in the first level, for the largest degree.
const SLOTS: usize = 7;

/// `K1` and `K2` are the degrees of the two levels, `r1` and `r2` the constants of their relations.
#[derive(Clone, Copy)]
pub struct Shape<const K1: usize, const K2: usize> {
    modulus: Modulus,
    r1: u64,
    r2: [u64; K1],
    /// Whether `r2` is an element of the base field.
    plain: bool,
}

pub enum Word {
    Two(Shape<2, 1>),
    Three(Shape<3, 1>),
    Four(Shape<4, 1>),
    TwoTwo(Shape<2, 2>),
    ThreeTwo(Shape<3, 2>),
    TwoThree(Shape<2, 3>),
}

macro_rules! each_shape {
    ($word:expr, $shape:ident => $body:expr) => {
        match $word {
            Word::Two($shape) => $body,
            Word::Three($shape) => $body,
            Word::Four($shape) => $body,
            Word::TwoTwo($shape) => $body,
            Word::ThreeTwo($shape) => $body,
            Word::TwoThree($shape) => $body,
        }
    };
}

/// Whether a relation has only a constant term.
fn is_constant(terms: &Terms<u64>) -> bool {
    terms.is_empty() || (terms.len() == 1 && terms[0].0 == 0)
}

fn constant<const D: usize>(terms: &Terms<u64>) -> [u64; D] {
    let mut out = [0; D];
    if !terms.is_empty() {
        out.copy_from_slice(&terms[0].1);
    }
    out
}

impl<const K1: usize, const K2: usize> Shape<K1, K2> {
    fn new(modulus: Modulus, first: [u64; 1], r2: [u64; K1]) -> Self {
        let mut plain = true;
        for j in 1..K1 {
            plain &= r2[j] == 0;
        }
        Self { modulus, r1: first[0], r2, plain }
    }
}

impl Word {
    pub(super) fn recognize(p: u64, levels: &[(usize, Terms<u64>)]) -> Option<Self> {
        if p <= 1 << 24 || p >= 1 << 31 {
            return None;
        }
        let modulus = Modulus { p, inverse: ((1u128 << 64) / u128::from(p)) as u64, word: ((1u128 << 64) % u128::from(p)) as u64 };
        for i in 0..levels.len() {
            if !is_constant(&levels[i].1) {
                return None;
            }
        }
        if levels.is_empty() {
            return Some(Self::Two(Shape::new(modulus, [0], [0; 2])));
        }
        let first = constant(&levels[0].1);
        if levels.len() == 1 {
            return match levels[0].0 {
                2 => Some(Self::Two(Shape::new(modulus, first, [0; 2]))),
                3 => Some(Self::Three(Shape::new(modulus, first, [0; 3]))),
                4 => Some(Self::Four(Shape::new(modulus, first, [0; 4]))),
                _ => None,
            };
        }
        if levels.len() > 2 {
            return None;
        }
        let second = &levels[1].1;
        match (levels[0].0, levels[1].0) {
            (2, 2) => Some(Self::TwoTwo(Shape::new(modulus, first, constant(second)))),
            (3, 2) => Some(Self::ThreeTwo(Shape::new(modulus, first, constant(second)))),
            (2, 3) => Some(Self::TwoThree(Shape::new(modulus, first, constant(second)))),
            _ => None,
        }
    }

    pub(super) fn apply(&self, op: FieldOp, count: usize, x: Operand<'_, u64>, y: Operand<'_, u64>, out: &mut [u64]) {
        each_shape!(self, shape => match op {
            FieldOp::Mul => shape.mul(count, x, y, out),
            FieldOp::Add => shape.modulus.add_cells(count, x, y, out),
            FieldOp::Sub => shape.modulus.sub_cells(count, x, y, out),
        })
    }

    pub(super) fn sum(&self, count: usize, x: Operand<'_, u64>, y: Operand<'_, u64>, out: &mut [u64]) {
        each_shape!(self, shape => shape.sum(count, x, y, out))
    }
}

/// The coefficients of a level that are missing in a shorter element are zero.
#[inline(always)]
fn coefficient(cell: &[u64], j: usize) -> u64 {
    if j < cell.len() { cell[j] } else { 0 }
}

impl Modulus {
    #[inline(always)]
    fn add_cell(self, x: &[u64], y: &[u64], out: &mut [u64]) {
        for j in 0..out.len() {
            out[j] = self.add(coefficient(x, j), coefficient(y, j));
        }
    }

    #[inline(always)]
    fn sub_cell(self, x: &[u64], y: &[u64], out: &mut [u64]) {
        for j in 0..out.len() {
            out[j] = self.sub(coefficient(x, j), coefficient(y, j));
        }
    }

    fn add_each(self, degree: usize, count: usize, x: Operand<'_, u64>, y: Operand<'_, u64>, out: &mut [u64]) {
        for i in 0..count {
            self.add_cell(x.cell(i), y.cell(i), &mut out[i * degree..(i + 1) * degree]);
        }
    }

    fn add_cells(self, count: usize, x: Operand<'_, u64>, y: Operand<'_, u64>, out: &mut [u64]) {
        let degree = x.degree.max(y.degree);
        if x.stride == degree && y.stride == degree && x.degree == y.degree {
            let len = count * degree;
            self.add_cell(&x.elements[..len], &y.elements[..len], &mut out[..len]);
        } else {
            self.add_each(degree, count, x, y, out);
        }
    }

    fn sub_each(self, degree: usize, count: usize, x: Operand<'_, u64>, y: Operand<'_, u64>, out: &mut [u64]) {
        for i in 0..count {
            self.sub_cell(x.cell(i), y.cell(i), &mut out[i * degree..(i + 1) * degree]);
        }
    }

    fn sub_cells(self, count: usize, x: Operand<'_, u64>, y: Operand<'_, u64>, out: &mut [u64]) {
        let degree = x.degree.max(y.degree);
        if x.stride == degree && y.stride == degree && x.degree == y.degree {
            let len = count * degree;
            self.sub_cell(&x.elements[..len], &y.elements[..len], &mut out[..len]);
        } else {
            self.sub_each(degree, count, x, y, out);
        }
    }

    /// Leaves less than p^2 in slots below 4 p^2.
    #[inline(always)]
    fn tighten(self, slots: &mut [u64; SLOTS]) {
        let square = self.p.wrapping_mul(self.p);
        for slot in 0..SLOTS {
            let value = slots[slot];
            let value = value.min(value.wrapping_sub(square.wrapping_mul(2)));
            slots[slot] = value.min(value.wrapping_sub(square));
        }
    }

    #[inline(always)]
    fn reduce_slots(self, sums: &[u128; SLOTS]) -> [u64; SLOTS] {
        let mut slots = [0; SLOTS];
        for slot in 0..SLOTS {
            slots[slot] = self.reduce_wide(sums[slot]);
        }
        slots
    }

    #[inline(always)]
    fn scale(self, factor: u64, value: &[u64], out: &mut [u64]) {
        for j in 0..value.len() {
            out[j] = self.reduce(factor.wrapping_mul(value[j]));
        }
    }
}

impl<const K1: usize, const K2: usize> Shape<K1, K2> {
    /// Adds the product of two first-level elements to the slots.
    #[inline(always)]
    fn convolve(x: &[u64; K1], y: &[u64; K1], out: &mut [u64; SLOTS]) {
        for a in 0..K1 {
            for b in 0..K1 {
                out[a + b] = out[a + b].wrapping_add(x[a].wrapping_mul(y[b]));
            }
        }
    }

    #[inline(always)]
    fn convolve_wide(x: &[u64; K1], y: &[u64; K1], out: &mut [u128; SLOTS]) {
        for a in 0..K1 {
            for b in 0..K1 {
                out[a + b] = out[a + b].wrapping_add(u128::from(x[a].wrapping_mul(y[b])));
            }
        }
    }

    /// The first-level element at a power of the second level.
    #[inline(always)]
    fn part(cell: &[u64], power: usize) -> [u64; K1] {
        let mut out = [0; K1];
        out.copy_from_slice(&cell[power * K1..(power + 1) * K1]);
        out
    }

    /// A slot that a high power joins holds at most 3 p^2.
    #[inline(always)]
    fn fold_first(&self, product: &[u64; SLOTS]) -> [u64; K1] {
        let m = self.modulus;
        let mut out = [0; K1];
        for j in 0..K1 {
            let high = if j + K1 < 2 * K1 - 1 { self.r1.wrapping_mul(m.reduce(product[j + K1])) } else { 0 };
            out[j] = m.reduce(product[j].wrapping_add(high));
        }
        out
    }

    /// An element of the first level times the constant of the second relation.
    #[inline(always)]
    fn fold_second(&self, high: &[u64; K1]) -> [u64; K1] {
        if !self.plain {
            let mut product = [0; SLOTS];
            Self::convolve(&self.r2, high, &mut product);
            return self.fold_first(&product);
        }
        let mut out = [0; K1];
        for j in 0..K1 {
            out[j] = self.modulus.reduce(high[j].wrapping_mul(self.r2[0]));
        }
        out
    }

    #[inline(always)]
    fn add_first(&self, x: &[u64; K1], y: &[u64; K1]) -> [u64; K1] {
        let mut out = [0; K1];
        for j in 0..K1 {
            out[j] = self.modulus.add(x[j], y[j]);
        }
        out
    }

    /// Writes `POWERS` powers of the second level. The powers from `K2` on are folded.
    #[inline(always)]
    fn join<const POWERS: usize>(&self, mut rows: [[u64; K1]; POWERS], out: &mut [u64]) {
        for power in K2..POWERS {
            rows[power - K2] = self.add_first(&rows[power - K2], &self.fold_second(&rows[power]));
        }
        for power in 0..POWERS.min(K2) {
            out[power * K1..(power + 1) * K1].copy_from_slice(&rows[power]);
        }
    }

    #[inline(always)]
    fn cell_product<const A: usize, const B: usize, const POWERS: usize>(&self, x: &[u64], y: &[u64], out: &mut [u64]) {
        let mut slots = [[0; SLOTS]; POWERS];
        for i in 0..A {
            // A slot holds up to K1 products of each of the i earlier pairs, and K1 more follow.
            if (i + 1) * K1 > 4 {
                self.modulus.tighten(&mut slots[i]);
            }
            let x = Self::part(x, i);
            for j in 0..B {
                Self::convolve(&x, &Self::part(y, j), &mut slots[i + j]);
            }
        }
        let mut rows = [[0; K1]; POWERS];
        for power in 0..POWERS {
            rows[power] = self.fold_first(&slots[power]);
        }
        self.join(rows, out);
    }

    #[inline(always)]
    fn cell_mul(&self, short: usize, wide: usize, x: &[u64], y: &[u64], out: &mut [u64]) {
        if short == 0 {
            self.modulus.scale(x[0], y, out);
        } else if wide == 1 {
            self.cell_product::<1, 1, 1>(x, y, out);
        } else if short == 1 {
            self.cell_product::<1, K2, K2>(x, y, out);
        } else if K2 == 3 {
            self.cell_product::<3, 3, 5>(x, y, out);
        } else {
            self.cell_product::<2, 2, 3>(x, y, out);
        }
    }

    fn mul_ordered(&self, count: usize, short: Operand<'_, u64>, wide: Operand<'_, u64>, out: &mut [u64]) {
        for i in 0..count {
            let out = &mut out[i * wide.degree..(i + 1) * wide.degree];
            self.cell_mul(short.level, wide.level, short.cell(i), wide.cell(i), out);
        }
    }

    fn mul(&self, count: usize, x: Operand<'_, u64>, y: Operand<'_, u64>, out: &mut [u64]) {
        if x.level <= y.level { self.mul_ordered(count, x, y, out) } else { self.mul_ordered(count, y, x, out) }
    }

    #[inline(always)]
    fn add_products<const A: usize, const B: usize, const POWERS: usize>(x: &[u64], y: &[u64], sums: &mut [[u128; SLOTS]; POWERS]) {
        for i in 0..A {
            let x = Self::part(x, i);
            for j in 0..B {
                Self::convolve_wide(&x, &Self::part(y, j), &mut sums[i + j]);
            }
        }
    }

    #[inline(always)]
    fn cell_sums<const A: usize, const B: usize, const POWERS: usize>(
        &self,
        count: usize,
        x: Operand<'_, u64>,
        y: Operand<'_, u64>,
        out: &mut [u64],
    ) {
        let mut sums = [[0; SLOTS]; POWERS];
        for i in 0..count {
            Self::add_products::<A, B, POWERS>(x.cell(i), y.cell(i), &mut sums);
        }
        let mut rows = [[0; K1]; POWERS];
        for power in 0..POWERS {
            rows[power] = self.fold_first(&self.modulus.reduce_slots(&sums[power]));
        }
        self.join(rows, out);
    }

    fn sum_ordered(&self, count: usize, short: Operand<'_, u64>, wide: Operand<'_, u64>, out: &mut [u64]) {
        if short.level == 0 {
            match wide.degree {
                1 => self.scaled_sums::<1>(count, short, wide, out),
                2 => self.scaled_sums::<2>(count, short, wide, out),
                3 => self.scaled_sums::<3>(count, short, wide, out),
                4 => self.scaled_sums::<4>(count, short, wide, out),
                _ => self.scaled_sums::<6>(count, short, wide, out),
            }
        } else if wide.level == 1 {
            self.cell_sums::<1, 1, 1>(count, short, wide, out);
        } else if short.level == 1 {
            self.cell_sums::<1, K2, K2>(count, short, wide, out);
        } else if K2 == 3 {
            self.cell_sums::<3, 3, 5>(count, short, wide, out);
        } else {
            self.cell_sums::<2, 2, 3>(count, short, wide, out);
        }
    }

    fn sum(&self, count: usize, x: Operand<'_, u64>, y: Operand<'_, u64>, out: &mut [u64]) {
        if x.level <= y.level { self.sum_ordered(count, x, y, out) } else { self.sum_ordered(count, y, x, out) }
    }

    #[inline(always)]
    fn add_scaled<const D: usize>(x: &[u64], y: &[u64], sums: &mut [u128; D]) {
        let factor = x[0];
        for j in 0..D {
            sums[j] = sums[j].wrapping_add(u128::from(factor.wrapping_mul(y[j])));
        }
    }

    #[inline(always)]
    fn scaled_sums<const D: usize>(&self, count: usize, short: Operand<'_, u64>, wide: Operand<'_, u64>, out: &mut [u64]) {
        let mut sums = [0; D];
        for i in 0..count {
            Self::add_scaled::<D>(short.cell(i), wide.cell(i), &mut sums);
        }
        for j in 0..D {
            out[j] = self.modulus.reduce_wide(sums[j]);
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::{FieldOp, Gate, InputMode, Reduction, ResidueTower};
    use alloc::{vec, vec::Vec};

    #[test]
    fn kernels_match_separate_operations() {
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut random = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state >> 20
        };
        for p in [(1u32 << 24) + 1, 0x7800_0001, 0x7f00_0001, (1 << 31) - 1] {
            let encode = |values: &[u32]| values.iter().flat_map(|value| value.to_le_bytes()).collect::<Vec<u8>>();
            for (first, second) in [(2usize, 1usize), (3, 1), (4, 1), (2, 2), (3, 2), (2, 3)] {
                for (r1, r2) in
                    [(0, [0; 3]), (2, [5, 0, 0]), (p - 1, [p - 1; 3]), (p - 1, [2, 1, 0]), (7, [0, 0, p - 1]), (3, [1, 1, 0])]
                {
                    let mut levels = vec![first as u8];
                    let mut relation = vec![0; first];
                    relation[0] = r1;
                    levels.extend(encode(&relation));
                    if second > 1 {
                        levels.push(second as u8);
                        relation = r2[..first].to_vec();
                        relation.resize(second * first, 0);
                        levels.extend(encode(&relation));
                    }
                    let mut tower = ResidueTower::define(&p.to_le_bytes(), &levels).unwrap();
                    assert!(tower.has_kernel());
                    let degrees = [1, first, first * second];
                    let top = if second > 1 { 2 } else { 1 };
                    for (a, b) in (0..=top).flat_map(|a| (0..=top).map(move |b| (a, b))) {
                        for (op, cols) in [(FieldOp::Add, 1), (FieldOp::Sub, 1), (FieldOp::Mul, 1), (FieldOp::Mul, 300)] {
                            let mut elements = |level: u8, count: usize| {
                                let largest = random() % 2 == 0;
                                let values = (0..count * degrees[usize::from(level)])
                                    .map(|_| if largest { p - 1 } else { random() as u32 % p });
                                encode(&values.collect::<Vec<_>>())
                            };
                            let (x, y) = (elements(a, cols), elements(b, cols));
                            let gates = [Gate { op, lhs: 1, rhs: 2 }, Gate { op: FieldOp::Add, lhs: 0, rhs: 3 }];
                            let modes = [InputMode::Matrix; 2];
                            let plan =
                                Reduction { rows: 1, cols: cols as u16, levels: [top, a, b], modes, reverse: false, gates: &gates };
                            let zero = vec![0; 4 * degrees[usize::from(top)]];
                            // `apply` uses the generic tower.
                            let expected = x.chunks(x.len() / cols).zip(y.chunks(y.len() / cols)).fold(zero, |sum, (x, y)| {
                                let value = tower.apply(op, x, y).unwrap();
                                tower.apply(FieldOp::Add, &sum, &value).unwrap()
                            });
                            for defer in [false, true] {
                                assert_eq!(
                                    tower.reduce(&plan, &[], &x, &y, &[], defer).unwrap(),
                                    expected,
                                    "{p} {first} {second} {a} {b}"
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn other_towers_have_no_kernel() {
        for (p, levels) in [
            (17u32, vec![]),
            (1 << 24, vec![]),
            (1 << 31, vec![]),
            ((1 << 31) - 1, vec![2, 1, 0, 0, 0, 1, 0, 0, 0]),
            ((1 << 31) - 1, [vec![5, 2], vec![0; 19]].concat()),
        ] {
            let bytes = p.to_le_bytes();
            let len = bytes.iter().rposition(|byte| *byte != 0).unwrap() + 1;
            assert!(!ResidueTower::define(&bytes[..len], &levels).unwrap().has_kernel(), "{p}");
        }
    }
}
