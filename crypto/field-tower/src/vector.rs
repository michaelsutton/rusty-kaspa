//! Vector operations over a tower. A dot product sums its products before it reduces them.

use super::{Base, Terms, Tower, TowerError, reduction_index};
use alloc::{vec, vec::Vec};

/// A base ring that can sum products and reduce the sum once.
pub trait SumBase: Base {
    type Sum: Clone;

    fn sum_zero(&self) -> Self::Sum;

    /// Adds a * b to the sum. The backend must not overflow for any number of products a caller can encode.
    fn sum_add_mul(&self, sum: &mut Self::Sum, a: &Self::E, b: &Self::E);
    fn sum_reduce(&self, sum: &Self::Sum) -> Self::E;
}

/// The work in a vector operation, counted in base ring operations. Prices are derived from it.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct VectorCounts {
    /// Base coefficients decoded from the operands.
    pub decoded: u128,
    /// Products added to a sum.
    pub products: u128,
    /// Sums reduced to a base coefficient.
    pub sums: u128,
    /// Products that are reduced one at a time.
    pub reduced_products: u128,
    /// Base coefficients in the result.
    pub encoded: u128,
}

impl<B: Base<E = E>, E: Clone + PartialEq> Tower<B, E> {
    /// Returns the level and degree of each of `count` equally wide elements.
    fn elements(&self, len: usize, count: usize) -> Result<(usize, usize), TowerError> {
        if count == 0 || !len.is_multiple_of(count) {
            return Err(TowerError::InvalidOperandWidth);
        }
        self.level(len / count).map(|(level, degree, _)| (level, degree))
    }

    /// Returns the length of an unreduced product at a level and the products needed to reduce it.
    fn unreduced(&self, level: usize) -> (usize, u128) {
        let (mut span, mut reductions, mut products) = (1, 0u128, 1u128);
        for ((k, terms), index) in self.levels[..level].iter().zip(&self.index) {
            reductions = (2 * k - 1) as u128 * reductions + ((k - 1) * terms.len()) as u128 * products;
            products = index.products;
            span *= 2 * k - 1;
        }
        (span, reductions)
    }

    /// Returns the counts for [`Self::dot`], or an error if the operand lengths do not match.
    pub fn dot_counts(&self, a: usize, b: usize, n: usize, m: usize) -> Result<VectorCounts, TowerError> {
        let (ta, da) = self.elements(a, n.checked_mul(m).ok_or(TowerError::InvalidOperandWidth)?)?;
        let (tb, db) = self.elements(b, n)?;
        let (span, reductions) = self.unreduced(ta.min(tb));
        let (rows, pairs, blocks) = (m as u128, n as u128 * m as u128, (da.max(db) / da.min(db)) as u128);
        Ok(VectorCounts {
            decoded: pairs * da as u128 + n as u128 * db as u128,
            products: pairs * (da * db) as u128,
            sums: rows * blocks * span as u128,
            reduced_products: rows * blocks * reductions,
            encoded: rows * da.max(db) as u128,
        })
    }

    /// Returns the counts for [`Self::bit_product`], as if every base were selected.
    pub fn bit_product_counts(&self, init: usize, bases: usize, n: usize, m: usize) -> Result<VectorCounts, TowerError> {
        let (_, di) = self.elements(init, m)?;
        let (tb, db) = self.elements(bases, n.checked_mul(m).ok_or(TowerError::InvalidOperandWidth)?)?;
        let (rows, pairs, degree) = (m as u128, n as u128 * m as u128, di.max(db));
        let products = if tb == 0 { 1 } else { self.index[tb - 1].products };
        Ok(VectorCounts {
            decoded: rows * di as u128 + pairs * db as u128,
            reduced_products: pairs * (degree / db) as u128 * products,
            encoded: rows * degree as u128,
            ..Default::default()
        })
    }

    /// Reduces an unreduced product into `out`. Lower levels are reduced first.
    fn collapse(base: &B, levels: &[(usize, Terms<E>)], span: usize, product: &[E], out: &mut [E], scratch: &mut [E]) {
        let Some(((k, terms), lower)) = levels.split_last() else {
            out[0] = base.add(&out[0], &product[0]);
            return;
        };
        let (k, stride, span) = (*k, out.len() / k, span / (2 * k - 1));
        let (high, rest) = scratch.split_at_mut((k - 1) * stride);
        high.fill_with(|| base.zero());
        for (power, part) in product.chunks_exact(span).enumerate() {
            Self::collapse(base, lower, span, part, Self::coefficient(out, high, stride, power), rest);
        }
        // The same descending substitution as in `add_product`.
        for m in (k..2 * k - 1).rev() {
            let (pending, leading) = high.split_at_mut((m - k) * stride);
            for (i, coefficient) in terms {
                let target = Self::coefficient(out, pending, stride, reduction_index(m, k, *i));
                Self::add_product(base, lower, lower.len(), coefficient, &leading[..stride], target, rest);
            }
        }
    }
}

/// Elements that are decoded and summed together, to bound the buffer and stay in the cache.
const CHUNK: usize = 256;

impl<B: SumBase<E = E>, E: Clone + PartialEq> Tower<B, E> {
    /// Multiplies an m by n matrix, given by rows, by a vector of n elements.
    pub fn dot(&mut self, a: &[u8], b: &[u8], n: usize, m: usize) -> Result<Vec<u8>, TowerError> {
        let (ta, da) = self.elements(a.len(), n.checked_mul(m).ok_or(TowerError::InvalidOperandWidth)?)?;
        let (tb, db) = self.elements(b.len(), n)?;
        let (depth, short, degree) = (ta.min(tb), da.min(db), da.max(db));
        let Self { base, width, levels, result, scratch, .. } = self;
        let (levels, out) = (&levels[..depth], &mut result[..degree]);

        // Coefficient i of an element sits at slots[i], so a product of i and j belongs at slots[i] + slots[j].
        let (mut slots, mut span) = (vec![0], 1);
        for (k, _) in levels {
            slots = (0..*k).flat_map(|power| slots.iter().map(move |slot| slot + power * span)).collect();
            span *= 2 * k - 1;
        }
        let slot = |i: usize| i / short * span + slots[i % short];

        let mut vector = vec![base.zero(); n * db];
        Self::decode(base, *width, b, &mut vector)?;
        let mut row = vec![base.zero(); n.min(CHUNK) * da];
        let mut sums = vec![base.sum_zero(); degree / short * span];
        let mut reduced = vec![base.zero(); span];
        let mut bytes = Vec::with_capacity(m * degree * *width);
        for encoded in a.chunks_exact(n * da * *width) {
            sums.fill(base.sum_zero());
            for (encoded, ys) in encoded.chunks(CHUNK * da * *width).zip(vector.chunks(CHUNK * db)) {
                let xs = &mut row[..ys.len() / db * da];
                Self::decode(base, *width, encoded, xs)?;
                for i in 0..da {
                    for j in 0..db {
                        // The sum is local so that it can stay in registers.
                        let mut sum = sums[slot(i) + slot(j)].clone();
                        for (x, y) in xs[i..].iter().step_by(da).zip(ys[j..].iter().step_by(db)) {
                            base.sum_add_mul(&mut sum, x, y);
                        }
                        sums[slot(i) + slot(j)] = sum;
                    }
                }
            }
            out.fill_with(|| base.zero());
            for (sums, out) in sums.chunks_exact(span).zip(out.chunks_exact_mut(short)) {
                reduced.iter_mut().zip(sums).for_each(|(reduced, sum)| *reduced = base.sum_reduce(sum));
                Self::collapse(base, levels, span, &reduced, out, scratch);
            }
            out.iter().for_each(|value| base.encode(value, &mut bytes));
        }
        Ok(bytes)
    }
}

impl<B: Base<E = E>, E: Clone + PartialEq> Tower<B, E> {
    /// Multiplies each of m elements by those of its n bases whose bit is set in `bits`.
    pub fn bit_product(&mut self, init: &[u8], bases: &[u8], bits: u64, n: usize, m: usize) -> Result<Vec<u8>, TowerError> {
        let (_, di) = self.elements(init.len(), m)?;
        let (tb, db) = self.elements(bases.len(), n.checked_mul(m).ok_or(TowerError::InvalidOperandWidth)?)?;
        // The running value keeps one width, so a narrow initial value is padded.
        let degree = di.max(db);
        let Self { base, width, levels, lhs, rhs, result, scratch, .. } = self;
        let mut bytes = Vec::with_capacity(m * degree * *width);
        for (init, bases) in init.chunks_exact(di * *width).zip(bases.chunks_exact(n * db * *width)) {
            Self::decode(base, *width, init, &mut lhs[..di])?;
            lhs[di..degree].fill_with(|| base.zero());
            for (i, factor) in bases.chunks_exact(db * *width).enumerate() {
                // Bases that are not selected must also be canonical.
                Self::decode(base, *width, factor, &mut rhs[..db])?;
                if bits.checked_shr(i as u32).is_some_and(|bits| bits & 1 == 1) {
                    Self::mul(base, levels, tb, &rhs[..db], &lhs[..degree], &mut result[..degree], scratch);
                    core::mem::swap(lhs, result);
                }
            }
            lhs[..degree].iter().for_each(|value| base.encode(value, &mut bytes));
        }
        Ok(bytes)
    }
}
