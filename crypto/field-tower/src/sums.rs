//! Sums of products that are reduced once.

use crate::{Base, FieldOp, Terms, coefficients::Residues, reduce::Operand, word::Word};
use alloc::vec::Vec;
use core::convert::Infallible;
use ruint::Uint;

/// A base ring for [`crate::Reduction`]. The reductions only see its elements, so a backend chooses its own width and
/// encoding, such as packed bits for a binary field.
pub trait SumBase: Base {
    /// Must hold 2^64 products of canonical coefficients.
    type Sum: Clone;
    /// `Infallible` if there is none.
    type Kernel: Kernel<Self::E>;

    /// The multiplicative identity.
    fn one(&self) -> Self::E;
    fn sum_zero(&self) -> Self::Sum;

    fn sum_add_mul(&self, sum: &mut Self::Sum, a: &Self::E, b: &Self::E);
    /// Returns the sum of the products as a canonical coefficient, which is zero after [`Self::sum_zero`].
    fn sum_reduce(&self, sum: &Self::Sum) -> Self::E;

    /// Faster arithmetic for this tower, if there is any. The price depends on whether there is.
    fn kernel(&self, _levels: &[(usize, Terms<Self::E>)]) -> Option<Self::Kernel> {
        None
    }

    /// Appends the encoding of every value.
    fn encode_all(&self, values: &[Self::E], out: &mut Vec<u8>) {
        values.iter().for_each(|value| self.encode(value, out));
    }

    /// Decodes one value for each entry of `out`. Returns false if one is not canonical.
    fn decode_all(&self, bytes: &[u8], out: &mut [Self::E]) -> bool {
        bytes.chunks_exact(self.width()).zip(out).all(|(bytes, out)| self.decode(bytes).map(|value| *out = value).is_some())
    }
}

/// Arithmetic of one tower on many cells at a time.
pub trait Kernel<E> {
    fn apply(&self, op: FieldOp, count: usize, x: Operand<'_, E>, y: Operand<'_, E>, out: &mut [E]);
    /// Writes the sum of the products of `count` cells.
    fn sum(&self, count: usize, x: Operand<'_, E>, y: Operand<'_, E>, out: &mut [E]);
}

impl<E> Kernel<E> for Infallible {
    fn apply(&self, _: FieldOp, _: usize, _: Operand<'_, E>, _: Operand<'_, E>, _: &mut [E]) {
        match *self {}
    }

    fn sum(&self, _: usize, _: Operand<'_, E>, _: Operand<'_, E>, _: &mut [E]) {
        match *self {}
    }
}

impl Kernel<u64> for Word {
    fn apply(&self, op: FieldOp, count: usize, x: Operand<'_, u64>, y: Operand<'_, u64>, out: &mut [u64]) {
        self.apply(op, count, x, y, out);
    }

    fn sum(&self, count: usize, x: Operand<'_, u64>, y: Operand<'_, u64>, out: &mut [u64]) {
        self.sum(count, x, y, out);
    }
}

#[derive(Clone, Copy)]
pub struct WideSum {
    low: u128,
    high: u64,
}

impl SumBase for Residues<u64> {
    type Sum = WideSum;
    type Kernel = Word;

    fn kernel(&self, levels: &[(usize, Terms<u64>)]) -> Option<Word> {
        if self.width() == 4 { Word::recognize(self.modulus, levels) } else { None }
    }

    fn encode_all(&self, values: &[u64], out: &mut Vec<u8>) {
        if self.width() == 4 {
            out.extend(values.iter().flat_map(|value| (*value as u32).to_le_bytes()));
        } else {
            values.iter().for_each(|value| self.encode(value, out));
        }
    }

    fn decode_all(&self, bytes: &[u8], out: &mut [u64]) -> bool {
        if self.width() != 4 {
            return bytes
                .chunks_exact(self.width())
                .zip(out)
                .all(|(bytes, out)| self.decode(bytes).map(|value| *out = value).is_some());
        }
        let mut invalid = false;
        for (bytes, out) in bytes.as_chunks::<4>().0.iter().zip(out) {
            *out = u32::from_le_bytes(*bytes).into();
            invalid |= *out >= self.modulus;
        }
        !invalid
    }

    fn one(&self) -> u64 {
        1
    }

    fn sum_zero(&self) -> WideSum {
        WideSum { low: 0, high: 0 }
    }

    #[inline(always)]
    fn sum_add_mul(&self, sum: &mut WideSum, a: &u64, b: &u64) {
        let (low, carry) = sum.low.overflowing_add(u128::from(*a) * u128::from(*b));
        sum.low = low;
        sum.high += u64::from(carry);
    }

    fn sum_reduce(&self, sum: &WideSum) -> u64 {
        let modulus = u128::from(self.modulus);
        if sum.high == 0 {
            return (sum.low % modulus) as u64;
        }
        let step = |rest: u64, word: u64| ((u128::from(rest) << 64 | u128::from(word)) % modulus) as u64;
        step(step(sum.high % self.modulus, (sum.low >> 64) as u64), sum.low as u64)
    }
}

macro_rules! wide_sums {
    ($($bits:literal, $limbs:literal => $sum_bits:literal, $sum_limbs:literal;)+) => {$(
        impl SumBase for Residues<Uint<$bits, $limbs>> {
            type Sum = [u64; $sum_limbs];
            type Kernel = Infallible;

            fn one(&self) -> Self::E {
                Uint::from(1u64)
            }

            fn sum_zero(&self) -> Self::Sum {
                [0; $sum_limbs]
            }

            #[inline]
            fn sum_add_mul(&self, sum: &mut Self::Sum, a: &Self::E, b: &Self::E) {
                add_product(sum, a.as_limbs(), b.as_limbs());
            }

            fn sum_reduce(&self, sum: &Self::Sum) -> Self::E {
                let modulus = Uint::<$sum_bits, $sum_limbs>::from_limbs_slice(self.modulus.as_limbs());
                let rest = Uint::<$sum_bits, $sum_limbs>::from_limbs(*sum) % modulus;
                Uint::from_limbs_slice(&rest.as_limbs()[..$limbs])
            }

            // Reading a full number is faster than reading a part of one.
            fn decode_all(&self, bytes: &[u8], out: &mut [Self::E]) -> bool {
                let mut full = [0; $bits / 8];
                bytes.chunks_exact(self.width()).zip(out).all(|(bytes, out)| {
                    full[..bytes.len()].copy_from_slice(bytes);
                    *out = Uint::from_le_bytes(full);
                    *out < self.modulus
                })
            }
        }
    )+};
}

wide_sums! {
    128, 2 => 320, 5;
    256, 4 => 576, 9;
    512, 8 => 1088, 17;
    1024, 16 => 2112, 33;
    2048, 32 => 4160, 65;
    4096, 64 => 8256, 129;
}

#[inline]
fn add_product(sum: &mut [u64], a: &[u64], b: &[u64]) {
    for (i, x) in a.iter().enumerate() {
        let (row, rest) = sum[i..].split_at_mut(b.len());
        let mut carry = 0u64;
        for (entry, y) in row.iter_mut().zip(b) {
            let value = u128::from(*x) * u128::from(*y) + u128::from(*entry) + u128::from(carry);
            *entry = value as u64;
            carry = (value >> 64) as u64;
        }
        for entry in rest {
            let (value, overflow) = entry.overflowing_add(carry);
            *entry = value;
            if !overflow {
                break;
            }
            carry = 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Base;

    fn check<E: Copy + PartialEq + core::fmt::Debug>(base: Residues<E>, count: usize)
    where
        Residues<E>: SumBase<E = E>,
    {
        let largest = base.sub(&base.zero(), &base.decode(&one(base.width())).unwrap());
        let (mut sum, mut expected) = (base.sum_zero(), base.zero());
        assert_eq!(base.sum_reduce(&sum), expected);
        for _ in 0..count {
            base.sum_add_mul(&mut sum, &largest, &largest);
            expected = base.add_mul(&expected, &largest, &largest);
            assert_eq!(base.sum_reduce(&sum), expected);
        }
    }

    fn one(width: usize) -> alloc::vec::Vec<u8> {
        (0..width).map(|i| u8::from(i == 0)).collect()
    }

    #[test]
    fn sums_of_largest_products_do_not_overflow() {
        for modulus in [2u64, 3, (1 << 31) - 1, u64::from(u32::MAX), 1 << 32, (1 << 32) + 1, u64::MAX - 1, u64::MAX] {
            check(Residues::<u64>::new(&modulus.to_le_bytes()[..modulus.ilog2() as usize / 8 + 1]), 1_000);
        }
        macro_rules! check_wide {
            ($($bits:literal, $limbs:literal);+) => {$(
                check(Residues::<Uint<$bits, $limbs>>::new(&[0xff; $bits / 8]), 20);
                check(Residues::<Uint<$bits, $limbs>>::new(&[&[0; $bits / 8 - 1][..], &[0x80]].concat()), 20);
            )+};
        }
        check_wide!(128, 2; 256, 4; 512, 8; 1024, 16; 2048, 32; 4096, 64);
    }

    #[test]
    fn full_word_sums_are_reduced() {
        for modulus in [2u64, 3, (1 << 31) - 1, 1 << 32, 0xffff_ffff_0000_0001, u64::MAX] {
            let base = Residues::<u64>::new(&modulus.to_le_bytes()[..modulus.ilog2() as usize / 8 + 1]);
            let word = ((1u128 << 64) % u128::from(modulus)) as u64;
            let cube = base.mul(&base.mul(&word, &word), &word);
            let expected = base.sub(&cube, &(1 % modulus));
            assert_eq!(base.sum_reduce(&WideSum { low: u128::MAX, high: u64::MAX }), expected, "{modulus}");
        }
    }
}
