//! Packed binary fields over GF(2): elements are u64 limbs with bit i holding
//! the coefficient of x^i, multiplied carryless and reduced by XOR folding.

// Reference tags:
// [SP800-38D]: NIST SP 800-38D, whose GHASH field is F2[x]/(x^128 + x^7 + x^2 + x + 1).
// [FIPS197 (4.2)]: the AES field F2[x]/(x^8 + x^4 + x^3 + x + 1).
// Code references are formatted as `owner/repo@commit path:lines`.

use std::borrow::Cow;

use crate::TxScriptError;
use kaspa_field_tower::{Base, FieldOp, MAX_DEGREE, TowerError};

/// A binary field F2[x]/(x^k + r(x)) with elements packed into N little-endian
/// 64-bit limbs. Bit i of the limbs is the coefficient of x^i.
pub(super) struct Gf2<const N: usize> {
    k: usize,
    width: usize,
    // table[j - k] holds x^j mod (x^k + r) for j in [k, 2k).
    table: Vec<[u64; N]>,
}

/// 64x64 carryless product into 128 bits. Ported from
/// succinctlabs/flock@d5050a6baa crates/flock-field/src/gf2_128/portable.rs.
fn clmul64_portable(a: u64, b: u64) -> (u64, u64) {
    let mut lo = 0u64;
    let mut hi = 0u64;
    let mut i = 0;
    while i < 64 {
        if (a >> i) & 1 != 0 {
            lo ^= b << i;
            if i != 0 {
                hi ^= b >> (64 - i);
            }
        }
        i += 1;
    }
    (lo, hi)
}

/// 64x64 carryless product into 128 bits, using PCLMULQDQ when the CPU
/// provides it. Gated on the `clmul-simd` feature.
#[cfg(all(feature = "clmul-simd", target_arch = "x86_64"))]
fn clmul64(a: u64, b: u64) -> (u64, u64) {
    use std::arch::x86_64::{_mm_clmulepi64_si128, _mm_cvtsi128_si64, _mm_set_epi64x, _mm_unpackhi_epi64};
    use std::sync::OnceLock;
    static PCLMULQDQ: OnceLock<bool> = OnceLock::new();
    if !*PCLMULQDQ.get_or_init(|| std::arch::is_x86_feature_detected!("pclmulqdq")) {
        return clmul64_portable(a, b);
    }
    // Safety: PCLMULQDQ support was detected once above; the SSE2 lane moves
    // used to place the operands and extract the halves predate it.
    let product = unsafe {
        let lhs = _mm_set_epi64x(0, a as i64);
        let rhs = _mm_set_epi64x(0, b as i64);
        _mm_clmulepi64_si128(lhs, rhs, 0)
    };
    // Safety: SSE2 lane moves, implied by any PCLMULQDQ-capable CPU.
    let hi = unsafe { _mm_cvtsi128_si64(_mm_unpackhi_epi64(product, product)) } as u64;
    (unsafe { _mm_cvtsi128_si64(product) } as u64, hi)
}

/// 64x64 carryless product into 128 bits, using PMULL from the AES extension
/// when the CPU provides it. Gated on the `clmul-simd` feature.
#[cfg(all(feature = "clmul-simd", target_arch = "aarch64"))]
fn clmul64(a: u64, b: u64) -> (u64, u64) {
    use std::sync::OnceLock;
    static PMULL: OnceLock<bool> = OnceLock::new();
    if !*PMULL.get_or_init(|| std::arch::is_aarch64_feature_detected!("aes")) {
        return clmul64_portable(a, b);
    }
    // Safety: the AES extension, whose availability was detected once above,
    // provides the PMULL instruction the helper below targets.
    let product = unsafe { pmull(a, b) };
    (product as u64, (product >> 64) as u64)
}

// Safety: requires PMULL, part of the AES extension.
#[cfg(all(feature = "clmul-simd", target_arch = "aarch64"))]
#[target_feature(enable = "aes")]
unsafe fn pmull(a: u64, b: u64) -> u128 {
    std::arch::aarch64::vmull_p64(a, b)
}

// Without the feature, or on other architectures, the portable kernel stands.
#[cfg(not(all(feature = "clmul-simd", any(target_arch = "x86_64", target_arch = "aarch64"))))]
#[inline(always)]
fn clmul64(a: u64, b: u64) -> (u64, u64) {
    clmul64_portable(a, b)
}

// The bytes of an element span exactly ceil(k / 8) bytes, so only the final
// partial byte can hold a bit at or above x^k.
fn overflows(k: usize, bytes: &[u8]) -> bool {
    !k.is_multiple_of(8) && bytes[k / 8] >> (k % 8) != 0
}

fn limbs_from_bytes<const N: usize>(bytes: &[u8]) -> [u64; N] {
    let mut limbs = [0u64; N];
    for (limb, chunk) in limbs.iter_mut().zip(bytes.chunks(8)) {
        *limb = super::coefficients::word(chunk);
    }
    limbs
}

impl<const N: usize> Gf2<N> {
    /// Builds the field from the packed reduction polynomial r, given as
    /// `ceil(k / 8)` little-endian bytes. Bits at or above x^k are rejected.
    pub(super) fn new(k: usize, r: &[u8]) -> Result<Self, TowerError> {
        if !(2..=255).contains(&k) || N != k.div_ceil(64) {
            return Err(TowerError::MalformedExtension);
        }
        let width = k.div_ceil(8);
        if r.len() != width {
            return Err(TowerError::MalformedExtension);
        }
        if overflows(k, r) {
            return Err(TowerError::NonCanonicalElement);
        }
        let modulus = limbs_from_bytes(r);
        // Every remainder x^j mod (x^k + r) for j in [k, 2k) comes from
        // shifting the previous one and reducing the x^k that appears.
        let mut table = Vec::with_capacity(k);
        table.push(modulus);
        for _ in 1..k {
            let current = *table.last().unwrap();
            let mut next = [0u64; N];
            let mut carry = 0u64;
            for m in 0..N {
                next[m] = (current[m] << 1) | carry;
                carry = current[m] >> 63;
            }
            // The bit at x^k is the carry out of the limbs when k fills them exactly.
            let over = if k.is_multiple_of(64) { carry } else { (next[k / 64] >> (k % 64)) & 1 };
            if over == 1 {
                if !k.is_multiple_of(64) {
                    next[k / 64] &= !(1 << (k % 64));
                }
                for m in 0..N {
                    next[m] ^= modulus[m];
                }
            }
            table.push(next);
        }
        Ok(Self { k, width, table })
    }
}

impl<const N: usize> Base for Gf2<N> {
    type E = [u64; N];

    fn width(&self) -> usize {
        self.width
    }

    fn decode(&self, bytes: &[u8]) -> Option<[u64; N]> {
        if bytes.len() != self.width {
            return None;
        }
        (!overflows(self.k, bytes)).then(|| limbs_from_bytes(bytes))
    }

    fn encode(&self, value: &[u64; N], bytes: &mut Vec<u8>) {
        for (m, limb) in value.iter().enumerate() {
            let take = (self.width - 8 * m).min(8);
            bytes.extend_from_slice(&limb.to_le_bytes()[..take]);
        }
    }

    fn zero(&self) -> [u64; N] {
        [0; N]
    }

    fn add(&self, a: &[u64; N], b: &[u64; N]) -> [u64; N] {
        core::array::from_fn(|m| a[m] ^ b[m])
    }

    fn sub(&self, a: &[u64; N], b: &[u64; N]) -> [u64; N] {
        self.add(a, b)
    }

    fn mul(&self, a: &[u64; N], b: &[u64; N]) -> [u64; N] {
        // Schoolbook carryless product into double-width limbs. The largest
        // field needs four limbs, so eight cover every product.
        let mut storage = [0u64; 8];
        let product = &mut storage[..2 * N];
        for i in 0..N {
            for j in 0..N {
                if a[i] != 0 && b[j] != 0 {
                    let (lo, hi) = clmul64(a[i], b[j]);
                    product[i + j] ^= lo;
                    product[i + j + 1] ^= hi;
                }
            }
        }
        // First pass: fold each whole high limb through x^(64i) reduced.
        for i in (N..2 * N).rev() {
            let h = product[i];
            if h == 0 {
                continue;
            }
            product[i] = 0;
            let fold = &self.table[64 * i - self.k];
            for m in 0..N {
                let (lo, hi) = clmul64(h, fold[m]);
                product[m] ^= lo;
                product[m + 1] ^= hi;
            }
        }
        // Second pass: at most 63 bits remain above x^k; fold them one at a
        // time through their precomputed remainders, which stay below x^k.
        let top = (self.k + 63).min(64 * (N + 1));
        for j in (self.k..top).rev() {
            let (limb, bit) = (j / 64, j % 64);
            if product[limb] >> bit & 1 == 1 {
                product[limb] &= !(1 << bit);
                for m in 0..N {
                    product[m] ^= self.table[j - self.k][m];
                }
            }
        }
        let mut result = [0u64; N];
        result.copy_from_slice(&product[..N]);
        result
    }
}

/// A binary tower whose first level is the packed base field. Later levels
/// keep the generic descriptor format over packed coefficients.
pub(super) struct Binary {
    inner: BinaryInner,
    width: usize,
}

enum BinaryInner {
    G1(Box<super::Tower<Gf2<1>>>),
    G2(Box<super::Tower<Gf2<2>>>),
    G3(Box<super::Tower<Gf2<3>>>),
    G4(Box<super::Tower<Gf2<4>>>),
}

// Splits a first level `[k][r packed as ceil(k / 8) bytes]` from a descriptor.
fn split_level(levels: &[u8]) -> Result<(usize, &[u8], &[u8]), TowerError> {
    let (&k, rest) = levels.split_first().ok_or(TowerError::MalformedExtension)?;
    if k < 2 {
        return Err(TowerError::MalformedExtension);
    }
    let width = (k as usize).div_ceil(8);
    if rest.len() < width {
        return Err(TowerError::MalformedExtension);
    }
    let (r, remaining) = rest.split_at(width);
    Ok((k as usize, r, remaining))
}

// Degree of the tower over the base field, mirroring the generic level walk.
fn tower_degree(width: usize, mut desc: &[u8]) -> Result<usize, TowerError> {
    let mut degree = 1usize;
    while let [k, rest @ ..] = desc {
        let next = degree.checked_mul(*k as usize).filter(|&d| d <= MAX_DEGREE).ok_or(TowerError::DegreeOverflow)?;
        let len = next.saturating_mul(width);
        if *k < 2 || rest.len() < len {
            return Err(TowerError::MalformedExtension);
        }
        degree = next;
        desc = &rest[len..];
    }
    Ok(degree)
}

impl Binary {
    pub(super) fn define(levels: &[u8]) -> Result<Self, TxScriptError> {
        let (k, r, remaining) = split_level(levels).map_err(super::field_error)?;
        // The degree over GF(2) keeps the same cap as the generic path.
        let degree = tower_degree(r.len(), remaining).map_err(super::field_error)?;
        k.checked_mul(degree).filter(|&d| d <= MAX_DEGREE).ok_or_else(|| super::field_error(TowerError::DegreeOverflow))?;
        let error = super::field_error;
        let inner = match k.div_ceil(64) {
            1 => BinaryInner::G1(Box::new(super::Tower::new(Gf2::<1>::new(k, r).map_err(error)?, remaining)?)),
            2 => BinaryInner::G2(Box::new(super::Tower::new(Gf2::<2>::new(k, r).map_err(error)?, remaining)?)),
            3 => BinaryInner::G3(Box::new(super::Tower::new(Gf2::<3>::new(k, r).map_err(error)?, remaining)?)),
            4 => BinaryInner::G4(Box::new(super::Tower::new(Gf2::<4>::new(k, r).map_err(error)?, remaining)?)),
            _ => return Err(error(TowerError::DegreeOverflow)),
        };
        Ok(Self { inner, width: r.len() })
    }

    pub(super) fn units(&self, op: FieldOp, width: usize) -> Result<u64, TxScriptError> {
        // Charging and execution must agree on what a one-byte operand denotes.
        let width = if self.scalar(width) { self.width } else { width };
        match &self.inner {
            BinaryInner::G1(t) => t.units(op, width),
            BinaryInner::G2(t) => t.units(op, width),
            BinaryInner::G3(t) => t.units(op, width),
            BinaryInner::G4(t) => t.units(op, width),
        }
    }

    pub(super) fn apply(&mut self, op: FieldOp, a: &[u8], b: &[u8]) -> Result<Vec<u8>, TxScriptError> {
        let (a, b) = (self.lift(a).map_err(super::field_error)?, self.lift(b).map_err(super::field_error)?);
        match &mut self.inner {
            BinaryInner::G1(t) => t.apply(op, &a, &b),
            BinaryInner::G2(t) => t.apply(op, &a, &b),
            BinaryInner::G3(t) => t.apply(op, &a, &b),
            BinaryInner::G4(t) => t.apply(op, &a, &b),
        }
    }

    // A one-byte operand of a wider field denotes the constant polynomial.
    fn scalar(&self, len: usize) -> bool {
        len == 1 && self.width > 1
    }

    fn lift<'a>(&self, operand: &'a [u8]) -> Result<Cow<'a, [u8]>, TowerError> {
        if !self.scalar(operand.len()) {
            return Ok(Cow::Borrowed(operand));
        }
        if operand[0] > 1 {
            return Err(TowerError::NonCanonicalElement);
        }
        let mut padded = vec![0u8; self.width];
        padded[0] = operand[0];
        Ok(Cow::Owned(padded))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // The GHASH field descriptor: degree 128 with reduction x^7 + x^2 + x + 1.
    const GHASH: [u8; 17] = [128, 0x87, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    use rand::{Rng, SeedableRng, rngs::StdRng};

    /// Schoolbook bit multiplication and long division by f = x^k + r.
    fn reference_mul(a: &[u64], b: &[u64], modulus: &[u64], k: usize) -> Vec<u64> {
        let bit = |limbs: &[u64], i: usize| (limbs[i / 64] >> (i % 64)) & 1 == 1;
        let mut product = vec![false; 2 * k];
        for i in 0..k {
            if !bit(a, i) {
                continue;
            }
            for j in 0..k {
                if bit(b, j) {
                    product[i + j] ^= true;
                }
            }
        }
        let mut f = vec![false; k + 1];
        for (i, term) in f.iter_mut().enumerate().take(k) {
            *term = bit(modulus, i);
        }
        f[k] = true;
        for j in (k..=2 * k - 2).rev() {
            if product[j] {
                for (i, term) in f.iter().enumerate() {
                    if *term {
                        product[j - k + i] ^= true;
                    }
                }
            }
        }
        let mut out = vec![0u64; k.div_ceil(64)];
        for i in 0..k {
            if product[i] {
                out[i / 64] |= 1 << (i % 64);
            }
        }
        out
    }

    fn clear_bits_above(limbs: &mut [u64], k: usize) {
        for (m, limb) in limbs.iter_mut().enumerate() {
            let low = k.saturating_sub(64 * m);
            *limb &= if low == 0 {
                0
            } else if low >= 64 {
                u64::MAX
            } else {
                (1 << low) - 1
            };
        }
    }

    fn pack(limbs: &[u64], k: usize) -> Vec<u8> {
        let mut bytes: Vec<u8> = limbs.iter().flat_map(|l| l.to_le_bytes()).collect();
        bytes.truncate(k.div_ceil(8));
        bytes
    }

    fn check_mul<const N: usize>(k: usize, r: &[u8], r_limbs: &[u64], a: &[u64], b: &[u64]) {
        let base = Gf2::<N>::new(k, r).unwrap();
        let (a, b): ([u64; N], [u64; N]) = (a.try_into().unwrap(), b.try_into().unwrap());
        assert_eq!(base.mul(&a, &b).to_vec(), reference_mul(&a, &b, r_limbs, k), "k {k}");
        assert_eq!(base.mul(&b, &a).to_vec(), reference_mul(&a, &b, r_limbs, k), "k {k}");
    }

    #[test]
    fn clmul_matches_known_products() {
        // Carryless squaring spreads bits: (1 + x)^2 = 1 + x^2.
        assert_eq!(clmul64(0b11, 0b11), (0b101, 0));
        // The all-ones polynomial squared keeps every even power.
        assert_eq!(clmul64(u64::MAX, u64::MAX), (0x5555_5555_5555_5555, 0x5555_5555_5555_5555));
        assert_eq!(clmul64(0, u64::MAX), (0, 0));
        assert_eq!(clmul64(1, 1), (1, 0));
    }

    #[test]
    fn mul_matches_bit_reference() {
        let mut rng = StdRng::seed_from_u64(42);
        let mut random = |k: usize| -> Vec<u64> {
            let mut v: Vec<u64> = (0..k.div_ceil(64)).map(|_| rng.r#gen::<u64>()).collect();
            clear_bits_above(&mut v, k);
            v
        };
        for k in [2, 7, 8, 9, 63, 64, 65, 100, 127, 128, 129, 192, 255] {
            for _ in 0..24 {
                let (r, a, b) = (random(k), random(k), random(k));
                let r_bytes = pack(&r, k);
                match k.div_ceil(64) {
                    1 => check_mul::<1>(k, &r_bytes, &r, &a, &b),
                    2 => check_mul::<2>(k, &r_bytes, &r, &a, &b),
                    3 => check_mul::<3>(k, &r_bytes, &r, &a, &b),
                    4 => check_mul::<4>(k, &r_bytes, &r, &a, &b),
                    _ => unreachable!(),
                }
            }
        }
    }

    #[test]
    fn ghash_and_aes_kats() {
        // GHASH field F2[x]/(x^128 + x^7 + x^2 + x + 1), reduction bytes 0x87.
        let ghash = [128u8, 0x87, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
        let base = Gf2::<2>::new(128, &ghash[1..]).unwrap();
        let (x, x2, x63, x64, x127) = ([2u64, 0], [4u64, 0], [1u64 << 63, 0], [0u64, 1], [0u64, 1u64 << 63]);
        let reduce = [0x87u64, 0];
        assert_eq!(base.mul(&x, &x127), reduce);
        assert_eq!(base.mul(&x64, &x64), reduce);
        assert_eq!(base.mul(&x, &x63), x64);
        assert_eq!(base.mul(&x, &x), x2);
        assert_eq!(base.add(&x127, &x127), [0u64, 0]);
        assert_eq!(base.sub(&x127, &x127), [0u64, 0]);
        // [FIPS197 (4.2)] 0x57 * 0x83 = 0xc1 in the AES field.
        let aes = Gf2::<1>::new(8, &[0x1b]).unwrap();
        assert_eq!(aes.mul(&[0x57], &[0x83]), [0xc1]);
    }

    fn check_codec<const N: usize>(k: usize, r_bytes: &[u8], value: &[u64]) {
        let base = Gf2::<N>::new(k, r_bytes).unwrap();
        let element: [u64; N] = value.try_into().unwrap();
        let mut bytes = vec![];
        base.encode(&element, &mut bytes);
        assert_eq!(bytes.len(), k.div_ceil(8), "k {k}");
        assert_eq!(base.decode(&bytes), Some(element), "k {k}");
        if !k.is_multiple_of(8) {
            bytes[k / 8] |= 1 << (k % 8);
            assert_eq!(base.decode(&bytes), None, "k {k}");
        }
    }

    #[test]
    fn codec_round_trip_and_canonicality() {
        let mut rng = StdRng::seed_from_u64(7);
        for k in [8usize, 9, 64, 100, 128, 255] {
            let n = k.div_ceil(64);
            let mut r: Vec<u64> = (0..n).map(|_| rng.r#gen::<u64>()).collect();
            clear_bits_above(&mut r, k);
            let r_bytes = pack(&r, k);
            let mut value: Vec<u64> = (0..n).map(|_| rng.r#gen::<u64>()).collect();
            clear_bits_above(&mut value, k);
            match n {
                1 => check_codec::<1>(k, &r_bytes, &value),
                2 => check_codec::<2>(k, &r_bytes, &value),
                3 => check_codec::<3>(k, &r_bytes, &value),
                4 => check_codec::<4>(k, &r_bytes, &value),
                _ => unreachable!(),
            }
        }
    }

    fn ghash() -> Binary {
        Binary::define(&GHASH).unwrap()
    }

    #[test]
    fn define_rejects_malformed_levels() {
        let message = |levels: &[u8]| match Binary::define(levels) {
            Err(TxScriptError::InvalidState(message)) => message,
            _ => panic!("define accepted {levels:?}"),
        };
        assert_eq!(message(&[0]), "malformed field extension level");
        assert_eq!(message(&[1, 1]), "malformed field extension level");
        // The reduction of degree 128 needs 16 bytes.
        assert_eq!(message(&[128, 0x87]), "malformed field extension level");
        // Bit 9 is outside a degree-9 field.
        assert_eq!(message(&[9, 0x00, 0x02]), "field element is not canonical");
        // A degree-3 level on top of degree 128 exceeds the total cap of 256.
        let mut overflow = GHASH.to_vec();
        overflow.push(3);
        overflow.extend([0u8; 48]);
        assert_eq!(message(&overflow), "field extension degree exceeds 256");
        // A quadratic level on top of degree 128 exactly reaches the cap.
        let mut quadratic = GHASH.to_vec();
        quadratic.push(2);
        quadratic.extend([0u8; 32]);
        assert!(Binary::define(&quadratic).is_ok());
    }

    #[test]
    fn scalar_lift_matches_padded_operands() {
        let mut field = ghash();
        let x = [2u8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
        let mut padded_one = [0u8; 16];
        padded_one[0] = 1;
        for op in [FieldOp::Mul, FieldOp::Sub] {
            assert_eq!(field.apply(op, &[1], &x).unwrap(), field.apply(op, &padded_one, &x).unwrap());
            assert_eq!(field.apply(op, &x, &[1]).unwrap(), field.apply(op, &x, &padded_one).unwrap());
        }
        let error = field.apply(FieldOp::Add, &[2], &x).unwrap_err();
        assert!(matches!(error, TxScriptError::InvalidState(message) if message.contains("canonical")));
        // Two scalar operands yield the element-width result.
        assert_eq!(field.apply(FieldOp::Add, &[1], &[1]).unwrap(), vec![0u8; 16]);
        assert_eq!(field.apply(FieldOp::Mul, &[1], &[1]).unwrap(), {
            let mut one = vec![0u8; 16];
            one[0] = 1;
            one
        });
    }

    #[test]
    fn units_normalize_scalar_width() {
        let field = ghash();
        assert_eq!(field.units(FieldOp::Add, 1).unwrap(), field.units(FieldOp::Add, 16).unwrap());
    }

    #[test]
    fn hardware_clmul_matches_portable() {
        // With `clmul-simd` on, clmul64 dispatches to PCLMULQDQ/PMULL when the
        // CPU provides the instruction; both kernels must agree either way.
        for (a, b) in [(0, u64::MAX), (u64::MAX, u64::MAX), (0b11, 0b11), (0x57, 0x83)] {
            assert_eq!(clmul64(a, b), clmul64_portable(a, b));
        }
        let mut rng = StdRng::seed_from_u64(9);
        for _ in 0..1000 {
            let (a, b) = (rng.r#gen::<u64>(), rng.r#gen::<u64>());
            assert_eq!(clmul64(a, b), clmul64_portable(a, b));
        }
    }

    /// This benchmark times the portable kernel against the dispatched one, so
    /// running it with and without the feature (default on) captures the diff.
    #[test]
    #[ignore = "benchmark: cargo test --release -p kaspa-txscript --lib hardware_clmul_speed -- --ignored --nocapture"]
    fn hardware_clmul_speed() {
        let mut rng = StdRng::seed_from_u64(11);
        let pairs: Vec<_> = (0..1024).map(|_| (rng.r#gen::<u64>(), rng.r#gen::<u64>())).collect();
        // Checksums keep the kernel from being elided.
        fn force(kernel: fn(u64, u64) -> (u64, u64), pairs: &[(u64, u64)]) -> u64 {
            pairs
                .iter()
                .map(|(a, b)| {
                    let (lo, hi) = kernel(*a, *b);
                    lo.wrapping_add(hi)
                })
                .fold(0u64, u64::wrapping_add)
        }
        let time = |batch: &mut dyn FnMut() -> u64| {
            let (start, mut batches) = (std::time::Instant::now(), 0u32);
            while start.elapsed().as_millis() < 300 {
                for _ in 0..4 {
                    std::hint::black_box(batch());
                }
                batches += 1;
            }
            start.elapsed().as_nanos() as f64 / (batches as f64 * 4.0 * pairs.len() as f64)
        };
        let portable = time(&mut || force(clmul64_portable, &pairs));
        let active = time(&mut || force(clmul64, &pairs));
        let ratio = portable / active;
        println!("clmul kernel  portable {portable:6.2} ns | active {active:5.2} ns ({ratio:5.1}x)");
    }
}
