use kaspa_field_tower::{Base, FieldOp, SumBase, Tower, TowerError, VectorCounts};

include!("support/mod17.rs");

#[test]
fn scales_and_multiplies_in_a_recursive_tower() {
    // x² = 3, y² = 1 + x. Coefficients are ordered as 1, x, y, xy.
    let mut tower = Tower::new(Mod17, &[2, 3, 0, 2, 1, 1, 0, 0]).unwrap();
    let element = [1, 2, 3, 4];
    let scaled = [7, 14, 4, 11];
    assert_eq!(tower.apply(FieldOp::Mul, &[7], &element).unwrap(), scaled);
    assert_eq!(tower.apply(FieldOp::Mul, &element, &[7]).unwrap(), scaled);

    // (xy)² = 3(1 + x) and x(xy) = 3y.
    let xy = [0, 0, 0, 1];
    assert_eq!(tower.apply(FieldOp::Mul, &xy, &xy).unwrap(), [3, 3, 0, 0]);
    assert_eq!(tower.apply(FieldOp::Mul, &[0, 1], &xy).unwrap(), [0, 0, 3, 0]);
}

#[test]
fn promotes_addition_and_subtraction_to_the_larger_level() {
    let mut tower = Tower::new(Mod17, &[2, 3, 0, 2, 1, 1, 0, 0]).unwrap();
    let pair = [1, 2];
    let xy = [0, 0, 0, 1];
    assert_eq!(tower.apply(FieldOp::Add, &pair, &xy).unwrap(), [1, 2, 0, 1]);
    assert_eq!(tower.apply(FieldOp::Sub, &pair, &xy).unwrap(), [1, 2, 0, 16]);
    assert_eq!(tower.apply(FieldOp::Sub, &xy, &pair).unwrap(), [16, 15, 0, 1]);
}

#[test]
fn reduces_dense_and_sparse_quadratics() {
    // (4 + 5x)(6 + 8x) = 24 + 62x + 40x² before reduction.
    for (descriptor, expected) in [([2, 4, 5], [14, 7]), ([2, 4, 0], [14, 11]), ([2, 0, 5], [7, 7]), ([2, 0, 0], [7, 11])] {
        let mut tower = Tower::new(Mod17, &descriptor).unwrap();
        assert_eq!(tower.apply(FieldOp::Mul, &[4, 5], &[6, 8]).unwrap(), expected);
    }
}

#[test]
fn rejects_bad_descriptors_and_operands() {
    // A truncated rule is rejected before examining its first coefficient.
    assert!(matches!(Tower::new(Mod17, &[2, 17]), Err(TowerError::MalformedExtension)));
    assert!(matches!(Tower::new(Mod17, &[2, 3]), Err(TowerError::MalformedExtension)));
    assert!(matches!(Tower::new(Mod17, &[2, 17, 0]), Err(TowerError::NonCanonicalElement)));

    let mut tower = Tower::new(Mod17, &[2, 3, 0]).unwrap();
    assert_eq!(tower.apply(FieldOp::Mul, &[17], &[1, 2]), Err(TowerError::NonCanonicalElement));
    assert_eq!(tower.apply(FieldOp::Mul, &[1], &[1, 17]), Err(TowerError::NonCanonicalElement));
    assert_eq!(tower.apply(FieldOp::Mul, &[1], &[1, 2, 3]), Err(TowerError::InvalidOperandWidth));
    // Both widths are checked before the first operand is decoded.
    assert_eq!(tower.apply(FieldOp::Add, &[17], &[1, 2, 3]), Err(TowerError::InvalidOperandWidth));
}

#[test]
fn reuses_buffers_across_widths_and_decode_errors() {
    // x² = 3 and y³ = (1 + x) + 2y + (3 + x)y².
    let mut tower = Tower::new(Mod17, &[2, 3, 0, 3, 1, 1, 2, 0, 3, 1]).unwrap();
    let (add, sub, mul) = (FieldOp::Add, FieldOp::Sub, FieldOp::Mul);
    let y_squared = [0, 0, 0, 0, 1, 0];
    let wide = [1, 2, 3, 4, 5, 6];
    let x = [0, 1];

    for (width, products) in [(1, 1), (2, 5), (6, 75)] {
        assert_eq!(tower.operation_counts(mul, width), Ok((width, products)));
        assert_eq!(tower.operation_counts(add, width), Ok((width, 0)));
    }

    // y⁴ reduces first to a multiple of y³ and then to powers below y³.
    assert_eq!(tower.apply(mul, &y_squared, &y_squared).unwrap(), [6, 4, 7, 3, 14, 6]);
    assert_eq!(tower.apply(mul, &wide, &[5, 4, 3, 2, 17, 1]), Err(TowerError::NonCanonicalElement));
    assert_eq!(tower.apply(mul, &wide, &[0; 6]).unwrap(), [0; 6]);

    // The right operand and result were wider on the previous call.
    assert_eq!(tower.apply(mul, &[4], &[5]).unwrap(), [3]);
    assert_eq!(tower.apply(mul, &x, &wide).unwrap(), [6, 1, 12, 3, 1, 5]);
    assert_eq!(tower.apply(mul, &wide, &x).unwrap(), [6, 1, 12, 3, 1, 5]);

    assert_eq!(tower.apply(add, &[16, 17], &wide), Err(TowerError::NonCanonicalElement));
    assert_eq!(tower.apply(add, &x, &wide).unwrap(), [1, 3, 3, 4, 5, 6]);
    assert_eq!(tower.apply(sub, &[4], &wide).unwrap(), [3, 15, 14, 13, 12, 11]);
    assert_eq!(tower.apply(sub, &wide, &[4]).unwrap(), [14, 2, 3, 4, 5, 6]);
    assert_eq!(tower.apply(mul, &y_squared, &y_squared).unwrap(), [6, 4, 7, 3, 14, 6]);
}

#[test]
fn accepts_degree_256_from_mixed_layers() {
    let mut descriptor = vec![2, 3, 0, 128];
    descriptor.extend([0; 256]);
    let mut tower = Tower::new(Mod17, &descriptor).unwrap();

    let wide = [9; 256];
    assert_eq!(tower.operation_counts(FieldOp::Mul, wide.len()), Ok((256, 81_920)));
    assert_eq!(tower.apply(FieldOp::Mul, &[2], &wide).unwrap(), [1; 256]);
}

#[test]
fn accepts_degree_255_in_one_layer() {
    // x^255 = 1.
    let mut descriptor = vec![255, 1];
    descriptor.extend([0; 254]);
    let mut tower = Tower::new(Mod17, &descriptor).unwrap();

    let mut x = [0; 255];
    x[1] = 1;
    let mut highest = [0; 255];
    highest[254] = 1;
    let mut one = [0; 255];
    one[0] = 1;
    assert_eq!(tower.apply(FieldOp::Mul, &x, &highest).unwrap(), one);
}

#[test]
fn accepts_eight_quadratic_layers_and_rejects_nine() {
    // x_0² = 1 and x_i² = x_(i-1). The top generator x_7 satisfies x_7^256 = 1.
    let mut descriptor = vec![];
    for stride in [1, 2, 4, 8, 16, 32, 64, 128] {
        descriptor.push(2);
        let start = descriptor.len();
        descriptor.resize(start + 2 * stride, 0);
        descriptor[start + stride / 2] = 1;
    }
    let mut tower = Tower::new(Mod17, &descriptor).unwrap();

    let mut generator = [0; 256];
    generator[128] = 1;
    let mut highest = [0; 256];
    highest[255] = 1;
    let mut one = [0; 256];
    one[0] = 1;
    assert_eq!(tower.operation_counts(FieldOp::Mul, 256), Ok((256, 5u128.pow(8))));
    assert_eq!(tower.apply(FieldOp::Mul, &generator, &highest).unwrap(), one);

    descriptor.push(2);
    descriptor.extend([0; 512]);
    assert!(matches!(Tower::new(Mod17, &descriptor), Err(TowerError::DegreeOverflow)));
}

#[test]
fn rejects_degree_258_from_two_layers() {
    let mut descriptor = vec![3, 0, 0, 0, 86];
    // The degree cap is checked before reading the new layer.
    assert!(matches!(Tower::new(Mod17, &descriptor), Err(TowerError::DegreeOverflow)));
    descriptor.extend([0; 258]);
    assert!(matches!(Tower::new(Mod17, &descriptor), Err(TowerError::DegreeOverflow)));
}

// Levels of degree 1, 2, 6 and 12 with dense, sparse and zero reduction polynomials.
const MIXED: &[u8] = &[2, 3, 0, 3, 1, 1, 2, 0, 3, 1, 2, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7];

fn elements(seed: usize, count: usize) -> Vec<u8> {
    (0..count).map(|i| ((i * i * 7 + i * 5 + seed * 11) % 17) as u8).collect()
}

#[test]
fn dot_matches_scalar_operations_at_every_pair_of_levels() {
    let mut tower = Tower::new(Mod17, MIXED).unwrap();
    for da in [1, 2, 6, 12] {
        for db in [1, 2, 6, 12] {
            for (n, m) in [(1, 1), (5, 1), (1, 4), (7, 3), (256, 1), (600, 2)] {
                let (a, b) = (elements(da, da * n * m), elements(db + 3, db * n));
                let expected: Vec<u8> = a
                    .chunks(da * n)
                    .flat_map(|row| {
                        row.chunks(da).zip(b.chunks(db)).fold(vec![0; da.max(db)], |sum, (x, y)| {
                            let product = tower.apply(FieldOp::Mul, x, y).unwrap();
                            tower.apply(FieldOp::Add, &sum, &product).unwrap()
                        })
                    })
                    .collect();
                assert_eq!(tower.dot(&a, &b, n, m).unwrap(), expected, "degrees {da} and {db}, {m} by {n}");
            }
        }
    }
}

#[test]
fn bit_product_matches_scalar_operations_at_every_pair_of_levels() {
    let mut tower = Tower::new(Mod17, MIXED).unwrap();
    for di in [1, 2, 6, 12] {
        for db in [1, 2, 6, 12] {
            for (n, m, bits) in [(1, 1, 0u64), (1, 1, 1), (5, 1, 0b10110), (5, 3, 0b01001), (3, 2, 0b111)] {
                let (init, bases) = (elements(di, di * m), elements(db + 5, db * n * m));
                let mut expected = vec![];
                for (init, bases) in init.chunks(di).zip(bases.chunks(db * n)) {
                    let mut value = init.to_vec();
                    value.resize(di.max(db), 0);
                    for (_, base) in bases.chunks(db).enumerate().filter(|(i, _)| bits >> i & 1 == 1) {
                        value = tower.apply(FieldOp::Mul, &value, base).unwrap();
                    }
                    expected.extend(value);
                }
                assert_eq!(tower.bit_product(&init, &bases, bits, n, m).unwrap(), expected, "degrees {di} and {db}");
            }
        }
    }
}

#[test]
fn vector_operations_reject_bad_lengths_and_elements() {
    let mut tower = Tower::new(Mod17, &[2, 3, 0]).unwrap();
    let (width, canonical) = (Err(TowerError::InvalidOperandWidth), Err(TowerError::NonCanonicalElement));
    for (a, b, n, m) in [(4, 2, 0, 1), (4, 2, 2, 0), (5, 2, 2, 1), (4, 3, 2, 1), (6, 2, 2, 1), (0, 0, 1, 1), (4, 2, usize::MAX, 2)] {
        assert_eq!(tower.dot(&elements(1, a), &elements(2, b), n, m), width);
        assert_eq!(tower.dot_counts(a, b, n, m), Err(TowerError::InvalidOperandWidth));
    }
    for (init, bases, n, m) in [(1, 4, 0, 1), (1, 4, 4, 0), (3, 4, 4, 1), (1, 5, 4, 1), (1, 4, usize::MAX, 2)] {
        assert_eq!(tower.bit_product(&elements(1, init), &elements(2, bases), 0, n, m), width);
        assert_eq!(tower.bit_product_counts(init, bases, n, m), Err(TowerError::InvalidOperandWidth));
    }
    assert_eq!(tower.dot(&[1, 17], &[1, 1], 2, 1), canonical);
    assert_eq!(tower.dot(&[1, 1], &[1, 17], 2, 1), canonical);
    assert_eq!(tower.bit_product(&[17], &[1], 0, 1, 1), canonical);
    // A base that is not selected is still checked.
    assert_eq!(tower.bit_product(&[1], &[1, 17], 1, 2, 1), canonical);
    // The buffers stay usable after an error.
    assert_eq!(tower.dot(&[1, 2], &[3, 4], 2, 1).unwrap(), [11]);
}

#[test]
fn vector_counts_follow_the_tower() {
    // Unreduced products have 1, 3 and 15 slots. Reductions use 1 product at level 1 and 5 + 2 * 3 * 5 at level 2.
    let tower = Tower::new(Mod17, &[2, 3, 0, 3, 1, 1, 2, 0, 3, 1]).unwrap();
    let counts =
        |decoded, products, sums, reduced_products, encoded| Ok(VectorCounts { decoded, products, sums, reduced_products, encoded });
    assert_eq!(tower.dot_counts(4 * 5, 4, 4, 5), counts(24, 20, 5, 0, 5));
    assert_eq!(tower.dot_counts(4 * 5, 6 * 4, 4, 5), counts(44, 120, 30, 0, 30));
    assert_eq!(tower.dot_counts(2 * 4 * 5, 6 * 4, 4, 5), counts(64, 240, 45, 15, 30));
    assert_eq!(tower.dot_counts(6 * 4 * 5, 6 * 4, 4, 5), counts(144, 720, 75, 175, 30));
    assert_eq!(tower.bit_product_counts(6 * 5, 4 * 5, 4, 5), counts(50, 0, 0, 120, 30));
    assert_eq!(tower.bit_product_counts(5, 6 * 4 * 5, 4, 5), counts(125, 0, 0, 20 * 75, 30));
}
