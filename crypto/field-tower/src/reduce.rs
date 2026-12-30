use crate::{Base, FieldOp, SumBase, Tower, TowerError};
use alloc::vec::Vec;
use core::ops::Range;

const MAX_GATES: usize = 16;
const INPUT_REGISTERS: usize = 3;
const MAX_REGISTERS: usize = INPUT_REGISTERS + MAX_GATES;

/// Cells per gate, to stay in the cache.
pub(super) const CHUNK: usize = 256;

/// Shape of an encoded stream operand.
#[derive(Clone, Copy, Eq, PartialEq)]
pub enum InputMode {
    /// One element per cell in row-major order.
    Matrix,
    /// One element per column, shared by all rows.
    Vector,
    /// One element shared by all cells.
    Scalar,
    /// No bytes and no register references. The declared level must be zero.
    Absent,
}

/// One gate taking two earlier registers and writing to its implicit destination.
#[derive(Clone, Copy)]
pub struct Gate {
    pub op: FieldOp,
    pub lhs: u8,
    pub rhs: u8,
}

/// A row-wise reduction over a nonempty grid of at most 65,535 cells.
/// Each cell starts with the row state, A, and B in registers 0, 1, and 2.
/// The 1 to 16 gates produce consecutive registers starting at 3.
/// The last register must have the seed level and becomes the next state.
pub struct Reduction<'a> {
    pub rows: u16,
    pub cols: u16,
    /// The tower levels of the seed, A, and B.
    pub levels: [u8; 3],
    pub modes: [InputMode; 2],
    pub reverse: bool,
    pub gates: &'a [Gate],
}

struct Input<'a> {
    bytes: &'a [u8],
    width: usize,
    mode: InputMode,
}

impl<B: SumBase<E = E>, E: Clone + PartialEq> Tower<B, E> {
    pub(super) fn width_at_level(&self, level: u8) -> Option<usize> {
        if level == 0 { Some(self.width) } else { self.index.get(usize::from(level) - 1).map(|index| index.width) }
    }

    /// Empty seeds are zeros. `defer` does not change the result.
    pub(super) fn reduce(
        &mut self,
        plan: &Reduction<'_>,
        seeds: &[u8],
        a: &[u8],
        b: &[u8],
        mask: &[u8],
        defer: bool,
    ) -> Result<Vec<u8>, TowerError> {
        let [rows, cols] = [plan.rows, plan.cols].map(usize::from);
        if rows == 0 || cols == 0 || rows * cols > usize::from(u16::MAX) {
            return Err(TowerError::InvalidOperandWidth);
        }
        if !mask.is_empty() {
            let used = cols % 8;
            if mask.len() != cols.div_ceil(8) || (used != 0 && mask[mask.len() - 1] >> used != 0) {
                return Err(TowerError::InvalidOperandWidth);
            }
        }

        let [Some(seed_width), Some(a_width), Some(b_width)] = plan.levels.map(|level| self.width_at_level(level)) else {
            return Err(TowerError::InvalidOperandWidth);
        };
        if !seeds.is_empty() && rows.checked_mul(seed_width) != Some(seeds.len()) {
            return Err(TowerError::InvalidOperandWidth);
        }
        let inputs =
            [Input { bytes: a, width: a_width, mode: plan.modes[0] }, Input { bytes: b, width: b_width, mode: plan.modes[1] }];
        for (input, level) in inputs.iter().zip(&plan.levels[1..]) {
            let count = match input.mode {
                InputMode::Matrix => rows * cols,
                InputMode::Vector => cols,
                InputMode::Scalar => 1,
                InputMode::Absent if *level == 0 => 0,
                InputMode::Absent => return Err(TowerError::MalformedExtension),
            };
            if count.checked_mul(input.width) != Some(input.bytes.len()) {
                return Err(TowerError::InvalidOperandWidth);
            }
        }

        if plan.gates.is_empty() || plan.gates.len() > MAX_GATES {
            return Err(TowerError::MalformedExtension);
        }
        let mut levels = [0; MAX_REGISTERS];
        let mut degrees = [0; MAX_REGISTERS];
        levels[..INPUT_REGISTERS].copy_from_slice(&plan.levels.map(usize::from));
        degrees[..INPUT_REGISTERS].copy_from_slice(&[seed_width, a_width, b_width].map(|width| width / self.width));
        for (i, gate) in plan.gates.iter().enumerate() {
            let dest = INPUT_REGISTERS + i;
            let [lhs, rhs] = [gate.lhs, gate.rhs].map(usize::from);
            for source in [lhs, rhs] {
                if source >= dest
                    || (source == 1 && plan.modes[0] == InputMode::Absent)
                    || (source == 2 && plan.modes[1] == InputMode::Absent)
                {
                    return Err(TowerError::MalformedExtension);
                }
            }
            levels[dest] = levels[lhs].max(levels[rhs]);
            degrees[dest] = degrees[lhs].max(degrees[rhs]);
        }
        let last = INPUT_REGISTERS + plan.gates.len() - 1;
        if levels[last] != levels[0] {
            return Err(TowerError::MalformedExtension);
        }

        if defer && let Some(linear) = self.linear(plan) {
            return self.reduce_linear(plan, &linear, seeds, [a, b], mask);
        }

        let zero = self.base.zero();
        let mut states = Vec::new();
        states.try_reserve_exact(rows * degrees[0]).map_err(|_| TowerError::InvalidOperandWidth)?;
        states.resize(rows * degrees[0], zero.clone());
        if !seeds.is_empty() {
            Self::decode(&self.base, self.width, seeds, &mut states)?;
        }
        // Rows are independent, so each gate runs over many of them.
        let mut registers: [Vec<E>; MAX_REGISTERS] = core::array::from_fn(|_| Vec::new());
        let count = rows.min(CHUNK);
        for (register, elements) in registers.iter_mut().enumerate().take(last + 1).skip(1) {
            let shared = register < INPUT_REGISTERS && !matches!(plan.modes[register - 1], InputMode::Matrix);
            elements.resize(degrees[register] * if shared { 1 } else { count }, zero.clone());
        }
        self.decode_input(&inputs, InputMode::Scalar, 0..1, 1, &mut registers)?;
        let mut kept = Vec::with_capacity(states.len());
        for start in (0..rows).step_by(CHUNK) {
            let count = CHUNK.min(rows - start);
            registers[0].clear();
            registers[0].extend_from_slice(&states[start * degrees[0]..(start + count) * degrees[0]]);
            registers[0].resize(rows.min(CHUNK) * degrees[0], zero.clone());
            for step in 0..cols {
                let col = if plan.reverse { cols - 1 - step } else { step };
                self.decode_input(&inputs, InputMode::Vector, col..col + 1, 1, &mut registers)?;
                self.decode_input(&inputs, InputMode::Matrix, start * cols + col..(start + count) * cols, cols, &mut registers)?;
                if !mask.is_empty() && mask[col / 8] & (1 << (col % 8)) == 0 {
                    continue;
                }
                for (i, gate) in plan.gates.iter().enumerate() {
                    let dest = INPUT_REGISTERS + i;
                    let mut out = core::mem::take(&mut registers[dest]);
                    let [x, y] = [gate.lhs, gate.rhs].map(|register| {
                        let register = usize::from(register);
                        let shared = register > 0 && register < INPUT_REGISTERS && plan.modes[register - 1] != InputMode::Matrix;
                        let (degree, level) = (degrees[register], levels[register]);
                        Operand { elements: &registers[register], stride: if shared { 0 } else { degree }, degree, level }
                    });
                    self.apply_gate(gate.op, count, x, y, &mut out);
                    registers[dest] = out;
                }
                registers.swap(0, last);
            }
            kept.extend_from_slice(&registers[0][..count * degrees[0]]);
        }
        Ok(Self::encode(&self.base, &kept, rows * seed_width))
    }

    pub(super) fn apply_gate(&mut self, op: FieldOp, count: usize, x: Operand<'_, E>, y: Operand<'_, E>, out: &mut [E]) {
        let Self { base, levels, scratch, .. } = self;
        apply_gate(base, op, count, x, y, out, |level, short, wide, out| Self::mul(base, levels, level, short, wide, out, scratch));
    }

    fn decode_input(
        &self,
        inputs: &[Input<'_>; 2],
        mode: InputMode,
        elements: Range<usize>,
        step: usize,
        registers: &mut [Vec<E>],
    ) -> Result<(), TowerError> {
        for (input, register) in inputs.iter().zip(registers.iter_mut().skip(1)) {
            if input.mode == mode {
                for (element, out) in elements.clone().step_by(step).zip(register.chunks_exact_mut(input.width / self.width)) {
                    let offset = element * input.width;
                    Self::decode(&self.base, self.width, &input.bytes[offset..offset + input.width], out)?;
                }
            }
        }
        Ok(())
    }
}

#[derive(Clone, Copy)]
pub(super) struct Operand<'a, E> {
    pub elements: &'a [E],
    /// Zero if all cells share one element.
    pub stride: usize,
    pub degree: usize,
    pub level: usize,
}

impl<'a, E> Operand<'a, E> {
    pub(super) fn cell(&self, i: usize) -> &'a [E] {
        &self.elements[i * self.stride..][..self.degree]
    }
}

fn apply_gate<B: Base>(
    base: &B,
    op: FieldOp,
    count: usize,
    x: Operand<'_, B::E>,
    y: Operand<'_, B::E>,
    out: &mut [B::E],
    mut mul: impl FnMut(usize, &[B::E], &[B::E], &mut [B::E]),
) {
    let cells = out.chunks_exact_mut(x.degree.max(y.degree)).take(count).enumerate();
    match op {
        FieldOp::Mul => {
            let (short, wide) = if x.degree <= y.degree { (x, y) } else { (y, x) };
            cells.for_each(|(i, out)| mul(short.level, short.cell(i), wide.cell(i), out));
        }
        FieldOp::Add | FieldOp::Sub => {
            let (zero, common) = (base.zero(), x.degree.min(y.degree));
            for (i, out) in cells {
                let (x, y) = (x.cell(i), y.cell(i));
                for (j, out) in out.iter_mut().enumerate() {
                    let (x, y) = if j < common { (&x[j], &y[j]) } else { (x.get(j).unwrap_or(&zero), y.get(j).unwrap_or(&zero)) };
                    *out = if matches!(op, FieldOp::Sub) { base.sub(x, y) } else { base.add(x, y) };
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ResidueTower;

    #[test]
    fn mixed_levels_and_mask_match_individual_operations() {
        let mut tower = ResidueTower::define(&[17], &[2, 16, 0]).unwrap();
        assert_eq!(tower.width_at_level(0), Some(1));
        assert_eq!(tower.width_at_level(1), Some(2));
        assert_eq!(tower.width_at_level(2), None);

        let seeds = [1, 2, 3, 4];
        let a = [5, 6, 7, 8, 9];
        let b: Vec<_> = (0..20).map(|v| v % 17).collect();
        let cols = a.len();
        let mask = 0b10110;
        let gates = [
            Gate { op: FieldOp::Sub, lhs: 0, rhs: 1 },
            Gate { op: FieldOp::Mul, lhs: 3, rhs: 2 },
            Gate { op: FieldOp::Sub, lhs: 1, rhs: 4 },
            Gate { op: FieldOp::Mul, lhs: 5, rhs: 1 },
        ];
        for reverse in [false, true] {
            let plan = Reduction {
                rows: 2,
                cols: 5,
                levels: [1, 0, 1],
                modes: [InputMode::Vector, InputMode::Matrix],
                reverse,
                gates: &gates,
            };
            let mut expected = Vec::new();
            for (row, seed) in seeds.as_chunks::<2>().0.iter().enumerate() {
                let mut state = seed.to_vec();
                for step in 0..cols {
                    let col = if reverse { cols - 1 - step } else { step };
                    if mask & (1 << col) == 0 {
                        continue;
                    }
                    let scalar = &a[col..col + 1];
                    let offset = 2 * (row * cols + col);
                    let sub = tower.apply(FieldOp::Sub, &state, scalar).unwrap();
                    let product = tower.apply(FieldOp::Mul, &sub, &b[offset..offset + 2]).unwrap();
                    let sub = tower.apply(FieldOp::Sub, scalar, &product).unwrap();
                    state = tower.apply(FieldOp::Mul, &sub, scalar).unwrap();
                }
                expected.extend_from_slice(&state);
            }
            assert_eq!(tower.reduce(&plan, &seeds, &a, &b, &[mask], true).unwrap(), expected);
        }
    }

    #[test]
    fn validates_ignored_cells_and_registers() {
        let mut tower = ResidueTower::define(&[17], &[]).unwrap();
        let mut plan = Reduction {
            rows: 2,
            cols: 2,
            levels: [0; 3],
            modes: [InputMode::Matrix, InputMode::Scalar],
            reverse: false,
            gates: &[Gate { op: FieldOp::Add, lhs: 0, rhs: 2 }],
        };
        assert_eq!(tower.reduce(&plan, &[2, 3], &[1, 2, 3, 4], &[5], &[], true).unwrap(), [12, 13]);
        assert_eq!(tower.reduce(&plan, &[2, 3], &[1, 2, 3, 4], &[5], &[0], true).unwrap(), [2, 3]);
        assert_eq!(tower.reduce(&plan, &[2, 3], &[1, 2, 3, 17], &[5], &[1], true), Err(TowerError::NonCanonicalElement));
        assert_eq!(tower.reduce(&plan, &[2, 3], &[1, 2, 3, 4], &[17], &[0], true), Err(TowerError::NonCanonicalElement));
        assert_eq!(tower.reduce(&plan, &[2, 17], &[1, 2, 3, 4], &[5], &[0], true), Err(TowerError::NonCanonicalElement));
        assert_eq!(tower.reduce(&plan, &[2, 3], &[1, 2, 3, 4], &[5], &[4], true), Err(TowerError::InvalidOperandWidth));

        plan.modes[1] = InputMode::Absent;
        assert_eq!(tower.reduce(&plan, &[2, 3], &[1, 2, 3, 4], &[], &[], true), Err(TowerError::MalformedExtension));
        plan.gates = &[Gate { op: FieldOp::Add, lhs: 0, rhs: 1 }];
        assert_eq!(tower.reduce(&plan, &[2, 3], &[1, 2, 3, 4], &[], &[], true).unwrap(), [5, 10]);
    }
}
