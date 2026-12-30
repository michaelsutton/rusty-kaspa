use crate::{Base, FieldOp, Tower, TowerError};
use alloc::{vec, vec::Vec};

const MAX_GATES: usize = 16;
const INPUT_REGISTERS: usize = 3;
const MAX_REGISTERS: usize = INPUT_REGISTERS + MAX_GATES;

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

impl<B: Base<E = E>, E: Clone + PartialEq> Tower<B, E> {
    pub(super) fn width_at_level(&self, level: u8) -> Option<usize> {
        if level == 0 { Some(self.width) } else { self.index.get(usize::from(level) - 1).map(|index| index.width) }
    }

    pub(super) fn reduce(
        &mut self,
        plan: &Reduction<'_>,
        seeds: &[u8],
        a: &[u8],
        b: &[u8],
        mask: &[u8],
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
        if rows.checked_mul(seed_width) != Some(seeds.len()) {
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

        // Register widths are fixed by the plan. Padding stays zero so add/sub can
        // use the same kernel for both equal- and mixed-level operands.
        let stride = degrees[0].max(degrees[1]).max(degrees[2]);
        let zero = self.base.zero();
        let mut registers = vec![zero.clone(); (last + 1) * stride];

        // Keep decoded states so a vector element is read once per column, even
        // when shared by several rows. Matrix input still uses row-major indexing.
        let state_degree = degrees[0];
        let mut states = Vec::new();
        states.try_reserve_exact(rows * state_degree).map_err(|_| TowerError::InvalidOperandWidth)?;
        states.resize(rows * state_degree, zero);
        Self::decode(&self.base, self.width, seeds, &mut states)?;
        self.decode_inputs(&inputs, InputMode::Scalar, 0, &mut registers, stride)?;
        for step in 0..cols {
            let col = if plan.reverse { cols - 1 - step } else { step };
            let active = mask.is_empty() || mask[col / 8] & (1 << (col % 8)) != 0;
            self.decode_inputs(&inputs, InputMode::Vector, col, &mut registers, stride)?;
            for (row, state) in states.chunks_exact_mut(state_degree).enumerate() {
                self.decode_inputs(&inputs, InputMode::Matrix, row * cols + col, &mut registers, stride)?;
                if !active {
                    continue;
                }
                registers[..state_degree].clone_from_slice(state);
                for (i, gate) in plan.gates.iter().enumerate() {
                    let dest = INPUT_REGISTERS + i;
                    let [lhs, rhs] = [gate.lhs, gate.rhs].map(usize::from);
                    let (previous, out) = registers.split_at_mut(dest * stride);
                    let degree = degrees[dest];
                    let out = &mut out[..degree];
                    match gate.op {
                        FieldOp::Add | FieldOp::Sub => {
                            let x = &previous[lhs * stride..lhs * stride + degree];
                            let y = &previous[rhs * stride..rhs * stride + degree];
                            Self::add_sub(&self.base, matches!(gate.op, FieldOp::Sub), x, y, out);
                        }
                        FieldOp::Mul => {
                            let (short, wide) = if degrees[lhs] <= degrees[rhs] { (lhs, rhs) } else { (rhs, lhs) };
                            let x = &previous[short * stride..short * stride + degrees[short]];
                            let y = &previous[wide * stride..wide * stride + degrees[wide]];
                            Self::mul(&self.base, &self.levels, levels[short], x, y, out, &mut self.scratch);
                        }
                    }
                }
                state.clone_from_slice(&registers[last * stride..last * stride + state_degree]);
            }
        }
        Ok(Self::encode(&self.base, &states, seeds.len()))
    }

    fn decode_inputs(
        &self,
        inputs: &[Input<'_>; 2],
        mode: InputMode,
        index: usize,
        registers: &mut [E],
        stride: usize,
    ) -> Result<(), TowerError> {
        for (input, register) in inputs.iter().zip(registers.chunks_exact_mut(stride).skip(1)) {
            if input.mode == mode {
                let offset = index * input.width;
                let encoded = &input.bytes[offset..offset + input.width];
                Self::decode(&self.base, self.width, encoded, &mut register[..input.width / self.width])?;
            }
        }
        Ok(())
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
            assert_eq!(tower.reduce(&plan, &seeds, &a, &b, &[mask]).unwrap(), expected);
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
        assert_eq!(tower.reduce(&plan, &[2, 3], &[1, 2, 3, 4], &[5], &[]).unwrap(), [12, 13]);
        assert_eq!(tower.reduce(&plan, &[2, 3], &[1, 2, 3, 4], &[5], &[0]).unwrap(), [2, 3]);
        assert_eq!(tower.reduce(&plan, &[2, 3], &[1, 2, 3, 17], &[5], &[1]), Err(TowerError::NonCanonicalElement));
        assert_eq!(tower.reduce(&plan, &[2, 3], &[1, 2, 3, 4], &[17], &[0]), Err(TowerError::NonCanonicalElement));
        assert_eq!(tower.reduce(&plan, &[2, 17], &[1, 2, 3, 4], &[5], &[0]), Err(TowerError::NonCanonicalElement));
        assert_eq!(tower.reduce(&plan, &[2, 3], &[1, 2, 3, 4], &[5], &[4]), Err(TowerError::InvalidOperandWidth));

        plan.modes[1] = InputMode::Absent;
        assert_eq!(tower.reduce(&plan, &[2, 3], &[1, 2, 3, 4], &[], &[]), Err(TowerError::MalformedExtension));
        plan.gates = &[Gate { op: FieldOp::Add, lhs: 0, rhs: 1 }];
        assert_eq!(tower.reduce(&plan, &[2, 3], &[1, 2, 3, 4], &[], &[]).unwrap(), [5, 10]);
    }
}
