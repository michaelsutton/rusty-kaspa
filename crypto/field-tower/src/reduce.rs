use crate::{Base, FieldOp, SumBase, Tower, TowerError, sums::Kernel};
use alloc::{vec, vec::Vec};

const MAX_GATES: usize = 16;
const INPUT_REGISTERS: usize = 3;
const MAX_REGISTERS: usize = INPUT_REGISTERS + MAX_GATES;
/// Above every level.
const UNAVAILABLE: u16 = 256;

/// Cells per gate, to stay in the cache.
pub(super) const CHUNK: usize = 256;
/// Long rows of a matrix are kept apart by a gap. Otherwise the cells of a column share a few cache sets if the length is a
/// power of two.
const LONG_ROW: usize = 512;
const ROW_GAP: usize = 8;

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

impl InputMode {
    pub(super) fn has_columns(self) -> bool {
        matches!(self, Self::Matrix | Self::Vector)
    }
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

impl Reduction<'_> {
    /// The level of the last register. None if there are no gates or too many, or if a gate reads a register that is not
    /// available. The result must have the level of the seeds. Two levels can have the same width in a packed encoding.
    pub fn result_level(&self) -> Option<u8> {
        if self.gates.is_empty() || self.gates.len() > MAX_GATES {
            return None;
        }
        let [seeds, a, b] = self.levels;
        let mut levels = [UNAVAILABLE; MAX_REGISTERS];
        levels[0] = u16::from(seeds);
        if !matches!(self.modes[0], InputMode::Absent) {
            levels[1] = u16::from(a);
        }
        if !matches!(self.modes[1], InputMode::Absent) {
            levels[2] = u16::from(b);
        }
        last_level(self.gates, levels)
    }
}

/// `levels` starts with those of the inputs. Each gate writes the higher level of its operands.
fn last_level(gates: &[Gate], mut levels: [u16; MAX_REGISTERS]) -> Option<u8> {
    for i in 0..gates.len() {
        let (lhs, rhs) = (gates[i].lhs as usize, gates[i].rhs as usize);
        if lhs >= INPUT_REGISTERS + i || rhs >= INPUT_REGISTERS + i {
            return None;
        }
        if levels[lhs] == UNAVAILABLE || levels[rhs] == UNAVAILABLE {
            return None;
        }
        levels[INPUT_REGISTERS + i] = levels[lhs].max(levels[rhs]);
    }
    Some(levels[INPUT_REGISTERS + gates.len() - 1] as u8)
}

struct Input<'a> {
    bytes: &'a [u8],
    width: usize,
    mode: InputMode,
}

impl<B: SumBase<E = E>, E: Clone + PartialEq> Tower<B, E> {
    /// Returns the encoded width of a level. Level zero is the base ring of this tower.
    pub fn width_at_level(&self, level: u8) -> Option<usize> {
        if level == 0 { Some(self.width) } else { self.index.get(usize::from(level) - 1).map(|index| index.width) }
    }

    /// See [`crate::ResidueTower::reduce`]. Elements have the width and the encoding of the base.
    pub fn reduce(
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

        let kernel = self.base.kernel(&self.levels);
        // The states of all rows, both inputs, and one block of cells for each gate.
        let most = rows.min(CHUNK);
        let mut places = [0; MAX_REGISTERS + 1];
        places[1] = rows * degrees[0];
        let row_length = |register: usize| {
            let length = cols * degrees[register];
            if length < LONG_ROW { length } else { length + ROW_GAP }
        };
        for (i, input) in inputs.iter().enumerate() {
            let matrix = input.mode == InputMode::Matrix;
            places[i + 2] = places[i + 1] + if matrix { rows * row_length(i + 1) } else { input.bytes.len() / self.width };
        }
        for register in INPUT_REGISTERS..=last {
            places[register + 1] = places[register] + most * degrees[register];
        }
        let mut cells = vec![self.base.zero(); places[last + 1]];
        let mut canonical = self.base.decode_all(seeds, &mut cells[..seeds.len() / self.width]);
        for (i, input) in inputs.iter().enumerate() {
            let place = &mut cells[places[i + 1]..places[i + 2]];
            if input.mode == InputMode::Matrix && row_length(i + 1) > LONG_ROW {
                let mut lines = input.bytes.chunks_exact(cols * input.width).zip(place.chunks_exact_mut(row_length(i + 1)));
                canonical &= lines.all(|(bytes, cells)| self.base.decode_all(bytes, &mut cells[..cols * degrees[i + 1]]));
            } else {
                canonical &= self.base.decode_all(input.bytes, place);
            }
        }
        if !canonical {
            return Err(TowerError::NonCanonicalElement);
        }
        // Rows are independent, so each gate runs over many of them.
        for start in (0..rows).step_by(CHUNK) {
            let count = CHUNK.min(rows - start);
            for step in 0..cols {
                let col = if plan.reverse { cols - 1 - step } else { step };
                if !mask.is_empty() && mask[col / 8] & (1 << (col % 8)) == 0 {
                    continue;
                }
                let operand = |register: usize| {
                    let degree = degrees[register];
                    let (first, stride) = match register {
                        0 => (start * degree, degree),
                        1 | 2 => match plan.modes[register - 1] {
                            InputMode::Matrix => (start * row_length(register) + col * degree, row_length(register)),
                            InputMode::Vector => (col * degree, 0),
                            InputMode::Scalar | InputMode::Absent => (0, 0),
                        },
                        _ => (0, degree),
                    };
                    (places[register] + first, stride)
                };
                for (i, gate) in plan.gates.iter().enumerate() {
                    let dest = INPUT_REGISTERS + i;
                    let (before, out) = cells.split_at_mut(places[dest]);
                    let view = |register: u8| {
                        let register = usize::from(register);
                        let (place, stride) = operand(register);
                        Operand { elements: &before[place..], stride, degree: degrees[register], level: levels[register] }
                    };
                    let (x, y) = (view(gate.lhs), view(gate.rhs));
                    self.apply_gate(kernel.as_ref(), gate.op, count, x, y, &mut out[..count * degrees[dest]]);
                }
                let (states, results) = cells.split_at_mut(places[last]);
                states[start * degrees[0]..(start + count) * degrees[0]].clone_from_slice(&results[..count * degrees[0]]);
            }
        }
        let mut out = Vec::with_capacity(rows * seed_width);
        self.base.encode_all(&cells[..rows * degrees[0]], &mut out);
        Ok(out)
    }

    pub(super) fn apply_gate(
        &mut self,
        kernel: Option<&B::Kernel>,
        op: FieldOp,
        count: usize,
        x: Operand<'_, E>,
        y: Operand<'_, E>,
        out: &mut [E],
    ) {
        if let Some(kernel) = kernel {
            return kernel.apply(op, count, x, y, out);
        }
        let Self { base, levels, scratch, .. } = self;
        apply_cells(base, op, count, x, y, out, |level, short, wide, out| Self::mul(base, levels, level, short, wide, out, scratch));
    }
}

/// The values of one register in consecutive cells.
#[derive(Clone, Copy)]
pub struct Operand<'a, E> {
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

fn apply_cells<B: Base>(
    base: &B,
    op: FieldOp,
    count: usize,
    x: Operand<'_, B::E>,
    y: Operand<'_, B::E>,
    out: &mut [B::E],
    mut mul: impl FnMut(usize, &[B::E], &[B::E], &mut [B::E]),
) {
    match op {
        FieldOp::Mul => {
            let (short, wide) = if x.degree <= y.degree { (x, y) } else { (y, x) };
            let cells = out.chunks_exact_mut(wide.degree).take(count).enumerate();
            cells.for_each(|(i, out)| mul(short.level, short.cell(i), wide.cell(i), out));
        }
        FieldOp::Add | FieldOp::Sub if x.degree == y.degree && x.stride == x.degree && y.stride == y.degree => {
            let pairs = out[..count * x.degree].iter_mut().zip(x.elements.iter().zip(y.elements));
            if matches!(op, FieldOp::Sub) {
                pairs.for_each(|(out, (x, y))| *out = base.sub(x, y));
            } else {
                pairs.for_each(|(out, (x, y))| *out = base.add(x, y));
            }
        }
        FieldOp::Add | FieldOp::Sub => {
            let (zero, common) = (base.zero(), x.degree.min(y.degree));
            for (i, out) in out.chunks_exact_mut(x.degree.max(y.degree)).take(count).enumerate() {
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
