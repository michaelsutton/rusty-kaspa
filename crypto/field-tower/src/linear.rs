//! Reductions whose result is `s * x + terms`, where x is one or comes from scalars alone and no term uses s.
//! The products are added over many columns and reduced once. `verification/LinearReduction.lean` proves that the
//! result is the same as one gate at a time.

use super::{
    Base, FieldOp, InputMode, Reduction, SumBase, Terms, Tower, TowerError,
    reduce::{CHUNK, Operand},
    reduction_index,
};
use alloc::{vec, vec::Vec};

const INPUTS: usize = 3;
const REGISTERS: usize = INPUTS + 16;

/// Plans with fewer columns run one gate at a time, which is faster for them.
const MIN_COLUMNS: u16 = 16;

const SETUP_STARTS: u128 = 8;

/// The work of a reduction in base ring operations, as if every column were active.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ReduceCounts {
    /// Coefficients decoded from the operands or encoded into the result.
    pub coefficients: u128,
    /// Products added to a sum.
    pub products: u128,
    /// Sums reduced to a coefficient and added to the result.
    pub sums: u128,
    /// Products that are reduced one at a time.
    pub reduced_products: u128,
    /// Times that a gate or a sum starts on a block of cells.
    pub starts: u128,
    /// Cells in which a gate is evaluated.
    pub cells: u128,
    /// Coefficients added or subtracted one at a time.
    pub added: u128,
}

#[derive(Clone, Copy)]
struct Term {
    negative: bool,
    lhs: usize,
    rhs: Option<usize>,
}

pub(super) struct Linear {
    factor: Option<usize>,
    terms: Vec<Term>,
    needed: [bool; REGISTERS],
    levels: [usize; REGISTERS],
}

struct Expansion<'a> {
    plan: &'a Reduction<'a>,
    uses_state: [bool; REGISTERS],
    scalar: [bool; REGISTERS],
    factor: Option<usize>,
    terms: Vec<(bool, usize)>,
}

impl Expansion<'_> {
    fn gate(&self, register: usize) -> (FieldOp, usize, usize) {
        let gate = &self.plan.gates[register - INPUTS];
        (gate.op, usize::from(gate.lhs), usize::from(gate.rhs))
    }

    fn follow(&mut self, register: usize, negative: bool) -> Option<()> {
        if register == 0 {
            return (!negative).then_some(());
        }
        let (op, lhs, rhs) = self.gate(register);
        let (state, other) = match (self.uses_state[lhs], self.uses_state[rhs]) {
            (true, false) => (lhs, rhs),
            (false, true) => (rhs, lhs),
            _ => return None,
        };
        let subtract = match op {
            FieldOp::Add => false,
            FieldOp::Sub => true,
            FieldOp::Mul => {
                self.factor = Some(other);
                return (state == 0 && self.scalar[other] && !negative).then_some(());
            }
        };
        self.follow(state, negative ^ (subtract && state == rhs))?;
        self.terms.push((negative ^ (subtract && other == rhs), other));
        Some(())
    }
}

fn power_count(n: usize, m: usize) -> usize {
    (n * m).isqrt().clamp(1, n)
}

struct Slots {
    depth: usize,
    short: usize,
    span: usize,
    slots: Vec<usize>,
}

impl Slots {
    fn new<E>(levels: &[(usize, Terms<E>)], depth: usize) -> Self {
        let (mut slots, mut span) = (vec![0], 1);
        for (k, _) in &levels[..depth] {
            slots = (0..*k).flat_map(|power| slots.iter().map(move |slot| slot + power * span)).collect();
            span *= 2 * k - 1;
        }
        Self { depth, short: slots.len(), span, slots }
    }

    fn at(&self, i: usize) -> usize {
        i / self.short * self.span + self.slots[i % self.short]
    }
}

struct Group<S> {
    negative: bool,
    degrees: [usize; 2],
    slots: Slots,
    sums: Vec<S>,
}

impl<B: SumBase<E = E>, E: Clone + PartialEq> Tower<B, E> {
    fn degree_at(&self, level: usize) -> usize {
        if level == 0 { 1 } else { self.index[level - 1].degree }
    }

    fn products_at(&self, level: usize) -> u128 {
        if level == 0 { 1 } else { self.index[level - 1].products }
    }

    fn mixed_products(&self, a: usize, b: usize) -> u128 {
        let (low, high) = (a.min(b), a.max(b));
        self.products_at(low) * (self.degree_at(high) / self.degree_at(low)) as u128
    }

    /// The length of an unreduced product and the base products that reduce it.
    fn unreduced(&self, level: usize) -> (u128, u128) {
        let (mut span, mut reductions, mut products) = (1, 0, 1);
        for ((k, terms), index) in self.levels[..level].iter().zip(&self.index) {
            let rows = (2 * k - 1) as u128;
            reductions = rows * reductions + ((k - 1) * terms.len()) as u128 * products;
            products = index.products;
            span *= rows;
        }
        (span, reductions)
    }

    fn register_levels(plan: &Reduction<'_>) -> [usize; REGISTERS] {
        let mut levels = [0; REGISTERS];
        levels[..INPUTS].copy_from_slice(&plan.levels.map(usize::from));
        for (i, gate) in plan.gates.iter().enumerate() {
            levels[INPUTS + i] = levels[usize::from(gate.lhs)].max(levels[usize::from(gate.rhs)]);
        }
        levels
    }

    /// None if the plan is not linear in the state or has few columns.
    pub(super) fn linear(&self, plan: &Reduction<'_>) -> Option<Linear> {
        if plan.cols < MIN_COLUMNS {
            return None;
        }
        let mut expansion =
            Expansion { plan, uses_state: [false; REGISTERS], scalar: [false; REGISTERS], factor: None, terms: vec![] };
        expansion.uses_state[0] = true;
        for (scalar, mode) in expansion.scalar[1..].iter_mut().zip(plan.modes) {
            *scalar = mode == InputMode::Scalar;
        }
        for register in INPUTS..INPUTS + plan.gates.len() {
            let (_, lhs, rhs) = expansion.gate(register);
            expansion.uses_state[register] = expansion.uses_state[lhs] || expansion.uses_state[rhs];
            expansion.scalar[register] = expansion.scalar[lhs] && expansion.scalar[rhs];
        }
        expansion.follow(INPUTS + plan.gates.len() - 1, false)?;
        let factor = expansion.factor;

        let terms: Vec<Term> = expansion
            .terms
            .iter()
            .map(|&(negative, register)| {
                if factor.is_none()
                    && register >= INPUTS
                    && let (FieldOp::Mul, lhs, rhs) = expansion.gate(register)
                {
                    return Term { negative, lhs, rhs: Some(rhs) };
                }
                Term { negative, lhs: register, rhs: None }
            })
            .collect();

        let mut needed = [false; REGISTERS];
        for register in terms.iter().flat_map(|term| [Some(term.lhs), term.rhs]).chain([factor]).flatten() {
            needed[register] = true;
        }
        for register in (INPUTS..INPUTS + plan.gates.len()).rev() {
            if needed[register] {
                let (_, lhs, rhs) = expansion.gate(register);
                (needed[lhs], needed[rhs]) = (true, true);
            }
        }
        Some(Linear { factor, terms, needed, levels: Self::register_levels(plan) })
    }

    /// Counts the work for any mask. None if the plan cannot be deferred.
    pub(super) fn reduce_counts(&self, plan: &Reduction<'_>, zero_seeds: bool, defer: bool) -> Option<ReduceCounts> {
        let (m, n) = (u128::from(plan.rows), u128::from(plan.cols));
        let cells = m * n;
        let degree = |level: usize| self.degree_at(level) as u128;
        let size = |mode, level: u8| {
            degree(level.into())
                * match mode {
                    InputMode::Matrix => cells,
                    InputMode::Vector => n,
                    InputMode::Scalar => 1,
                    InputMode::Absent => 0,
                }
        };
        let [state, a, b] = plan.levels;
        let results = m * degree(state.into());
        let mut counts = ReduceCounts {
            coefficients: size(plan.modes[0], a) + size(plan.modes[1], b) + if zero_seeds { results } else { 2 * results },
            ..Default::default()
        };
        let linear = if defer { Some(self.linear(plan)?) } else { None };
        let powers = power_count(plan.cols.into(), plan.rows.into()) as u128;
        let blocks = match &linear {
            None => n * m.div_ceil(CHUNK as u128),
            Some(Linear { factor: None, .. }) => m * n.div_ceil(CHUNK as u128),
            Some(_) => m * n.div_ceil(powers),
        };
        let levels = Self::register_levels(plan);
        for (i, gate) in plan.gates.iter().enumerate() {
            let register = INPUTS + i;
            if linear.as_ref().is_some_and(|linear| !linear.needed[register]) {
                continue;
            }
            counts.starts += blocks;
            counts.cells += cells;
            match gate.op {
                FieldOp::Add | FieldOp::Sub => counts.added += cells * degree(levels[register]),
                FieldOp::Mul => {
                    counts.reduced_products +=
                        cells * self.mixed_products(levels[usize::from(gate.lhs)], levels[usize::from(gate.rhs)])
                }
            }
        }
        let Some(linear) = linear else { return Some(counts) };
        counts.starts += SETUP_STARTS;

        let sum = |counts: &mut ReduceCounts, times: u128, a: usize, b: usize, new_sum: bool| {
            counts.starts += blocks;
            counts.products += cells * degree(a) * degree(b);
            if new_sum {
                let (span, reductions) = self.unreduced(a.min(b));
                let parts = times * (degree(a.max(b)) / degree(a.min(b)));
                counts.sums += parts * span;
                counts.reduced_products += parts * reductions;
            }
        };
        let Some(factor) = linear.factor else {
            let mut groups = Vec::new();
            for term in &linear.terms {
                let group = (term.negative, linear.term_levels(term));
                sum(&mut counts, m, group.1[0], group.1[1], !groups.contains(&group));
                groups.push(group);
            }
            return Some(counts);
        };
        let x = levels[factor];
        counts.reduced_products += (powers - 1) * self.products_at(x) + blocks * self.mixed_products(x, levels[0]);
        counts.starts += blocks;
        if let Some(tail) = linear.tail_level() {
            if !linear.has_plain_tail() {
                counts.starts += blocks * linear.terms.len() as u128;
                counts.cells += cells * linear.terms.len() as u128;
                counts.added += cells * linear.terms.len() as u128 * degree(tail);
            }
            sum(&mut counts, blocks, x, tail, true);
        }
        Some(counts)
    }

    pub(super) fn reduce_linear(
        &mut self,
        plan: &Reduction<'_>,
        linear: &Linear,
        seeds: &[u8],
        inputs: [&[u8]; 2],
        mask: &[u8],
    ) -> Result<Vec<u8>, TowerError> {
        let (rows, all_columns) = (usize::from(plan.rows), usize::from(plan.cols));
        let degrees = linear.levels.map(|level| self.degree_at(level));
        let state_degree = degrees[0];
        let mut states = vec![self.base.zero(); rows * state_degree];
        if !seeds.is_empty() {
            Self::decode(&self.base, self.width, seeds, &mut states)?;
        }
        let mut decoded = [Vec::new(), Vec::new()];
        for (elements, bytes) in decoded.iter_mut().zip(inputs) {
            elements.resize(bytes.len() / self.width, self.base.zero());
            Self::decode(&self.base, self.width, bytes, elements)?;
        }

        let mut columns = all_columns;
        if !mask.is_empty() || (plan.reverse && linear.factor.is_some()) {
            let mut order: Vec<usize> =
                (0..all_columns).filter(|column| mask.is_empty() || mask[column / 8] >> (column % 8) & 1 == 1).collect();
            if plan.reverse {
                order.reverse();
            }
            columns = order.len();
            for (i, elements) in decoded.iter_mut().enumerate() {
                if matches!(plan.modes[i], InputMode::Matrix | InputMode::Vector) {
                    let degree = degrees[i + 1];
                    let mut kept = Vec::with_capacity(elements.len() / all_columns * columns);
                    for row in elements.chunks_exact(all_columns * degree) {
                        order.iter().for_each(|column| kept.extend_from_slice(&row[column * degree..(column + 1) * degree]));
                    }
                    *elements = kept;
                }
            }
        }
        if columns == 0 {
            return Ok(Self::encode(&self.base, &states, states.len() * self.width));
        }

        // Taken from the plan, not from the active columns, so that a mask cannot add work to the counted one.
        let step = if linear.factor.is_some() { power_count(all_columns, rows) } else { CHUNK };
        let first = if linear.factor.is_none() || columns.is_multiple_of(step) { step.min(columns) } else { columns % step };
        let mut cells = Cells { plan, columns, degrees, inputs: decoded, results: core::array::from_fn(|_| Vec::new()) };
        for (register, result) in cells.results.iter_mut().enumerate().skip(INPUTS) {
            if linear.needed[register] {
                *result = vec![self.base.zero(); step.min(columns) * degrees[register]];
            }
        }
        let one = [self.base.one()];
        let mut groups: Vec<Group<B::Sum>> = Vec::new();
        let mut group_of = |negative, [a, b]: [usize; 2]| {
            let pair = [self.degree_at(a), self.degree_at(b)];
            let found = groups.iter().position(|group| group.negative == negative && group.degrees == pair);
            found.unwrap_or_else(|| {
                let slots = Slots::new(&self.levels, a.min(b));
                let sums = vec![self.base.sum_zero(); pair[0].max(pair[1]) / slots.short * slots.span];
                groups.push(Group { negative, degrees: pair, slots, sums });
                groups.len() - 1
            })
        };
        let tail_level = linear.tail_level();
        let term_groups: Vec<usize> = match (linear.factor, tail_level) {
            (None, _) => linear.terms.iter().map(|term| group_of(term.negative, linear.term_levels(term))).collect(),
            (Some(factor), Some(tail)) => vec![group_of(false, [linear.levels[factor], tail])],
            (Some(_), None) => vec![],
        };
        let tail_degree = tail_level.map_or(0, |level| self.degree_at(level));
        let mut tail = vec![self.base.zero(); if linear.has_plain_tail() { 0 } else { tail_degree * step }];
        let mut powers = Vec::new();

        for (row, state) in states.chunks_exact_mut(state_degree).enumerate() {
            let (mut start, mut end) = (0, first);
            while start < columns {
                let count = end - start;
                for (i, gate) in plan.gates.iter().enumerate() {
                    let register = INPUTS + i;
                    if linear.needed[register] {
                        let mut out = core::mem::take(&mut cells.results[register]);
                        let [x, y] = [gate.lhs, gate.rhs].map(|register| cells.view(linear, register.into(), row, start));
                        self.apply_gate(gate.op, count, x, y, &mut out);
                        cells.results[register] = out;
                    }
                }
                let Self { base, levels, result, scratch, .. } = &mut *self;
                if let Some(factor) = linear.factor {
                    let degree = degrees[factor];
                    if powers.is_empty() {
                        let x = cells.view(linear, factor, row, start).cell(0);
                        powers = vec![base.zero(); (step + 1) * degree];
                        powers[step * degree] = base.one();
                        for i in (0..step).rev() {
                            let (out, previous) = powers[i * degree..(i + 2) * degree].split_at_mut(degree);
                            if i + 1 == step {
                                out.clone_from_slice(x);
                            } else {
                                Self::mul(base, levels, linear.levels[factor], x, previous, out, scratch);
                            }
                        }
                    }
                    let (power, weights) = powers[(step - count) * degree..].split_at(degree);
                    Self::mul(base, levels, linear.levels[factor], power, state, &mut result[..state_degree], scratch);
                    state.clone_from_slice(&result[..state_degree]);
                    if let [group] = term_groups[..] {
                        let group = &mut groups[group];
                        let values = if linear.has_plain_tail() {
                            cells.view(linear, linear.terms[0].lhs, row, start)
                        } else {
                            cells.sum_terms(base, linear, (row, start, count), tail_degree, &mut tail);
                            Operand { elements: &tail, stride: tail_degree, degree: tail_degree, level: 0 }
                        };
                        let weights = Operand { elements: weights, stride: degree, degree, level: 0 };
                        group.add(base, count, weights, values);
                        Self::finish(base, levels, group, state, result, scratch);
                    }
                } else {
                    for (term, &group) in linear.terms.iter().zip(&term_groups) {
                        let rhs = term.rhs.map_or(Operand { elements: &one, stride: 0, degree: 1, level: 0 }, |register| {
                            cells.view(linear, register, row, start)
                        });
                        groups[group].add(base, count, cells.view(linear, term.lhs, row, start), rhs);
                    }
                }
                (start, end) = (end, (end + step).min(columns));
            }
            if linear.factor.is_none() {
                let Self { base, levels, result, scratch, .. } = &mut *self;
                groups.iter_mut().for_each(|group| Self::finish(base, levels, group, state, result, scratch));
            }
        }
        Ok(Self::encode(&self.base, &states, states.len() * self.width))
    }

    fn finish(
        base: &B,
        levels: &[(usize, Terms<E>)],
        group: &mut Group<B::Sum>,
        state: &mut [E],
        result: &mut [E],
        scratch: &mut [E],
    ) {
        let Slots { depth, short, span, .. } = group.slots;
        let mut reduced = Vec::with_capacity(span);
        for (sums, state) in group.sums.chunks_exact_mut(span).zip(state.chunks_exact_mut(short)) {
            reduced.clear();
            reduced.extend(sums.iter().map(|sum| base.sum_reduce(sum)));
            sums.fill(base.sum_zero());
            if !group.negative {
                Self::collapse(base, &levels[..depth], span, &reduced, state, scratch);
                continue;
            }
            let out = &mut result[..short];
            out.fill_with(|| base.zero());
            Self::collapse(base, &levels[..depth], span, &reduced, out, scratch);
            state.iter_mut().zip(out).for_each(|(state, out)| *state = base.sub(state, out));
        }
    }

    /// Adds an unreduced product to `out`. Lower levels are reduced first.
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
        for m in (k..2 * k - 1).rev() {
            let (pending, leading) = high.split_at_mut((m - k) * stride);
            for (i, coefficient) in terms {
                let target = Self::coefficient(out, pending, stride, reduction_index(m, k, *i));
                Self::add_product(base, lower, lower.len(), coefficient, &leading[..stride], target, rest);
            }
        }
    }
}

impl Linear {
    #[cfg(test)]
    pub(super) fn has_factor(&self) -> bool {
        self.factor.is_some()
    }

    fn term_levels(&self, term: &Term) -> [usize; 2] {
        [self.levels[term.lhs], term.rhs.map_or(0, |register| self.levels[register])]
    }

    fn tail_level(&self) -> Option<usize> {
        self.terms.iter().map(|term| self.levels[term.lhs]).max()
    }

    fn has_plain_tail(&self) -> bool {
        matches!(self.terms[..], [Term { negative: false, .. }])
    }
}

struct Cells<'a, E> {
    plan: &'a Reduction<'a>,
    columns: usize,
    degrees: [usize; REGISTERS],
    inputs: [Vec<E>; 2],
    results: [Vec<E>; REGISTERS],
}

impl<E: Clone> Cells<'_, E> {
    fn view(&self, linear: &Linear, register: usize, row: usize, start: usize) -> Operand<'_, E> {
        let (degree, level) = (self.degrees[register], linear.levels[register]);
        if register >= INPUTS {
            return Operand { elements: &self.results[register], stride: degree, degree, level };
        }
        let input = &self.inputs[register - 1];
        let first = match self.plan.modes[register - 1] {
            InputMode::Matrix => row * self.columns + start,
            InputMode::Vector => start,
            InputMode::Scalar | InputMode::Absent => return Operand { elements: input, stride: 0, degree, level },
        };
        Operand { elements: &input[first * degree..], stride: degree, degree, level }
    }

    fn sum_terms<B: Base<E = E>>(
        &self,
        base: &B,
        linear: &Linear,
        (row, start, count): (usize, usize, usize),
        degree: usize,
        out: &mut [E],
    ) {
        out.fill_with(|| base.zero());
        for term in &linear.terms {
            let values = self.view(linear, term.lhs, row, start);
            for (column, out) in out.chunks_exact_mut(degree).take(count).enumerate() {
                for (out, value) in out.iter_mut().zip(values.cell(column)) {
                    *out = if term.negative { base.sub(out, value) } else { base.add(out, value) };
                }
            }
        }
    }
}

impl<S: Clone> Group<S> {
    fn add<B: SumBase<Sum = S>>(&mut self, base: &B, count: usize, x: Operand<'_, B::E>, y: Operand<'_, B::E>) {
        let [dx, dy] = self.degrees;
        for i in 0..dx {
            for j in 0..dy {
                let entry = &mut self.sums[self.slots.at(i) + self.slots.at(j)];
                let mut sum = entry.clone();
                if x.stride == 0 || y.stride == 0 {
                    (0..count).for_each(|column| base.sum_add_mul(&mut sum, &x.cell(column)[i], &y.cell(column)[j]));
                } else {
                    let columns = x.elements[i..].iter().step_by(x.stride).zip(y.elements[j..].iter().step_by(y.stride));
                    columns.take(count).for_each(|(x, y)| base.sum_add_mul(&mut sum, x, y));
                }
                *entry = sum;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::{Base, FieldOp::*, Gate, InputMode, Reduction, ResidueTower, SumBase, Tower, coefficients::Residues};
    use alloc::{rc::Rc, vec, vec::Vec};
    use core::cell::Cell;
    use std::println;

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
        fn elements(&mut self, p: &[u8], count: usize) -> Vec<u8> {
            let mut out = vec![];
            for _ in 0..count {
                let mut largest = p.to_vec();
                let i = largest.iter().position(|b| *b > 0).unwrap();
                largest[..i].fill(0xff);
                largest[i] -= 1;
                if self.below(3) > 0 {
                    let top = largest.len() - 1;
                    largest[..top].fill_with(|| self.next() as u8);
                    largest[top] = self.below(usize::from(p[top]).max(1)) as u8;
                }
                out.extend(largest);
            }
            out
        }
    }

    #[derive(Default)]
    struct Work {
        coded: Cell<u128>,
        products: Cell<u128>,
        sums: Cell<u128>,
        reduced: Cell<u128>,
        added: Cell<u128>,
    }

    struct Counting(Residues<u64>, Rc<Work>);

    fn tick(counter: &Cell<u128>) {
        counter.set(counter.get() + 1);
    }

    impl Base for Counting {
        type E = u64;
        fn width(&self) -> usize {
            self.0.width()
        }
        fn decode(&self, bytes: &[u8]) -> Option<u64> {
            tick(&self.1.coded);
            self.0.decode(bytes)
        }
        fn encode(&self, value: &u64, out: &mut Vec<u8>) {
            tick(&self.1.coded);
            self.0.encode(value, out);
        }
        fn zero(&self) -> u64 {
            0
        }
        fn add(&self, a: &u64, b: &u64) -> u64 {
            tick(&self.1.added);
            self.0.add(a, b)
        }
        fn sub(&self, a: &u64, b: &u64) -> u64 {
            tick(&self.1.added);
            self.0.sub(a, b)
        }
        fn mul(&self, a: &u64, b: &u64) -> u64 {
            tick(&self.1.reduced);
            self.0.mul(a, b)
        }
        fn add_mul(&self, sum: &u64, a: &u64, b: &u64) -> u64 {
            tick(&self.1.reduced);
            self.0.add_mul(sum, a, b)
        }
    }

    impl SumBase for Counting {
        type Sum = <Residues<u64> as SumBase>::Sum;
        fn one(&self) -> u64 {
            1
        }
        fn sum_zero(&self) -> Self::Sum {
            self.0.sum_zero()
        }
        fn sum_add_mul(&self, sum: &mut Self::Sum, a: &u64, b: &u64) {
            tick(&self.1.products);
            self.0.sum_add_mul(sum, a, b);
        }
        fn sum_reduce(&self, sum: &Self::Sum) -> u64 {
            tick(&self.1.sums);
            self.0.sum_reduce(sum)
        }
    }

    fn check_work(p: &[u8], desc: &[u8], plan: &Reduction<'_>, [seeds, a, b, mask]: [&[u8]; 4], defer: bool) {
        let work = Rc::new(Work::default());
        let mut tower = Tower::new(Counting(Residues::<u64>::new(p), work.clone()), desc).unwrap();
        for counter in [&work.coded, &work.products, &work.sums, &work.reduced, &work.added] {
            counter.set(0);
        }
        tower.reduce(plan, seeds, a, b, mask, defer).unwrap();
        let Some(counts) = tower.reduce_counts(plan, seeds.is_empty(), defer) else { return };
        assert!(work.coded.get() <= counts.coefficients, "coefficients");
        assert!(work.products.get() <= counts.products, "products");
        assert!(work.sums.get() <= counts.sums, "sums");
        assert!(work.reduced.get() <= counts.reduced_products, "reduced products");
        assert!(work.added.get() <= counts.added + 2 * counts.sums, "additions");
    }

    #[test]
    fn a_mask_cannot_add_work() {
        // 15 active columns of 16 need five steps of three powers but only four steps of four.
        let a = vec![3; 1];
        let b: Vec<u8> = (0..16).collect();
        let gates = [Gate { op: Mul, lhs: 0, rhs: 1 }, Gate { op: Add, lhs: 3, rhs: 2 }];
        for active in 0..=16u32 {
            let mask = ((1u32 << active) - 1).to_le_bytes();
            let plan = Reduction {
                rows: 1,
                cols: 16,
                levels: [0; 3],
                modes: [InputMode::Scalar, InputMode::Vector],
                reverse: false,
                gates: &gates,
            };
            check_work(&[17], &[], &plan, [&[1], &a, &b, &mask[..2]], true);
        }
    }

    #[test]
    fn schedules_match_gates() {
        use InputMode::*;
        let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
        let e = |p: &[u8], v: &[u8]| {
            v.iter()
                .flat_map(|b| {
                    let mut c = vec![0; p.len()];
                    c[0] = *b;
                    c
                })
                .collect::<Vec<_>>()
        };
        let mut seen = [0; 3];
        for p in [
            vec![17],
            vec![0xff, 0xff, 0xff, 0x7f],
            vec![1, 0, 0, 0x78],
            vec![1, 0, 0, 0x7f],
            vec![1, 0, 1],
            vec![0xfe],
            vec![0xff; 4],
            vec![0xff; 8],
            vec![1, 0, 0, 0, 0xff, 0xff, 0xff, 0xff],
            vec![0xff; 16],
            vec![0xed; 32],
        ] {
            for (desc, top) in [
                ([&[2][..], &e(&p, &[2, 0]), &[2], &e(&p, &[2, 1, 0, 0])].concat(), 2usize),
                ([&[3][..], &e(&p, &[1, 5, 3]), &[2], &e(&p, &[1, 0, 2, 0, 3, 0])].concat(), 2),
                (vec![], 0),
            ] {
                let mut tower = ResidueTower::define(&p, &desc).unwrap();
                for case in 0..1500 {
                    let modes = [Matrix, Vector, Scalar, Absent];
                    let (gates, a, b) = match case % 5 {
                        0 => (vec![(Mul, 1, 2), (Add, 0, 3)], modes[rng.below(3)], modes[rng.below(3)]),
                        1 => (vec![(Mul, 1, 0), (Add, 3, 2)], Scalar, modes[rng.below(3)]),
                        2 => (vec![(Mul, 0, 1)], modes[rng.below(3)], Absent),
                        _ => {
                            let count = 1 + rng.below(7);
                            let late = rng.below(4) > 0;
                            let gates = (0..count).map(|i| {
                                let mut pick = || {
                                    let r = rng.below(3 + i);
                                    if late && r == 0 && i + 2 < count { 1 } else { r as u8 }
                                };
                                let (lhs, rhs) = (pick(), pick());
                                let op = [Add, Sub, Mul, Mul][rng.below(4)];
                                if late && i + 1 == count { (op, 0, rhs.max(1)) } else { (op, lhs, rhs) }
                            });
                            (gates.collect(), modes[rng.below(3)], modes[rng.below(3)])
                        }
                    };
                    let gates: Vec<_> = gates.into_iter().map(|(op, lhs, rhs)| Gate { op, lhs, rhs }).collect();
                    let cols = match rng.below(8) {
                        0 => 257 + rng.below(300),
                        1..=3 => 1 + rng.below(15),
                        _ => 16 + rng.below(30),
                    };
                    let rows = 1 + rng.below(4);
                    let la = rng.below(top + 1);
                    let lb = if b == Absent { 0 } else { rng.below(top + 1) };
                    let ls = la.max(lb) + rng.below(top + 1 - la.max(lb));
                    let plan = Reduction {
                        rows: rows as u16,
                        cols: cols as u16,
                        levels: [ls as u8, la as u8, lb as u8],
                        modes: [a, b],
                        reverse: rng.below(2) == 0,
                        gates: &gates,
                    };
                    let mut input = |mode, level: usize| {
                        let count = match mode {
                            Matrix => rows * cols,
                            Vector => cols,
                            Scalar => 1,
                            Absent => 0,
                        };
                        rng.elements(&p, count * tower.width_at_level(level as u8).unwrap() / p.len())
                    };
                    let (a, b) = (input(a, la), input(b, lb));
                    let ds = tower.width_at_level(ls as u8).unwrap() / p.len();
                    let seeds = if rng.below(3) == 0 { vec![] } else { rng.elements(&p, rows * ds) };
                    let mut mask = vec![];
                    if rng.below(2) == 0 {
                        mask = (0..cols.div_ceil(8)).map(|_| if rng.below(5) == 0 { 0 } else { rng.next() as u8 }).collect();
                        if cols % 8 != 0 {
                            *mask.last_mut().unwrap() &= (1 << (cols % 8)) - 1;
                        }
                    }
                    let expected = tower.reduce(&plan, &seeds, &a, &b, &mask, false);
                    let actual = tower.reduce(&plan, &seeds, &a, &b, &mask, true);
                    let text: Vec<_> = gates
                        .iter()
                        .map(|g| {
                            (
                                match g.op {
                                    Add => '+',
                                    Sub => '-',
                                    Mul => '*',
                                },
                                g.lhs,
                                g.rhs,
                            )
                        })
                        .collect();
                    assert_eq!(actual, expected, "{p:?} {text:?} {rows}x{cols} levels {:?}", plan.levels);
                    if expected.is_ok() && p.len() <= 8 {
                        for defer in [false, true] {
                            check_work(&p, &desc, &plan, [&seeds, &a, &b, &mask], defer);
                        }
                    }
                    if expected.is_ok() && cols >= 16 {
                        seen[match tower.deferred(&plan) {
                            Some(false) => 0,
                            Some(true) => 1,
                            None => 2,
                        }] += 1;
                    }
                }
            }
        }
        println!("sums, factor, gate by gate: {seen:?}");
        assert!(seen.iter().all(|count| *count > 1_000));
    }
}
