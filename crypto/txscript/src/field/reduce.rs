//! OpFieldReduce consumes `seeds A B mask plan` and pushes one packed result per row in a single stack item.
//! Each row starts at its own seed and folds columns of A and B in the active field tower.
//! Plan bytes: rows:u16le, columns:u16le, seed/A/B levels:u8 each, flags:u8, then 1..=16 triples.
//! Flags select A (bits 0..1) and B (2..3) as matrix, shared vector, scalar or absent (0..3).
//! Bit 4 enables a shared LSB-first column mask. Bit 5 reverses traversal, keeping original bit indices.
//! Each triple is `op lhs rhs` with Add=0, Sub=1, Mul=2. Registers 0..2 are state, A, B.
//! Gate i writes register 3+i. The last result replaces the state and must have the seed's level.
//! For example, `02 00 01  00 03 02` computes a Horner step `state * A + B`.
//! A verifier must commit to the intended plan and field definition when checking witness data.

use super::{Field, FieldOp, field_error};
use crate::{TxScriptEngine, TxScriptError};
use kaspa_consensus_core::{hashing::sighash::SigHashReusedValues, mass::ScriptUnits, tx::VerifiableTransaction};
use kaspa_field_tower::{Gate, InputMode, Reduction};

const MAX_GATES: usize = 16;
const REGISTER_COUNT: usize = 3 + MAX_GATES;
// Provisional pricing for bounded plan setup, plus one script unit per encoded byte.
const PLAN_BASE_UNITS: u64 = 100;

pub(crate) fn execute<T: VerifiableTransaction, Reused: SigHashReusedValues>(
    vm: &mut TxScriptEngine<T, Reused>,
) -> Result<(), TxScriptError> {
    let [seeds, a, b, mask, encoded] = vm.dstack.pop_raw()?;
    vm.consume_script_units(ScriptUnits(PLAN_BASE_UNITS.saturating_add(encoded.len() as u64)))?;

    let mut gates = [Gate { op: FieldOp::Add, lhs: 0, rhs: 0 }; MAX_GATES];
    let plan = decode_plan(&encoded, &mask, &mut gates)?;
    let mut field = vm.field.take().ok_or_else(|| TxScriptError::InvalidState("no field defined".to_string()))?;
    let units = reduction_units(&field, &plan, [seeds.len(), a.len(), b.len(), mask.len()])?;
    vm.consume_script_units(ScriptUnits(units))?;

    let result = field.math.reduce(&plan, &seeds, &a, &b, &mask).map_err(field_error)?;
    vm.field = Some(field);
    vm.dstack.push(result.into())
}

fn decode_plan<'a>(bytes: &[u8], mask: &[u8], gates: &'a mut [Gate; MAX_GATES]) -> Result<Reduction<'a>, TxScriptError> {
    // Two little-endian u16 dimensions, three level bytes, one flags byte, then the gates.
    let &[rows_lo, rows_hi, cols_lo, cols_hi, seed_level, a_level, b_level, flags, ref body @ ..] = bytes else {
        return Err(invalid_plan("expected an eight-byte header"));
    };
    let rows = u16::from_le_bytes([rows_lo, rows_hi]);
    let cols = u16::from_le_bytes([cols_lo, cols_hi]);
    // Two mode bits each for A and B, then the mask and reverse bits.
    if flags & 0xc0 != 0 {
        return Err(invalid_plan("reserved flag bits are set"));
    }
    let (encoded_gates, tail) = body.as_chunks::<3>();
    if !(1..=MAX_GATES).contains(&encoded_gates.len()) || !tail.is_empty() {
        return Err(invalid_plan("expected 1 to 16 three-byte gates"));
    }
    // Each gate names two source registers. Gate i writes register 3 + i after state, A and B.
    for (gate, &[opcode, lhs, rhs]) in gates.iter_mut().zip(encoded_gates) {
        let op = match opcode {
            0 => FieldOp::Add,
            1 => FieldOp::Sub,
            2 => FieldOp::Mul,
            _ => return Err(invalid_plan("unknown gate operation")),
        };
        *gate = Gate { op, lhs, rhs };
    }
    let mask_width = if flags & 0x10 != 0 { usize::from(cols).div_ceil(8) } else { 0 };
    let padding_start = cols % 8;
    if mask.len() != mask_width || (padding_start != 0 && mask.last().is_some_and(|&last| last >> padding_start != 0)) {
        return Err(invalid_plan("invalid mask length or padding"));
    }
    Ok(Reduction {
        rows,
        cols,
        levels: [seed_level, a_level, b_level],
        modes: [input_mode(flags), input_mode(flags >> 2)],
        reverse: flags & 0x20 != 0,
        gates: &gates[..encoded_gates.len()],
    })
}

fn input_mode(flags: u8) -> InputMode {
    match flags & 3 {
        0 => InputMode::Matrix,
        1 => InputMode::Vector,
        2 => InputMode::Scalar,
        _ => InputMode::Absent,
    }
}

fn reduction_units(field: &Field, plan: &Reduction<'_>, lengths: [usize; 4]) -> Result<u64, TxScriptError> {
    let rows = usize::from(plan.rows);
    let cols = usize::from(plan.cols);
    let Some(cells) = rows.checked_mul(cols).filter(|cells| (1..=usize::from(u16::MAX)).contains(cells)) else {
        return Err(invalid_plan("expected 1 to 65535 cells"));
    };

    // The defined field levels have distinct, strictly increasing widths. An unset register is unavailable.
    let width_at_level = |level| field.math.width_at_level(level).ok_or_else(|| invalid_plan("undefined field level"));
    let [seed_level, a_level, b_level] = plan.levels;
    let [seed_len, a_len, b_len, _] = lengths;
    let seed_width = width_at_level(seed_level)?;
    if seed_width.checked_mul(rows) != Some(seed_len) {
        return Err(invalid_plan("seed length does not match the shape and field level"));
    }
    let mut widths = [None; REGISTER_COUNT];
    widths[0] = Some(seed_width);
    for (index, (mode, level, len)) in [(plan.modes[0], a_level, a_len), (plan.modes[1], b_level, b_len)].into_iter().enumerate() {
        let elements = match mode {
            InputMode::Matrix => cells,
            InputMode::Vector => cols,
            InputMode::Scalar => 1,
            InputMode::Absent => {
                if level != 0 || len != 0 {
                    return Err(invalid_plan("absent inputs must have level zero and no bytes"));
                }
                continue;
            }
        };
        let width = width_at_level(level)?;
        if width.checked_mul(elements) != Some(len) {
            return Err(invalid_plan("input length does not match the shape and field level"));
        }
        widths[index + 1] = Some(width);
    }

    let overflow = || invalid_plan("execution cost overflow");
    let mut units_per_cell = 0u64;
    for (index, gate) in plan.gates.iter().enumerate() {
        let width = |register: u8| {
            widths.get(usize::from(register)).copied().flatten().ok_or_else(|| invalid_plan("gate refers to an unavailable register"))
        };
        let result_width = width(gate.lhs)?.max(width(gate.rhs)?);
        widths[index + 3] = Some(result_width);
        units_per_cell = units_per_cell.checked_add(field.units(gate.op, result_width)?).ok_or_else(overflow)?;
    }
    if widths[plan.gates.len() + 2] != Some(seed_width) {
        return Err(invalid_plan("final gate level does not match the seed level"));
    }

    // Price every gate at its full width in every cell. Masking and mixed widths do not discount arithmetic.
    // Each encoded operand byte costs one unit and the engine charges the result's pushed bytes normally.
    let input_units = lengths.into_iter().map(|len| len as u64).fold(0, u64::saturating_add);
    units_per_cell.checked_mul(cells as u64).and_then(|units| units.checked_add(input_units)).ok_or_else(overflow)
}

fn invalid_plan(reason: &str) -> TxScriptError {
    TxScriptError::InvalidState(format!("invalid field reduction: {reason}"))
}
