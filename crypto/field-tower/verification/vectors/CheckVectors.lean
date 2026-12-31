import ScriptVerdict

/-!
Checks results of the Rust code against the Lean definitions, and its charges against the bounds of the price theorems. The
moduli are 2^31 - 1, which has a kernel, and 2^32 - 5, which has none. Run `run.sh`.
-/

open TowerSpec LinearReduction ReductionPrice

variable {p : Nat} [NeZero p]

/-- `x² = -1`, then `x² = 2 + i`. -/
def tower (p : Nat) [NeZero p] : Tower (Fin p) := .step (.step .base [[-1], [0]]) [[2, 1], [0, 0]]

theorem tower_valid : (tower p).Valid := by simp [tower, Tower.Valid, Tower.width]

instance : Lean.Grind.CommRing (tower p).Element := (tower p).elementRing tower_valid

/-- A list of up to four coefficients, padded with zeros. -/
def element (xs : List Nat) : (tower p).Element :=
  ⟨((xs ++ List.replicate 4 0).take 4).map (Fin.ofNat _), by simp [tower, Tower.width]⟩

inductive Mode where
  | matrix | vector | scalar | absent
  deriving DecidableEq

structure Case (p : Nat) [NeZero p] where
  rows : Nat
  columns : Nat
  levels : List Nat
  a : Mode
  b : Mode
  reverse : Bool
  gates : Gates
  seeds : List (tower p).Element
  inputs : List (List (tower p).Element)
  mask : List Nat
  result : List (tower p).Element
  units : Nat

def elements (level : Nat) (xs : List Nat) : List (tower p).Element :=
  let degree := 2 ^ level
  (blocks degree (xs.length / degree) xs).map element

def numbers (s : String) : List Nat := (s.splitOn " ").filterMap String.toNat?

def mode : Nat → Mode
  | 0 => .matrix
  | 1 => .vector
  | 2 => .scalar
  | _ => .absent

def parse (fields : List (List Nat)) : Option (Case p) :=
  match fields with
  | [[rows, columns, state, a, b, modeA, modeB, reverse, units], gates, seeds, inputA, inputB, mask, result] =>
    some {
      rows, columns, units, mask, levels := [state, a, b], a := mode modeA, b := mode modeB, reverse := reverse == 1
      gates := (blocks 3 (gates.length / 3) gates).map fun g =>
        ⟨match g.getD 0 0 with | 0 => .add | 1 => .sub | _ => .mul, g.getD 1 0, g.getD 2 0⟩
      seeds := if seeds.isEmpty then List.replicate rows 0 else elements state seeds
      inputs := [elements a inputA, elements b inputB]
      result := elements state result }
  | _ => none

def Case.input (c : Case p) (values : List (tower p).Element) (m : Mode) (row column : Nat) : (tower p).Element :=
  match m with
  | .matrix => values.getD (row * c.columns + column) 0
  | .vector => values.getD column 0
  | .scalar => values.getD 0 0
  | .absent => 0

/-- The active columns of a row in the order of the traversal. -/
def Case.row (c : Case p) (row : Nat) : List ((tower p).Element × (tower p).Element) :=
  let active := (List.range c.columns).filter fun i => c.mask.isEmpty || (c.mask.getD (i / 8) 0).testBit (i % 8)
  (if c.reverse then active.reverse else active).map fun i =>
    (c.input (c.inputs.getD 0 []) c.a row i, c.input (c.inputs.getD 1 []) c.b row i)

def qm31Level (level : Nat) : Level := List.replicate level ⟨2, 1⟩

theorem mixed_le (low high : Nat) (h : low ≤ high) :
    products (qm31Level low) * 2 ^ (high - low) ≤ products (qm31Level high) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  have power (n : Nat) : products (qm31Level n) = 5 ^ n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [qm31Level, List.replicate_succ, products, ← qm31Level, ih, Nat.pow_succ, Nat.mul_comm]
      rfl
  rw [power, power, Nat.pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) d)

/-- The shape whose charge `charge_le_separate` bounds. -/
def Case.shape (c : Case p) : Shape :=
  let sizes := c.gates.foldl (fun (levels, sizes) g =>
    let x := levels.getD g.lhs 0
    let y := levels.getD g.rhs 0
    (levels ++ [max x y], sizes ++ [(⟨if g.op = .mul then .mul else .add, 2 ^ max x y, products (qm31Level (max x y)),
      products (qm31Level (min x y)) * 2 ^ (max x y - min x y),
      mixed_le _ _ (Nat.le_trans (Nat.min_le_left ..) (Nat.le_max_left ..))⟩ : GateSize)])) (c.levels, [])
  let wide (m : Mode) (level : Nat) := if m = .absent then 0 else 2 ^ level
  ⟨c.rows, c.columns, 2 ^ c.levels.getD 0 0, wide c.a (c.levels.getD 1 0), wide c.b (c.levels.getD 2 0), sizes.2⟩

def check (size : Size) (c : Case p) : Except String Bool := do
  if !decide (WellFormed c.gates) then throw "gates are not well formed"
  let rows := (List.range c.rows).map c.row
  let expected := List.zipWith (byGates c.gates) c.seeds rows
  if expected.map Subtype.val ≠ c.result.map Subtype.val then throw "the results differ"
  let expansion := expand c.gates (c.a = .scalar) (c.b = .scalar)
  if let some e := expansion then
    for step in [1, 3, 16] do
      let deferred := List.zipWith (deferred c.gates e step (step - 1) c.columns) c.seeds rows
      if deferred.map Subtype.val ≠ expected.map Subtype.val then throw "the deferred results differ"
  -- The charge of the engine is within the bound that the price theorems use.
  let bound := charge size (c.shape.byGates size) none (8 + 3 * c.gates.length)
  if c.units > bound then throw s!"{c.units} units are more than {bound}"
  let separate := earlierCallPrice + 8 + 3 * c.gates.length + c.shape.separately size
  if 6 ≤ c.rows * c.columns * c.gates.length ∧ c.units ≥ separate then throw s!"{c.units} units are not less than {separate}"
  return expansion.isSome

def main (args : List String) : IO UInt32 := do
  let lines := (← IO.FS.readFile (args.getD 0 "vectors.txt")).splitOn "\n" |>.filter (· ≠ "")
  let mut linear := 0
  for (line, i) in lines.zipIdx do
    let result := match (line.splitOn "|").map numbers with
      | [2147483647] :: fields => (parse (p := 2147483647) fields).map (check .kernel)
      | [4294967291] :: fields => (parse (p := 4294967291) fields).map (check ⟨.bytes4, true, true⟩)
      | _ => none
    match result with
    | some (.ok isLinear) => if isLinear then linear := linear + 1
    | some (.error e) => IO.eprintln s!"line {i + 1}: {e}"; return 1
    | none => IO.eprintln s!"line {i + 1} is malformed"; return 1
  IO.println s!"{lines.length} reductions of the Rust code match the Lean definitions, {linear} of them linear."
  return if lines.length ≥ 500 ∧ linear ≥ 200 then 0 else 1
