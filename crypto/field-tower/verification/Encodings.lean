import MixedLevels

/-!
A reduction does not depend on the encoding of the coefficients. A backend may take a whole level as one coefficient, such
as a binary field packed as bits. A plan over that backend, with its levels shifted by one, has the result of the same plan
over single coefficients.
-/

namespace Encodings

open TowerSpec TowerSpec.Tower
open MixedLevels (Preserves byGates_map)

universe u

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

/-! ## A backend that packs a level into one coefficient -/

variable {R P : Type u} [Lean.Grind.CommRing R] [Lean.Grind.CommRing P]

/-- `coefficients` gives the element of `first` that a packed coefficient stands for. This is the contract of a backend. -/
structure Packs (first : Tower R) (valid : first.Valid) (coefficients : P → first.Element) : Prop where
  one : coefficients 1 = first.scalarElement valid 1
  add : ∀ a b, coefficients (a + b) = first.addElement (coefficients a) (coefficients b)
  mul : ∀ a b, coefficients (a * b) = first.multiply valid (coefficients a) (coefficients b)

variable {first : Tower R} {valid : first.Valid} {coefficients : P → first.Element}

/-- The single coefficients of a list of packed ones. -/
def unpack (coefficients : P → first.Element) (xs : List P) : List R := (xs.map fun x => (coefficients x).val).flatten

/-- The tower over single coefficients. The packed field becomes its first levels. -/
def expand (coefficients : P → first.Element) : Tower P → Tower R
  | .base => first
  | .step lower relation => .step (expand coefficients lower) (relation.map (unpack coefficients))

omit [Lean.Grind.CommRing R] [Lean.Grind.CommRing P] in
theorem unpack_length (xs : List P) : (unpack coefficients xs).length = xs.length * first.width := by
  induction xs with
  | nil => simp [unpack]
  | cons x xs ih =>
    simp only [unpack, List.map_cons, List.flatten_cons, List.length_append, List.length_cons] at ih ⊢
    rw [ih, (coefficients x).property, Nat.succ_mul, Nat.add_comm]

omit [Lean.Grind.CommRing R] [Lean.Grind.CommRing P] in
theorem unpack_append (xs ys : List P) :
    unpack coefficients (xs ++ ys) = unpack coefficients xs ++ unpack coefficients ys := by simp [unpack]

omit [Lean.Grind.CommRing R] [Lean.Grind.CommRing P] in
theorem expand_width (t : Tower P) : (expand coefficients t).width = t.width * first.width := by
  induction t with
  | base => simp only [expand, Tower.width, Nat.one_mul]
  | step lower relation ih => simp only [expand, Tower.width, List.length_map, ih, Nat.mul_assoc]

omit [Lean.Grind.CommRing R] [Lean.Grind.CommRing P] in
theorem expand_depth (t : Tower P) : (expand coefficients t).depth = t.depth + first.depth := by
  induction t with
  | base => simp only [expand, Tower.depth, Nat.zero_add]
  | step lower relation ih => simp only [expand, Tower.depth, ih]; omega

omit [Lean.Grind.CommRing R] [Lean.Grind.CommRing P] in
include valid in
theorem expand_valid {t : Tower P} (h : t.Valid) : (expand coefficients t).Valid := by
  induction t with
  | base => exact valid
  | step lower relation ih =>
    refine ⟨ih h.1, by rw [List.length_map]; exact h.2.1, by rw [List.length_map]; exact h.2.2.1, ?_⟩
    intro c member
    obtain ⟨d, inside, rfl⟩ := List.mem_map.mp member
    rw [unpack_length, expand_width, h.2.2.2 d inside]

omit [Lean.Grind.CommRing R] [Lean.Grind.CommRing P] in
theorem expand_prefix {p t : Tower P} (h : p.IsPrefix t) : (expand coefficients p).IsPrefix (expand coefficients t) := by
  induction h with
  | refl => exact .refl
  | step _ ih => exact .step ih

omit [Lean.Grind.CommRing R] [Lean.Grind.CommRing P] in
private theorem blocks_unpack (width count : Nat) (xs : List P) (h : xs.length = count * width) :
    blocks (width * first.width) count (unpack coefficients xs) = (blocks width count xs).map (unpack coefficients) := by
  induction count generalizing xs with
  | zero => rfl
  | succ count ih =>
    rw [Nat.succ_mul] at h
    have split : unpack coefficients xs = unpack coefficients (xs.take width) ++ unpack coefficients (xs.drop width) := by
      rw [← unpack_append, List.take_append_drop]
    have size : (unpack coefficients (xs.take width)).length = width * first.width := by
      rw [unpack_length, List.length_take, Nat.min_eq_left (by omega)]
    rw [blocks, blocks, List.map_cons, ← ih (xs.drop width) (by rw [List.length_drop]; omega), split,
      List.take_left' size, List.drop_left' size]

section Models

variable {V : Type u} [Lean.Grind.CommRing V] (packs : Packs first valid coefficients) (f : RingMap R V) (x : Nat → V)

/-- A model of the single coefficients is a model of the packed ones. -/
def packedMap (model : first.Realizes f x) : RingMap P V where
  toFun a := first.eval f x (coefficients a).val
  map_zero := by
    have := congrArg (fun a => first.eval f x a.val) (packs.add 0 0)
    simp only [eval_addElement] at this
    have zero : (0 : P) + 0 = 0 := by grind
    rw [zero] at this
    grind
  map_one := by rw [packs.one, eval_scalarElement, f.map_one]
  map_add a b := by rw [packs.add, eval_addElement]
  map_mul a b := by rw [packs.mul, eval_multiply first valid _ _ f x model]
  map_neg a := by
    have sum := congrArg (fun a => first.eval f x a.val) (packs.add a (-a))
    have zero := congrArg (fun a => first.eval f x a.val) (packs.add 0 0)
    simp only [eval_addElement] at sum zero
    rw [show a + -a = 0 by grind] at sum
    rw [show (0 : P) + 0 = 0 by grind] at zero
    grind

omit [Lean.Grind.CommRing P] in
theorem first_realizes {t : Tower P} (h : (expand coefficients t).Realizes f x) : first.Realizes f x := by
  induction t with
  | base => exact h
  | step lower relation ih => exact ih h.1

theorem expand_eval (model : first.Realizes f x) {t : Tower P} (h : t.Valid) {xs : List P} (size : xs.length = t.width) :
    (expand coefficients t).eval f x (unpack coefficients xs) =
      t.eval (packedMap packs f x model) (fun i => x (i + first.depth)) xs := by
  induction t generalizing xs with
  | base =>
    match xs, size with
    | [a], _ => simp [expand, unpack, Tower.eval, packedMap]
  | step lower relation ih =>
    simp only [expand, Tower.eval, List.length_map, expand_width, expand_depth]
    rw [blocks_unpack _ _ _ size, List.map_map]
    congr 1
    apply List.map_congr_left
    intro block member
    exact ih h.1 (blocks_uniform size block member)

theorem expand_realizes {t : Tower P} (h : t.Valid) (model : (expand coefficients t).Realizes f x) :
    t.Realizes (packedMap packs f x (first_realizes f x model)) (fun i => x (i + first.depth)) := by
  induction t with
  | base => trivial
  | step lower relation ih =>
    refine ⟨ih h.1 model.1, ?_⟩
    have equation := model.2
    rw [List.length_map, expand_depth, List.map_map] at equation
    rw [equation]
    congr 1
    apply List.map_congr_left
    intro c member
    exact expand_eval packs f x _ h.1 (h.2.2.2 c member)

end Models

/-! ## Operations and reductions -/

section Results

variable (packs : Packs first valid coefficients) {t : Tower P} (h : t.Valid)

/-- An element of the packed tower with its single coefficients. -/
def expandElement (coefficients : P → first.Element) (a : t.Element) : (expand coefficients t).Element :=
  ⟨unpack coefficients a.val, by rw [unpack_length, a.property, expand_width]⟩

include packs h

private theorem ext {a b : (expand coefficients t).Element}
    (same : ∀ (V : Type u) [Lean.Grind.CommRing V] (f : RingMap R V) (x : Nat → V) (model : first.Realizes f x),
      t.Realizes (packedMap packs f x model) (fun i => x (i + first.depth)) → (expand coefficients t).Realizes f x →
        (expand coefficients t).eval f x a.val = (expand coefficients t).eval f x b.val) : a = b :=
  element_ext _ (expand_valid (valid := valid) h) fun V _ f x model =>
    same V f x (first_realizes f x model) (expand_realizes packs f x h model) model

theorem expand_add (a b : t.Element) : expandElement coefficients (t.addElement a b) =
    (expand coefficients t).addElement (expandElement coefficients a) (expandElement coefficients b) := by
  refine ext packs h fun V _ f x model _ _ => ?_
  rw [eval_addElement]
  simp only [expandElement]
  rw [expand_eval packs f x model h (t.addElement a b).property, expand_eval packs f x model h a.property,
    expand_eval packs f x model h b.property, eval_addElement]

theorem expand_sub (a b : t.Element) : expandElement coefficients (t.subElement a b) =
    (expand coefficients t).subElement (expandElement coefficients a) (expandElement coefficients b) := by
  refine ext packs h fun V _ f x model _ _ => ?_
  rw [eval_subElement]
  simp only [expandElement]
  rw [expand_eval packs f x model h (t.subElement a b).property, expand_eval packs f x model h a.property,
    expand_eval packs f x model h b.property, eval_subElement]

theorem expand_mul (a b : t.Element) : expandElement coefficients (t.multiply h a b) =
    (expand coefficients t).multiply (expand_valid (valid := valid) h) (expandElement coefficients a)
      (expandElement coefficients b) := by
  refine ext packs h fun V _ f x model packed whole => ?_
  rw [eval_multiply _ _ _ _ f x whole]
  simp only [expandElement]
  rw [expand_eval packs f x model h (t.multiply h a b).property, expand_eval packs f x model h a.property,
    expand_eval packs f x model h b.property, eval_multiply t h _ _ _ _ packed]

private theorem expand_scalar_zero : expandElement coefficients (t.scalarElement h (Nat.cast 0)) =
    (expand coefficients t).scalarElement (expand_valid (valid := valid) h) (Nat.cast 0) := by
  refine ext packs h fun V _ f x model _ _ => ?_
  simp only [expandElement]
  rw [expand_eval packs f x model h (t.scalarElement h (Nat.cast 0)).property, eval_scalarElement, eval_scalarElement,
    ← Lean.Grind.Semiring.ofNat_eq_natCast, ← Lean.Grind.Semiring.ofNat_eq_natCast, RingMap.map_zero, RingMap.map_zero]

private theorem preserves :
    letI := t.elementRing h
    letI := (expand coefficients t).elementRing (expand_valid (valid := valid) h)
    Preserves (expandElement coefficients (t := t)) :=
  letI := t.elementRing h
  letI := (expand coefficients t).elementRing (expand_valid (valid := valid) h)
  ⟨expand_scalar_zero packs h, expand_add packs h, expand_sub packs h, expand_mul packs h⟩

/-- **A reduction over packed coefficients has the result of the same gates over single coefficients.** -/
theorem packed_byGates (gates : LinearReduction.Gates) (s : t.Element) (columns : List (t.Element × t.Element)) :
    letI := t.elementRing h
    letI := (expand coefficients t).elementRing (expand_valid (valid := valid) h)
    expandElement coefficients (LinearReduction.byGates gates s columns) =
      LinearReduction.byGates gates (expandElement coefficients s)
        (columns.map fun c => (expandElement coefficients c.1, expandElement coefficients c.2)) :=
  letI := t.elementRing h
  letI := (expand coefficients t).elementRing (expand_valid (valid := valid) h)
  byGates_map (preserves packs h) gates s columns

/-- **The same holds when the packed reductions are deferred.** -/
theorem packed_deferred (gates : LinearReduction.Gates) (wf : LinearReduction.WellFormed gates) (sa sb : Bool)
    (e : LinearReduction.Expansion) (found : LinearReduction.expand gates sa sb = some e) (step firstStep fuel : Nat)
    (s : t.Element) (columns : List (t.Element × t.Element)) (shared : LinearReduction.SharesScalars sa sb columns) :
    letI := t.elementRing h
    letI := (expand coefficients t).elementRing (expand_valid (valid := valid) h)
    expandElement coefficients (LinearReduction.deferred gates e step firstStep fuel s columns) =
      LinearReduction.byGates gates (expandElement coefficients s)
        (columns.map fun c => (expandElement coefficients c.1, expandElement coefficients c.2)) := by
  letI := t.elementRing h
  letI := (expand coefficients t).elementRing (expand_valid (valid := valid) h)
  rw [reduce_correct t h gates wf sa sb e found step firstStep fuel s columns shared]
  exact packed_byGates packs h gates s columns

/-- An operand of a lower level is padded in both encodings. -/
theorem expand_pad {p : Tower P} (hpt : p.IsPrefix t) (hp : p.Valid) (a : p.Element) :
    expandElement coefficients (pad hpt h a) =
      pad (expand_prefix hpt) (expand_valid (valid := valid) h) (expandElement coefficients a) := by
  refine ext packs h fun V _ f x model packed whole => ?_
  simp only [expandElement]
  have wide := (expand_prefix (coefficients := coefficients) hpt).eval_pad (expand_valid (valid := valid) h) f x
    (xs := unpack coefficients a.val) (by rw [unpack_length, a.property, expand_width])
  refine Eq.trans ?_ wide.symm
  rw [expand_eval packs f x model h (pad hpt h a).property, expand_eval packs f x model hp a.property]
  exact hpt.eval_pad h _ _ a.property

end Results

/-! ## Levels -/

section Levels

open LinearReduction (Gates Gate)

/-- `Reduction::result_level`. A register without a level is not available. -/
def writeLevel (levels : List (Option Nat)) (g : Gate) : Option (List (Option Nat)) :=
  match levels.getD g.lhs none, levels.getD g.rhs none with
  | some l, some r => some (levels ++ [some (max l r)])
  | _, _ => none

def resultLevel (gates : Gates) (levels : List (Option Nat)) : Option Nat :=
  (gates.foldlM writeLevel levels).bind fun levels => levels.getLastD none

/-- Checking widths in place of levels gives the width of the level, if a higher level is not narrower. -/
theorem resultLevel_width (width : Nat → Nat) (monotone : ∀ a b, a ≤ b → width a ≤ width b) (gates : Gates)
    (levels : List (Option Nat)) :
    resultLevel gates (levels.map (·.map width)) = (resultLevel gates levels).map width := by
  have largest (a b : Nat) : width (max a b) = max (width a) (width b) := by
    rcases Nat.le_total a b with le | le
    · rw [Nat.max_eq_right le, Nat.max_eq_right (monotone a b le)]
    · rw [Nat.max_eq_left le, Nat.max_eq_left (monotone b a le)]
  unfold resultLevel
  induction gates generalizing levels with
  | nil =>
    simp only [List.foldlM_nil, Option.pure_def, Option.bind_some, List.getLastD_eq_getLast?, List.getLast?_map]
    cases levels.getLast? <;> rfl
  | cons g gates ih =>
    have read (r : Nat) : (levels.map (·.map width)).getD r none = (levels.getD r none).map width := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases levels[r]? <;> rfl
    simp only [List.foldlM_cons, Option.bind_eq_bind, writeLevel, read]
    cases levels.getD g.lhs none with
    | none => rfl
    | some l =>
      cases levels.getD g.rhs none with
      | none => rfl
      | some r =>
        have := ih (levels ++ [some (max l r)])
        simpa only [Option.map_some, Option.bind_some, List.map_append, List.map_cons, List.map_nil, largest] using this

/-- **The check by level accepts the plans that the check by width accepted, if levels have different widths.** -/
theorem same_plans (width : Nat → Nat) (increasing : ∀ a b, a < b → width a < width b) (gates : Gates)
    (levels : List (Option Nat)) (seed : Nat) :
    resultLevel gates (levels.map (·.map width)) = some (width seed) ↔ resultLevel gates levels = some seed := by
  have monotone (a b : Nat) (le : a ≤ b) : width a ≤ width b := by
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · exact Nat.le_of_lt (increasing a b lt)
    · exact Nat.le_refl _
  rw [resultLevel_width width monotone]
  cases resultLevel gates levels with
  | none => simp
  | some level =>
    simp only [Option.map_some, Option.some.injEq]
    refine ⟨fun same => ?_, fun same => by rw [same]⟩
    rcases Nat.lt_trichotomy level seed with lt | eq | gt
    · have := increasing _ _ lt; omega
    · exact eq
    · have := increasing _ _ gt; omega

/-- Widths of the levels of a tower, continued above it. -/
def widths {R : Type u} : Tower R → Nat → Nat
  | .base => fun level => level + 1
  | .step lower relation => fun level =>
    if level ≤ lower.depth then widths lower level else (Tower.step lower relation).width + (level - (lower.depth + 1))

theorem widths_prefix {R : Type u} {p t : Tower R} (h : p.IsPrefix t) : widths t p.depth = p.width := by
  have own (t : Tower R) : widths t t.depth = t.width := by
    cases t with
    | base => rfl
    | step lower relation =>
      have : ¬lower.depth + 1 ≤ lower.depth := by omega
      simp [widths, Tower.depth, this]
  have depth {p t : Tower R} (h : p.IsPrefix t) : p.depth ≤ t.depth := by
    induction h with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_succ_of_le ih
  induction h with
  | refl => exact own _
  | step h ih => simp only [widths, ite_eq_left (depth h)]; exact ih

/-- One encoding of the coefficients gives every level of a tower its own width, so `same_plans` applies. -/
theorem widths_increase {R : Type u} {t : Tower R} (valid : t.Valid) : ∀ a b, a < b → widths t a < widths t b := by
  induction t with
  | base => intro a b lt; simp only [widths]; omega
  | step lower relation ih =>
    intro a b lt
    have top : widths lower lower.depth = lower.width := widths_prefix .refl
    have grow := width_lt_step valid
    have low (a : Nat) (h : a ≤ lower.depth) : widths lower a ≤ lower.width := by
      rcases Nat.lt_or_eq_of_le h with lt | rfl
      · rw [← top]; exact Nat.le_of_lt (ih valid.1 _ _ lt)
      · exact Nat.le_of_eq top
    simp only [widths]
    split
    · next ha =>
      split
      · exact ih valid.1 a b lt
      · have := low a ha; omega
    · split <;> omega

/-- With packed bits, GF(2) and a field of degree 8 take one byte each. The width accepts a sum of field elements as a
state of level 0. The level rejects it. -/
example : let gates : Gates := [⟨.mul, 1, 2⟩, ⟨.add, 0, 3⟩]
    let width := fun level => if level ≤ 1 then 1 else 2
    resultLevel gates [some (width 0), some (width 1), some (width 0)] = some (width 0) ∧
      resultLevel gates [some 0, some 1, some 0] = some 1 := by decide

end Levels

/-! ## Packed bits -/

section Bits

/-- Bit `i` of a word is the coefficient of `x ^ i` over GF(2). -/
def bits (degree word : Nat) : List (Fin 2) := (List.range degree).map fun i => if word.testBit i then 1 else 0

/-- Addition of coefficients is XOR of words. -/
theorem bits_xor (degree a b : Nat) : bits degree (a ^^^ b) = List.zipWith (· + ·) (bits degree a) (bits degree b) := by
  simp only [bits, List.zipWith_map, List.zipWith_self]
  apply List.map_congr_left
  intro i _
  rw [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

/-- Words below `2 ^ degree` have different coefficients. -/
theorem bits_injective {degree a b : Nat} (ha : a < 2 ^ degree) (hb : b < 2 ^ degree) (same : bits degree a = bits degree b) :
    a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < degree
  · have := congrArg (·[i]?) same
    simp only [bits, List.getElem?_map, List.getElem?_range inside, Option.map_some, Option.some.injEq] at this
    revert this
    cases a.testBit i <;> cases b.testBit i <;> decide
  · have le : 2 ^ degree ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha le), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb le)]

/-- Every list of coefficients is a word. -/
theorem bits_surjective (coefficients : List (Fin 2)) :
    ∃ word, word < 2 ^ coefficients.length ∧ bits coefficients.length word = coefficients := by
  induction coefficients with
  | nil => exact ⟨0, by decide, rfl⟩
  | cons c coefficients ih =>
    obtain ⟨word, small, eq⟩ := ih
    refine ⟨2 * word + c.val, by rw [List.length_cons, Nat.pow_succ]; have := c.isLt; omega, ?_⟩
    have low : (2 * word + c.val) % 2 = c.val := by have := c.isLt; omega
    have high : (2 * word + c.val) / 2 = word := by have := c.isLt; omega
    rw [List.length_cons, bits, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · rw [Nat.testBit_zero, low]
      have : c = 0 ∨ c = 1 := by have := c.isLt; omega
      rcases this with rfl | rfl <;> decide
    · refine Eq.trans ?_ eq
      apply List.map_congr_left
      intro i _
      simp only [Function.comp, Nat.testBit_succ, high]

end Bits

end Encodings

#print axioms Encodings.packed_byGates
#print axioms Encodings.packed_deferred
#print axioms Encodings.expand_pad
#print axioms Encodings.same_plans
#print axioms Encodings.bits_injective
#print axioms Encodings.bits_surjective
#print axioms Encodings.widths_increase
