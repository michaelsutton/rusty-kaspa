import TowerSums

/-! The loops of the bit product and the gather opcode. `TowerSums` covers the dot product. -/

namespace TowerSpec

universe u

namespace Tower

variable {R S : Type u} [Lean.Grind.CommRing R] [Lean.Grind.CommRing S] {B : Type u}

/-- Multiply by base `i` when bit `i` of the selector is set. -/
def bitProduct (t : Tower R) (mul : B → t.Element → t.Element) (bits : Nat) :
    Nat → t.Element → List B → t.Element
  | _, value, [] => value
  | i, value, b :: bases =>
    bitProduct t mul bits (i + 1) (if bits.testBit i then mul b value else value) bases

/-- The product of the selected values, where an unselected value counts as 1. -/
def selected (bits : Nat) : Nat → List S → S
  | _, [] => 1
  | i, b :: bases => (if bits.testBit i then b else 1) * selected bits (i + 1) bases

theorem eval_bitProduct (t : Tower R) (embed : B → t.Element) (mul : B → t.Element → t.Element)
    (hm : ∀ b v, t.CorrectProduct (embed b).val v.val (mul b v).val)
    (f : RingMap R S) (x : Nat → S) (hr : t.Realizes f x)
    (bits i : Nat) (value : t.Element) (bases : List B) :
    t.eval f x (t.bitProduct mul bits i value bases).val =
      t.eval f x value.val * selected bits i (bases.map (fun b => t.eval f x (embed b).val)) := by
  induction bases generalizing i value with
  | nil => simp only [bitProduct, List.map_nil, selected, Lean.Grind.Semiring.mul_one]
  | cons b bases ih =>
    have step := ((correctProduct_iff_eval _ _ _ _).mp (hm b value)).2.2.2.2 S f x hr
    rw [bitProduct, ih, List.map_cons, selected]
    split
    · rw [step]; grind
    · grind

/-- The result is the only element equal to `init` times the selected bases in every model.
`mul` may be the product at one level or the blockwise product of `mixedProduct_correct`. -/
theorem bitProduct_unique (t : Tower R) (h : t.Valid) (embed : B → t.Element)
    (mul : B → t.Element → t.Element)
    (hm : ∀ b v, t.CorrectProduct (embed b).val v.val (mul b v).val)
    (bits : Nat) (init result : t.Element) (bases : List B) :
    result = t.bitProduct mul bits 0 init bases ↔
      ∀ (V : Type u) [Lean.Grind.CommRing V] (f : RingMap R V) (x : Nat → V), t.Realizes f x →
        t.eval f x result.val =
          t.eval f x init.val * selected bits 0 (bases.map (fun b => t.eval f x (embed b).val)) := by
  constructor
  · rintro rfl V _ f x model
    exact eval_bitProduct t embed mul hm f x model bits 0 init bases
  · intro same
    apply Subtype.ext
    apply eq_of_eval_eq t h result.property (t.bitProduct mul bits 0 init bases).property
    intro V _ f x model
    rw [same V f x model, eval_bitProduct t embed mul hm f x model]

/-- A selector below `2 ^ n` selects no base past the `n` given ones. -/
theorem selector_in_range {bits n i : Nat} (fits : bits < 2 ^ n) (set : bits.testBit i = true) :
    i < n := by
  apply Nat.lt_of_not_le
  intro outside
  have small := Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide) outside)
  rw [Nat.testBit_lt_two_pow small] at set
  contradiction

end Tower

section Gather

variable {A : Type u} [Zero A]

/-- Element `index` of the source, a zero element for the marker 0xffff, or an error. -/
def sourceElement (src : List A) (width index : Nat) : Option (List A) :=
  if index = 0xffff then some (List.replicate width 0)
  else if (index + 1) * width ≤ src.length then some ((src.drop (index * width)).take width)
  else none

def gather (src : List A) (width : Nat) : List Nat → Option (List A)
  | [] => some []
  | index :: indices =>
    match sourceElement src width index, gather src width indices with
    | some element, some rest => some (element ++ rest)
    | _, _ => none

theorem sourceElement_length {src element : List A} {width index : Nat}
    (found : sourceElement src width index = some element) : element.length = width := by
  unfold sourceElement at found
  split at found
  · cases found; exact List.length_replicate
  · split at found
    · next fits =>
      cases found
      rw [Nat.succ_mul] at fits
      apply List.length_take_of_le
      rw [List.length_drop]
      omega
    · contradiction

private theorem gather_rows {src : List A} {width : Nat} {indices : List Nat} {out : List A}
    (found : gather src width indices = some out) :
    ∃ rows : List (List A), rows.length = indices.length ∧ (∀ row ∈ rows, row.length = width) ∧
      out = rows.flatten ∧ rows.map some = indices.map (sourceElement src width) := by
  induction indices generalizing out with
  | nil => cases found; exact ⟨[], rfl, by simp, rfl, rfl⟩
  | cons index indices ih =>
    unfold gather at found
    split at found
    · next element rest here later =>
      cases found
      obtain ⟨rows, count, uniform, flat, same⟩ := ih later
      refine ⟨element :: rows, by simp [count], ?_, by simp [flat], by simp [here, same]⟩
      intro row member
      rcases List.mem_cons.mp member with rfl | member
      · exact sourceElement_length here
      · exact uniform row member
    · contradiction

/-- Block `j` of the result is the element that index `j` names. -/
theorem gather_correct {src : List A} {width : Nat} {indices : List Nat} {out : List A}
    (found : gather src width indices = some out) :
    out.length = indices.length * width ∧
      (blocks width indices.length out).map some = indices.map (sourceElement src width) := by
  obtain ⟨rows, count, uniform, rfl, same⟩ := gather_rows found
  have chunks := blocks_of_flatten uniform
  rw [count] at chunks
  refine ⟨?_, by rw [chunks, same]⟩
  rw [← count]
  clear found same count chunks
  induction rows with
  | nil => simp
  | cons row rows ih =>
    rw [List.flatten_cons, List.length_append, uniform row (List.mem_cons_self ..),
      ih (fun r member => uniform r (List.mem_cons_of_mem _ member)), List.length_cons,
      Nat.succ_mul, Nat.add_comm]

/-- The opcode fails exactly when an index names no element. -/
theorem gather_fails_iff (src : List A) (width : Nat) (indices : List Nat) :
    gather src width indices = none ↔ ∃ index ∈ indices, sourceElement src width index = none := by
  induction indices with
  | nil => simp [gather]
  | cons index indices ih =>
    cases here : sourceElement src width index <;> cases later : gather src width indices <;>
      simp_all [gather]

end Gather

#print axioms Tower.eval_bitProduct
#print axioms Tower.bitProduct_unique
#print axioms Tower.selector_in_range
#print axioms gather_correct
#print axioms gather_fails_iff

end TowerSpec
