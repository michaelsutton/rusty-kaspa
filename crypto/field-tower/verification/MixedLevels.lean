import DeferredSums

/-!
The registers of a plan can have different levels. A gate works at the higher level of its operands. The results are those of
the same plan with every register padded to the top level, so the theorems about one level cover plans with several.
-/

namespace MixedLevels

open TowerSpec TowerSpec.Tower LinearReduction

universe u

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

/-! ## Gates commute with ring operations -/

section Gates

variable {S T : Type u} [Lean.Grind.CommRing S] [Lean.Grind.CommRing T]

/-- A map that preserves the operations of the gates. -/
structure Preserves (φ : S → T) : Prop where
  zero : φ 0 = 0
  add : ∀ a b, φ (a + b) = φ a + φ b
  sub : ∀ a b, φ (a - b) = φ a - φ b
  mul : ∀ a b, φ (a * b) = φ a * φ b

variable {φ : S → T} (h : Preserves φ)
include h

theorem run_map (gates : Gates) (registers : List S) :
    (run gates registers).map φ = run gates (registers.map φ) := by
  induction gates generalizing registers with
  | nil => rfl
  | cons g gates ih =>
    have read (r : Nat) : (registers.map φ).getD r 0 = φ (registers.getD r 0) := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases registers[r]? with
      | none => exact h.zero.symm
      | some x => rfl
    simp only [run, List.foldl_cons] at ih ⊢
    rw [ih, List.map_append, read, read]
    cases g.op <;> simp only [List.map_cons, List.map_nil, Op.apply, h.add, h.sub, h.mul]

theorem cell_map (gates : Gates) (s a b : S) : φ (cell gates s a b) = cell gates (φ s) (φ a) (φ b) := by
  have := run_map h gates [s, a, b]
  simp only [List.map_cons, List.map_nil] at this
  rw [cell, cell, ← this]
  cases eq : (run gates [s, a, b]).getLast? with
  | none =>
    have : run gates [s, a, b] = [] := List.getLast?_eq_none_iff.mp eq
    rw [this]
    exact h.zero
  | some x => rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_map, eq]; rfl

/-- **A map that preserves the operations preserves every reduction.** -/
theorem byGates_map (gates : Gates) (s : S) (columns : List (Column S)) :
    φ (byGates gates s columns) = byGates gates (φ s) (columns.map fun c => (φ c.1, φ c.2)) := by
  induction columns generalizing s with
  | nil => rfl
  | cons c columns ih =>
    simp only [byGates, List.foldl_cons, List.map_cons] at ih ⊢
    rw [ih, cell_map h]

end Gates

/-! ## Levels of one tower -/

variable {R : Type u} [Lean.Grind.CommRing R] {p q t : Tower R}

omit [Lean.Grind.CommRing R] in
theorem prefix_valid (h : p.IsPrefix t) (valid : t.Valid) : p.Valid := by
  induction h with
  | refl => exact valid
  | step _ ih => exact ih valid.1

omit [Lean.Grind.CommRing R] in
theorem prefix_trans (h : p.IsPrefix q) (h' : q.IsPrefix t) : p.IsPrefix t := by
  induction h' with
  | refl => exact h
  | step _ ih => exact .step ih

omit [Lean.Grind.CommRing R] in
/-- One of two levels of a tower contains the other. -/
theorem prefix_total (hp : p.IsPrefix t) (hq : q.IsPrefix t) : p.IsPrefix q ∨ q.IsPrefix p := by
  induction hp with
  | refl => exact .inr hq
  | step h ih =>
    cases hq with
    | refl => exact .inl (.step h)
    | step hq => exact ih hq

private theorem prefix_realizes (h : p.IsPrefix t) {V : Type u} [Lean.Grind.CommRing V] (f : RingMap R V) (x : Nat → V)
    (model : t.Realizes f x) : p.Realizes f x := by
  induction h with
  | refl => exact model
  | step _ ih => exact ih model.1

/-- Padding preserves the operations of the gates. -/
theorem pad_preserves (hpt : p.IsPrefix t) (hp : p.Valid) (ht : t.Valid) :
    letI := p.elementRing hp
    letI := t.elementRing ht
    Preserves (pad hpt ht) := by
  letI := p.elementRing hp
  letI := t.elementRing ht
  have padded {V : Type u} [Lean.Grind.CommRing V] (f : RingMap R V) (x : Nat → V) (a : p.Element) :
      t.eval f x (pad hpt ht a).val = p.eval f x a.val := hpt.eval_pad ht f x a.property
  constructor
  · apply element_ext t ht; intro V _ f x _
    rw [padded]
    change p.eval f x (p.scalarElement hp (Nat.cast 0)).val = t.eval f x (t.scalarElement ht (Nat.cast 0)).val
    rw [eval_scalarElement, eval_scalarElement]
  · intro a b; apply element_ext t ht; intro V _ f x _
    rw [padded]
    change p.eval f x (p.addElement a b).val = t.eval f x (t.addElement _ _).val
    rw [eval_addElement, eval_addElement, padded, padded]
  · intro a b; apply element_ext t ht; intro V _ f x _
    rw [padded]
    change p.eval f x (p.subElement a b).val = t.eval f x (t.subElement _ _).val
    rw [eval_subElement, eval_subElement, padded, padded]
  · intro a b; apply element_ext t ht; intro V _ f x model
    rw [padded]
    change p.eval f x (p.multiply hp a b).val = t.eval f x (t.multiply ht _ _).val
    rw [eval_multiply p hp _ _ f x (prefix_realizes hpt f x model), eval_multiply t ht _ _ f x model, padded, padded]

theorem pad_pad (hpq : p.IsPrefix q) (hqt : q.IsPrefix t) (hq : q.Valid) (ht : t.Valid) (a : p.Element) :
    pad hqt ht (pad hpq hq a) = pad (prefix_trans hpq hqt) ht a := by
  have := hpq.width_le hq
  have := hqt.width_le ht
  apply Subtype.ext
  simp only [pad, List.append_assoc, List.replicate_append_replicate]
  congr 2; omega

/-- A value with its level, which is a level of `t`. -/
structure Register (t : Tower R) where
  level : Tower R
  inside : level.IsPrefix t
  value : level.Element

variable (ht : t.Valid)

def Register.lift (r : Register t) : t.Element := pad r.inside ht r.value

omit [Lean.Grind.CommRing R] in
private theorem base_inside : (Tower.base (R := R)).IsPrefix t := by
  induction t with
  | base => exact .refl
  | step _ _ ih => exact .step ih

def Register.zero (t : Tower R) : Register t := ⟨.base, base_inside, Tower.base.scalarElement trivial (Nat.cast 0)⟩

open Classical in
/-- A gate at the higher level of its operands. -/
noncomputable def gate (op : Op) (a b : Register t) : Register t :=
  if h : a.level.IsPrefix b.level then
    letI := b.level.elementRing (prefix_valid b.inside ht)
    ⟨b.level, b.inside, op.apply (pad h (prefix_valid b.inside ht) a.value) b.value⟩
  else if h : b.level.IsPrefix a.level then
    letI := a.level.elementRing (prefix_valid a.inside ht)
    ⟨a.level, a.inside, op.apply a.value (pad h (prefix_valid a.inside ht) b.value)⟩
  else a

private theorem lift_op (hp : p.IsPrefix t) (op : Op) (a b : p.Element) :
    letI := p.elementRing (prefix_valid hp ht)
    letI := t.elementRing ht
    pad hp ht (op.apply a b) = op.apply (pad hp ht a) (pad hp ht b) := by
  letI := p.elementRing (prefix_valid hp ht)
  letI := t.elementRing ht
  have h : Preserves (pad hp ht) := pad_preserves hp (prefix_valid hp ht) ht
  cases op
  · exact h.add a b
  · exact h.sub a b
  · exact h.mul a b

theorem gate_lift (op : Op) (a b : Register t) :
    letI := t.elementRing ht
    (gate ht op a b).lift ht = op.apply (a.lift ht) (b.lift ht) := by
  letI := t.elementRing ht
  unfold gate
  split
  · next h =>
    refine (lift_op ht b.inside op _ _).trans ?_
    rw [pad_pad]; rfl
  · next h =>
    have h' := (prefix_total a.inside b.inside).resolve_left h
    rw [dite_eq_left h']
    refine (lift_op ht a.inside op _ _).trans ?_
    rw [pad_pad]; rfl

/-- The gates of one cell, each at the level of its operands. -/
noncomputable def runMixed (gates : Gates) (registers : List (Register t)) : List (Register t) :=
  gates.foldl (fun registers g =>
    registers ++ [gate ht g.op (registers.getD g.lhs (.zero t)) (registers.getD g.rhs (.zero t))]) registers

noncomputable def foldMixed (gates : Gates) (s : Register t) (columns : List (Register t × Register t)) : Register t :=
  columns.foldl (fun s c => (runMixed ht gates [s, c.1, c.2]).getLastD (.zero t)) s

private theorem lift_zero :
    letI := t.elementRing ht
    (Register.zero t).lift ht = 0 := by
  letI := t.elementRing ht
  letI := (Tower.base (R := R)).elementRing trivial
  have h : Preserves (pad base_inside ht) := pad_preserves base_inside trivial ht
  exact h.zero

theorem run_lift (gates : Gates) (registers : List (Register t)) :
    letI := t.elementRing ht
    (runMixed ht gates registers).map (·.lift ht) = run gates (registers.map (·.lift ht)) := by
  letI := t.elementRing ht
  induction gates generalizing registers with
  | nil => rfl
  | cons g gates ih =>
    have read (r : Nat) : (registers.map (·.lift ht)).getD r 0 = (registers.getD r (.zero t)).lift ht := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases registers[r]? with
      | none => exact (lift_zero ht).symm
      | some x => rfl
    have := ih (registers ++ [gate ht g.op (registers.getD g.lhs (.zero t)) (registers.getD g.rhs (.zero t))])
    refine this.trans ?_
    rw [List.map_append, List.map_cons, List.map_nil, gate_lift, ← read, ← read]
    rfl

/-- **A plan over registers of several levels has the result of the same plan over the padded inputs.** -/
theorem fold_lift (gates : Gates) (s : Register t) (columns : List (Register t × Register t)) :
    letI := t.elementRing ht
    (foldMixed ht gates s columns).lift ht =
      byGates gates (s.lift ht) (columns.map fun c => (c.1.lift ht, c.2.lift ht)) := by
  letI := t.elementRing ht
  induction columns generalizing s with
  | nil => rfl
  | cons c columns ih =>
    have one : ((runMixed ht gates [s, c.1, c.2]).getLastD (.zero t)).lift ht =
        cell gates (s.lift ht) (c.1.lift ht) (c.2.lift ht) := by
      have all := run_lift ht gates [s, c.1, c.2]
      simp only [List.map_cons, List.map_nil] at all
      rw [cell, ← all, List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_map]
      cases (runMixed ht gates [s, c.1, c.2]).getLast? with
      | none => exact lift_zero ht
      | some x => rfl
    refine (ih _).trans ?_
    rw [one]; rfl

/-- **The deferred schedule has the result of one gate at a time, each at the level of its own operands.** -/
theorem mixed_deferred (gates : Gates) (wf : WellFormed gates) (sa sb : Bool) (e : Expansion)
    (found : LinearReduction.expand gates sa sb = some e) (step first fuel : Nat) (s : Register t)
    (columns : List (Register t × Register t))
    (shared : SharesScalars sa sb (columns.map fun c => (c.1.lift ht, c.2.lift ht))) :
    letI := t.elementRing ht
    deferred gates e step first fuel (s.lift ht) (columns.map fun c => (c.1.lift ht, c.2.lift ht)) =
      (foldMixed ht gates s columns).lift ht := by
  letI := t.elementRing ht
  rw [fold_lift]
  exact reduce_correct t ht gates wf sa sb e found step first fuel _ _ shared

/-- The padding keeps every coefficient, so equal padded results of one level are equal. -/
theorem pad_injective (hpt : p.IsPrefix t) {a b : p.Element} (same : pad hpt ht a = pad hpt ht b) : a = b :=
  Subtype.ext (List.append_cancel_right (congrArg Subtype.val same))

end MixedLevels

#print axioms MixedLevels.fold_lift
#print axioms MixedLevels.mixed_deferred
#print axioms MixedLevels.pad_injective
