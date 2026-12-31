import LinearReduction
import TowerSums

/-!
The elements of a valid tower form a commutative ring with the implemented operations, so `LinearReduction` holds for
coefficient lists. Sums of products that are reduced once are its sums, also for operands of two levels.
-/

namespace TowerSpec.Tower

universe u

variable {R W : Type u} [Lean.Grind.CommRing R] [Lean.Grind.CommRing W]

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

theorem eval_scalarElement {S : Type u} [Lean.Grind.CommRing S] (t : Tower R) (h : t.Valid) (c : R)
    (f : RingMap R S) (x : Nat → S) : t.eval f x (t.scalarElement h c).val = f.toFun c := by
  have base : ∀ t : Tower R, Tower.base.IsPrefix t := by
    intro t
    induction t with
    | base => exact .refl
    | step _ _ ih => exact .step ih
  exact (base t).eval_pad h f x (xs := [c]) rfl

theorem element_ext (t : Tower R) (h : t.Valid) {a b : t.Element}
    (same : ∀ (V : Type u) [Lean.Grind.CommRing V] (f : RingMap R V) (x : Nat → V),
      t.Realizes f x → t.eval f x a.val = t.eval f x b.val) : a = b :=
  Subtype.ext (eq_of_eval_eq t h a.property b.property same)

private def power (t : Tower R) (h : t.Valid) (a : t.Element) : Nat → t.Element
  | 0 => t.scalarElement h (Nat.cast 1)
  | n + 1 => t.multiply h (power t h a n) a

section Ring

variable (t : Tower R) (h : t.Valid)

/-- The elements of a valid tower form a commutative ring. Its operations are the implemented ones. -/
@[instance_reducible]
def elementRing : Lean.Grind.CommRing t.Element where
  add := t.addElement
  mul := t.multiply h
  neg a := t.subElement t.zeroElement a
  sub := t.subElement
  natCast := ⟨fun n => t.scalarElement h (Nat.cast n)⟩
  ofNat := fun n => ⟨t.scalarElement h (Nat.cast n)⟩
  intCast := ⟨fun i => t.scalarElement h (Int.cast i)⟩
  nsmul := ⟨fun n a => t.multiply h (t.scalarElement h (Nat.cast n)) a⟩
  zsmul := ⟨fun i a => t.multiply h (t.scalarElement h (Int.cast i)) a⟩
  npow := ⟨power t h⟩
  add_zero a := by
    apply element_ext t h; intro V _ f x model
    change t.eval f x (t.addElement a (t.scalarElement h (Nat.cast 0))).val = _
    rw [eval_addElement, eval_scalarElement, ← Lean.Grind.Semiring.ofNat_eq_natCast, f.map_zero]
    grind
  add_comm a b := by
    apply element_ext t h; intro V _ f x model
    change t.eval f x (t.addElement a b).val = t.eval f x (t.addElement b a).val
    simp only [eval_addElement]; grind
  add_assoc a b c := by
    apply element_ext t h; intro V _ f x model
    change t.eval f x (t.addElement (t.addElement a b) c).val = t.eval f x (t.addElement a (t.addElement b c)).val
    simp only [eval_addElement]; grind
  mul_assoc a b c := by
    apply element_ext t h; intro V _ f x model
    change t.eval f x (t.multiply h (t.multiply h a b) c).val = t.eval f x (t.multiply h a (t.multiply h b c)).val
    simp only [eval_multiply t h _ _ f x model]; grind
  mul_comm a b := by
    apply element_ext t h; intro V _ f x model
    change t.eval f x (t.multiply h a b).val = t.eval f x (t.multiply h b a).val
    simp only [eval_multiply t h _ _ f x model]; grind
  mul_one a := by
    apply element_ext t h; intro V _ f x model
    change t.eval f x (t.multiply h a (t.scalarElement h (Nat.cast 1))).val = _
    rw [eval_multiply t h _ _ f x model, eval_scalarElement, ← Lean.Grind.Semiring.ofNat_eq_natCast, f.map_one]
    grind
  one_mul a := by
    apply element_ext t h; intro V _ f x model
    change t.eval f x (t.multiply h (t.scalarElement h (Nat.cast 1)) a).val = _
    rw [eval_multiply t h _ _ f x model, eval_scalarElement, ← Lean.Grind.Semiring.ofNat_eq_natCast, f.map_one]
    grind
  left_distrib a b c := by
    apply element_ext t h; intro V _ f x model
    change t.eval f x (t.multiply h a (t.addElement b c)).val =
      t.eval f x (t.addElement (t.multiply h a b) (t.multiply h a c)).val
    simp only [eval_multiply t h _ _ f x model, eval_addElement]; grind
  right_distrib a b c := by
    apply element_ext t h; intro V _ f x model
    change t.eval f x (t.multiply h (t.addElement a b) c).val =
      t.eval f x (t.addElement (t.multiply h a c) (t.multiply h b c)).val
    simp only [eval_multiply t h _ _ f x model, eval_addElement]; grind
  zero_mul a := by
    apply element_ext t h; intro V _ f x model
    change t.eval f x (t.multiply h (t.scalarElement h (Nat.cast 0)) a).val =
      t.eval f x (t.scalarElement h (Nat.cast 0)).val
    rw [eval_multiply t h _ _ f x model, eval_scalarElement, ← Lean.Grind.Semiring.ofNat_eq_natCast, f.map_zero]
    grind
  mul_zero a := by
    apply element_ext t h; intro V _ f x model
    change t.eval f x (t.multiply h a (t.scalarElement h (Nat.cast 0))).val =
      t.eval f x (t.scalarElement h (Nat.cast 0)).val
    rw [eval_multiply t h _ _ f x model, eval_scalarElement, ← Lean.Grind.Semiring.ofNat_eq_natCast, f.map_zero]
    grind
  pow_zero a := rfl
  pow_succ a n := rfl
  ofNat_succ n := by
    apply element_ext t h; intro V _ f x model
    change t.eval f x (t.scalarElement h (Nat.cast (n + 1))).val =
      t.eval f x (t.addElement (t.scalarElement h (Nat.cast n)) (t.scalarElement h (Nat.cast 1))).val
    have succ : (Nat.cast (n + 1) : R) = Nat.cast n + Nat.cast 1 := by
      simpa only [Lean.Grind.Semiring.ofNat_eq_natCast (α := R)] using Lean.Grind.Semiring.ofNat_succ (α := R) n
    rw [eval_addElement, eval_scalarElement, eval_scalarElement, eval_scalarElement, succ, f.map_add]
  neg_add_cancel a := by
    apply element_ext t h; intro V _ f x model
    change t.eval f x (t.addElement (t.subElement t.zeroElement a) a).val =
      t.eval f x (t.scalarElement h (Nat.cast 0)).val
    rw [eval_addElement, eval_subElement, eval_zeroElement, eval_scalarElement,
      ← Lean.Grind.Semiring.ofNat_eq_natCast, f.map_zero]
    grind
  sub_eq_add_neg a b := by
    apply element_ext t h; intro V _ f x model
    change t.eval f x (t.subElement a b).val = t.eval f x (t.addElement a (t.subElement t.zeroElement b)).val
    rw [eval_subElement, eval_addElement, eval_subElement, eval_zeroElement]
    grind
  neg_zsmul i a := by
    apply element_ext t h; intro V _ f x model
    change t.eval f x (t.multiply h (t.scalarElement h (Int.cast (-i))) a).val =
      t.eval f x (t.subElement t.zeroElement (t.multiply h (t.scalarElement h (Int.cast i)) a)).val
    rw [eval_subElement, eval_zeroElement, eval_multiply t h _ _ f x model, eval_multiply t h _ _ f x model,
      eval_scalarElement, eval_scalarElement, Lean.Grind.Ring.intCast_neg, f.map_neg]
    grind
  zsmul_natCast_eq_nsmul n a := by
    have cast : (Int.cast (Int.ofNat n) : R) = Nat.cast n :=
      (Lean.Grind.Ring.intCast_ofNat (α := R) n).trans (Lean.Grind.Semiring.ofNat_eq_natCast n)
    exact congrArg (fun s : R => t.multiply h (t.scalarElement h s) a) cast
  intCast_ofNat n := by
    have cast : (Int.cast (Int.ofNat n) : R) = Nat.cast n :=
      (Lean.Grind.Ring.intCast_ofNat (α := R) n).trans (Lean.Grind.Semiring.ofNat_eq_natCast n)
    exact congrArg (t.scalarElement h) cast
  intCast_neg i := by
    apply element_ext t h; intro V _ f x model
    change t.eval f x (t.scalarElement h (Int.cast (-i))).val =
      t.eval f x (t.subElement t.zeroElement (t.scalarElement h (Int.cast i))).val
    rw [eval_subElement, eval_zeroElement, eval_scalarElement, eval_scalarElement, Lean.Grind.Ring.intCast_neg,
      f.map_neg]
    grind

end Ring

/-! ## The result of a plan on coefficient lists -/

/-- **The deferred evaluation gives the same coefficients as one gate at a time.** -/
theorem reduce_correct (t : Tower R) (h : t.Valid) (gates : LinearReduction.Gates)
    (wf : LinearReduction.WellFormed gates) (sa sb : Bool) (e : LinearReduction.Expansion)
    (found : LinearReduction.expand gates sa sb = some e) (step first fuel : Nat) (s : t.Element)
    (columns : List (t.Element × t.Element)) (shared : LinearReduction.SharesScalars sa sb columns) :
    letI := t.elementRing h
    LinearReduction.deferred gates e step first fuel s columns = LinearReduction.byGates gates s columns :=
  letI := t.elementRing h
  LinearReduction.deferred_eq_byGates gates wf sa sb e found step first fuel s columns shared

/-! ## Sums that are reduced once -/

/-- `Group::add` and `finish`: the pairs are summed without reduction, and the sum is reduced once. -/
theorem deferredSum_eq_sum (q : RingMap W R) (lift : R → W) (hl : ∀ r, q.toFun (lift r) = r)
    (t : Tower R) (h : t.Valid) (pairs : List (t.Element × t.Element)) :
    letI := t.elementRing h
    t.deferredSum q lift h pairs = LinearReduction.sum (pairs.map fun p => p.1 * p.2) := by
  letI := t.elementRing h
  rw [deferredSum_eq_separateSum q lift hl t h pairs, separateSum]
  have zero : t.zeroElement = (0 : t.Element) := by
    apply element_ext t h; intro V _ f x model
    change _ = t.eval f x (t.scalarElement h (Nat.cast 0)).val
    rw [eval_zeroElement, eval_scalarElement, ← Lean.Grind.Semiring.ofNat_eq_natCast, f.map_zero]
  have fold : ∀ (pairs : List (t.Element × t.Element)) (s : t.Element),
      pairs.foldl (fun sum p => t.addElement sum (t.multiply h p.1 p.2)) s =
        s + LinearReduction.sum (pairs.map fun p => p.1 * p.2) := by
    intro pairs
    induction pairs with
    | nil => intro s; simp only [List.foldl_nil, List.map_nil, LinearReduction.sum]; grind
    | cons p pairs ih =>
      intro s
      rw [List.foldl_cons, ih, List.map_cons, LinearReduction.sum]
      change (s + p.1 * p.2) + _ = _
      grind
  rw [fold, zero]
  grind

section Groups

variable {S : Type u} [Lean.Grind.CommRing S]
open LinearReduction (sum signed)

/-- The products may be added term by term instead of column by column. -/
theorem sum_columns_terms {A B : Type u} (columns : List A) (terms : List B) (v : A → B → S) :
    sum (columns.map fun c => sum (terms.map fun t => v c t)) =
      sum (terms.map fun t => sum (columns.map fun c => v c t)) := by
  have zero : ∀ ts : List B, sum (ts.map fun _ => (0 : S)) = 0 := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t ts ih => simp only [List.map_cons, sum, ih]; grind
  have add : ∀ (ts : List B) (f g : B → S), sum (ts.map fun t => f t + g t) = sum (ts.map f) + sum (ts.map g) := by
    intro ts f g
    induction ts with
    | nil => simp only [List.map_nil, sum]; grind
    | cons t ts ih => simp only [List.map_cons, sum, ih]; grind
  induction columns with
  | nil => simp only [List.map_nil, sum]; exact (zero terms).symm
  | cons c columns ih => simp only [List.map_cons, sum, ih, add]

theorem sum_signed (negative : Bool) (xs : List S) :
    sum (xs.map (signed negative)) = signed negative (sum xs) := by
  induction xs with
  | nil => cases negative <;> simp only [List.map_nil, sum, signed, ite_true, ite_false, Bool.false_eq_true]; grind
  | cons x xs ih =>
    simp only [List.map_cons, sum, ih]
    cases negative <;> simp only [signed, ite_true, ite_false, Bool.false_eq_true]
    grind

/-- The order of the products does not matter, so terms with one sign and one pair of levels may share a sum. -/
theorem sum_perm {xs ys : List S} (same : xs.Perm ys) : sum xs = sum ys := by
  induction same with
  | nil => rfl
  | cons x _ ih => simp only [sum, ih]
  | swap x y l => simp only [sum]; grind
  | trans _ _ first second => exact first.trans second

end Groups

/-! ## Operands of two levels -/

section Mixed

variable {p t : Tower R}

def toElement (p : Tower R) (xs : List R) : p.Element :=
  if h : xs.length = p.width then ⟨xs, h⟩ else p.zeroElement

theorem toElement_val {p : Tower R} {xs : List R} (h : xs.length = p.width) : (toElement p xs).val = xs := by
  simp only [toElement, h, dite_true]

def blockAt (p : Tower R) (xs : List R) (i : Nat) : p.Element :=
  toElement p ((xs.drop (i * p.width)).take p.width)

private theorem blocks_eq_range (count : Nat) (xs : List R) (h : xs.length = count * p.width) :
    blocks p.width count xs = (List.range count).map fun i => (blockAt p xs i).val := by
  induction count generalizing xs with
  | zero => rfl
  | succ count ih =>
    have enough : p.width ≤ xs.length := by rw [h, Nat.succ_mul]; omega
    rw [blocks, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · rw [blockAt, Nat.zero_mul, List.drop_zero, toElement_val (by rw [List.length_take]; omega)]
    · rw [ih (xs.drop p.width) (by rw [List.length_drop, h, Nat.succ_mul]; omega)]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_def, blockAt, List.drop_drop]
      rw [show p.width + i * p.width = (i + 1) * p.width by rw [Nat.succ_mul, Nat.add_comm]]

/-- The implementation sums a lower-level operand against each block of the wider one. -/
def blockSum (q : RingMap W R) (lift : R → W) (hp : p.Valid) (count : Nat)
    (pairs : List (p.Element × t.Element)) : List R :=
  ((List.range count).map fun i =>
    (p.deferredSum q lift hp (pairs.map fun pair => (pair.1, blockAt p pair.2.val i))).val).flatten

omit [Lean.Grind.CommRing R] in
private theorem flatten_zip {A : Type} (g : R → R → R) (w : Nat) (f k : A → List R) (is : List A)
    (hf : ∀ i, (f i).length = w) (hk : ∀ i, (k i).length = w) :
    (is.map fun i => List.zipWith g (f i) (k i)).flatten =
      List.zipWith g (is.map f).flatten (is.map k).flatten := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, List.flatten_cons, ih]
    rw [List.zipWith_append (by rw [hf, hk])]

private theorem separateSum_concat (p : Tower R) (hp : p.Valid) (pairs : List (p.Element × p.Element))
    (last : p.Element × p.Element) :
    p.separateSum hp (pairs ++ [last]) = p.addElement (p.separateSum hp pairs) (p.multiply hp last.1 last.2) := by
  simp [separateSum, List.foldl_append]

def pad (hpt : p.IsPrefix t) (ht : t.Valid) (a : p.Element) : t.Element :=
  ⟨a.val ++ List.replicate (t.width - p.width) 0, by
    have le := hpt.width_le ht
    simp only [List.length_append, List.length_replicate, a.property]; omega⟩

/-- **Sums with one lower-level operand are equal to the sums of the padded operands.** -/
theorem blockSum_eq_sum (q : RingMap W R) (lift : R → W) (hl : ∀ r, q.toFun (lift r) = r)
    (hpt : p.IsPrefix t) (hp : p.Valid) (ht : t.Valid) (count : Nat) (hc : t.width = count * p.width)
    (pairs : List (p.Element × t.Element)) :
    letI := t.elementRing ht
    blockSum q lift hp count pairs =
      (LinearReduction.sum (pairs.map fun pair => pad hpt ht pair.1 * pair.2)).val := by
  letI := t.elementRing ht
  have separate : blockSum q lift hp count pairs = (t.separateSum ht (pairs.map fun pair =>
      (pad hpt ht pair.1, pair.2))).val := by
    unfold blockSum
    simp only [deferredSum_eq_separateSum q lift hl p hp]
    -- Add the pairs one by one from the front of the reversed list.
    rw [← List.reverse_reverse pairs]
    induction pairs.reverse with
    | nil =>
      simp only [List.reverse_nil, List.map_nil, separateSum, List.foldl_nil, zeroElement, hc]
      clear hc
      induction count with
      | zero => simp
      | succ count ih =>
        rw [List.range_succ, List.map_append, List.flatten_append, ih, Nat.succ_mul]
        simp [List.replicate_append_replicate]
    | cons pair rest ih =>
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, separateSum_concat]
      have rows := flatten_zip (· + ·) p.width
        (fun i => (p.separateSum hp (rest.reverse.map fun pair => (pair.1, blockAt p pair.2.val i))).val)
        (fun i => (p.multiply hp pair.1 (blockAt p pair.2.val i)).val) (List.range count)
        (fun i => (p.separateSum hp (rest.reverse.map fun pair => (pair.1, blockAt p pair.2.val i))).property)
        (fun i => (p.multiply hp pair.1 (blockAt p pair.2.val i)).property)
      have product : ((List.range count).map fun i => (p.multiply hp pair.1 (blockAt p pair.2.val i)).val).flatten =
          (t.multiply ht (pad hpt ht pair.1) pair.2).val := by
        obtain ⟨other, ho, correct⟩ := mixedProduct_correct hpt hp ht pair.1 pair.2
          (fun xs => (p.multiply hp pair.1 (toElement p xs)).val)
          (fun y => by rw [show toElement p y.val = y from Subtype.ext (toElement_val y.property)])
        have equal : other = count :=
          Nat.eq_of_mul_eq_mul_right (width_pos hp) (ho.symm.trans hc)
        subst equal
        have unique := (correctProduct_iff_eq_multiply t ht (pad hpt ht pair.1) pair.2 _).mp correct
        rw [← unique, mapBlocks, blocks_eq_range other pair.2.val (pair.2.property.trans hc), List.map_map]
        congr 1
        apply List.map_congr_left
        intro i _
        simp only [Function.comp_def]
        rw [show toElement p (blockAt p pair.2.val i).val = blockAt p pair.2.val i from
          Subtype.ext (toElement_val (blockAt p pair.2.val i).property)]
      change (List.map (fun i => List.zipWith (· + ·) _ _) (List.range count)).flatten = _
      rw [rows, ih, product]
      rfl
  rw [separate, ← deferredSum_eq_separateSum q lift hl t ht, deferredSum_eq_sum q lift hl t ht, List.map_map]
  rfl

end Mixed

/-! ## The sums cannot overflow -/

/-- A sum receives at most one product for each cell, term and lower coefficient of a plan. These are fewer than
`2^64`, so by `sum_fits` the sum of products of `w`-bit residues stays below `2^(2w + 64)`. -/
theorem products_in_a_sum (cells terms degree : Nat) (h₁ : cells ≤ 65535) (h₂ : terms ≤ 16) (h₃ : degree ≤ 256) :
    cells * terms * degree ≤ 2 ^ 64 :=
  calc
    _ ≤ 65535 * 16 * 256 := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃
    _ ≤ 2 ^ 64 := by decide

/-- One limb holds 64-bit residues, and its sum has 192 bits. Larger backends of `L` limbs use `2 L + 1` limbs. -/
theorem limb_sum_fits (limbs : Nat) (pairs : List (Nat × Nat)) (count : pairs.length ≤ 65535 * 16 * 256)
    (small : ∀ p ∈ pairs, p.1 < 2 ^ (64 * limbs) ∧ p.2 < 2 ^ (64 * limbs)) :
    (pairs.map fun p => p.1 * p.2).sum < 2 ^ (64 * (2 * limbs + 1)) := by
  have fits := sum_fits (64 * limbs) pairs (Nat.le_trans count (by decide)) small
  rwa [show 64 * (2 * limbs + 1) = 2 * (64 * limbs) + 64 by omega]

#print axioms elementRing
#print axioms reduce_correct
#print axioms deferredSum_eq_sum
#print axioms sum_columns_terms
#print axioms sum_perm
#print axioms blockSum_eq_sum
#print axioms limb_sum_fits

end TowerSpec.Tower
