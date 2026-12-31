import KernelCells

/-!
`Word::recognize`, `Word::apply` and `Word::sum`, as extracted from `src/word.rs`, do not panic and return the coefficients
of the generic tower.
-/

namespace FieldTowerVerification.Kernel

open Aeneas Aeneas.Std Aeneas.Std.WP
open WordKernel (word wrappingSub)

/-- `Shape::sum_ordered`. -/
theorem sum_ordered_spec {K1 K2 : Usize} {s : FieldTower.word.Shape K1 K2} (hm : IsModulus s.modulus)
    (hk : 2 ≤ K1.val ∧ K1.val ≤ 4) (hk2 : 1 ≤ K2.val) {count : Usize} {short wide : FieldTower.reduce.Operand U64} {out : Slice U64}
    (order : short.level.val ≤ wide.level.val) (fits : (shape s).Fits wide.level.val)
    (ds : short.degree.val = (shape s).degree short.level.val) (dw : wide.degree.val = (shape s).degree wide.level.val)
    (hs : Holds short count.val) (hw : Holds wide count.val) (size : out.val.length = wide.degree.val) :
    s.sum_ordered count short wide out ⦃ r =>
      nats r.val = (shape s).sum s.modulus.p.val short.level.val wide.level.val (cellsOf short wide count.val) ⦄ := by
  have hk' : 1 ≤ K1.val ∧ K1.val ≤ 4 := by omega
  have k : (shape s).k = K1.val := rfl
  have m : (shape s).m = K2.val := rfl
  unfold KernelTower.Shape.Fits at fits
  rw [k, m] at fits
  unfold FieldTower.word.Shape.sum_ordered
  split
  · next zero =>
    have zero' : short.level.val = 0 := by rw [zero]; rfl
    have one : short.degree.val = 1 := by rw [ds, zero']; rfl
    have model (D : Usize) (h : wide.degree.val = D.val) : s.scaled_sums D count short wide out ⦃ r =>
        nats r.val = (shape s).sum s.modulus.p.val short.level.val wide.level.val (cellsOf short wide count.val) ⦄ := by
      refine spec_mono (scaled_sums_spec hm hs hw (by omega) h (by omega)) fun r hr => ?_
      rw [hr, KernelTower.Shape.sum, ite_eq_left zero', ← dw, h]
    have degrees : wide.degree.val = 1 ∨ wide.degree.val = 2 ∨ wide.degree.val = 3 ∨ wide.degree.val = 4 ∨ wide.degree.val = 6 := by
      have : wide.level.val = 0 ∨ wide.level.val = 1 ∨ wide.level.val = 2 := by omega
      rcases this with h | h | h
      · rw [dw, h]; exact .inl rfl
      · rw [dw, h]; change K1.val = 1 ∨ K1.val = 2 ∨ K1.val = 3 ∨ K1.val = 4 ∨ K1.val = 6; omega
      · rw [dw, h]
        change K2.val * K1.val = 1 ∨ K2.val * K1.val = 2 ∨ K2.val * K1.val = 3 ∨ K2.val * K1.val = 4 ∨ K2.val * K1.val = 6
        have : (K1.val = 2 ∧ K2.val = 2) ∨ (K1.val = 3 ∧ K2.val = 2) ∨ (K1.val = 2 ∧ K2.val = 3) := by omega
        rcases this with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h, h']
    split
    · next h => exact model 1#usize h
    · next h => exact model 2#usize h
    · next h => exact model 3#usize h
    · next h => exact model 4#usize h
    · next h1 h2 h3 h4 => exact model 6#usize (by simp only [imp_false] at h1 h2 h3 h4; change _ = 6; omega)
  · next positive =>
    have positive : short.level.val ≠ 0 := fun h => positive (UScalar.eq_of_val_eq h)
    have parts (level : Nat) (h : 1 ≤ level) : (shape s).degree level = (shape s).parts level * K1.val := by
      match level, h with
      | 1, _ => simp [KernelTower.Shape.degree, KernelTower.Shape.parts, k]
      | level + 2, _ => simp [KernelTower.Shape.degree, KernelTower.Shape.parts, k]
    rw [parts _ (by omega)] at ds dw
    have model (A B POWERS : Usize) (ha : A.val = (shape s).parts short.level.val) (hb : B.val = (shape s).parts wide.level.val)
        (powers : POWERS.val = A.val + B.val - 1) (some_a : 0 < A.val) (some_b : 0 < B.val)
        (least : (shape s).parts wide.level.val = min POWERS.val K2.val) :
        s.cell_sums A B POWERS count short wide out ⦃ r => nats r.val =
          (shape s).sum s.modulus.p.val short.level.val wide.level.val (cellsOf short wide count.val) ⦄ := by
      refine spec_mono (cell_sums_spec hm hk' some_a some_b powers hs hw (by rw [ha]; omega) (by rw [hb]; omega)
        (by rw [size, dw, least])) fun r hr => ?_
      rw [hr, KernelTower.Shape.sum, ite_eq_right positive, ha, hb]
      rfl
    split
    · next eq =>
      have wide_one : wide.level.val = 1 := by rw [eq]; rfl
      have one : short.level.val = 1 := by omega
      refine model 1#usize 1#usize 1#usize ?_ ?_ rfl (by decide) (by decide) ?_ <;>
        simp [KernelTower.Shape.parts, one, wide_one]
      omega
    · next ne =>
      have two : wide.level.val = 2 := by
        have : wide.level.val ≠ 1 := fun h => ne (UScalar.eq_of_val_eq h)
        omega
      have whole : (shape s).parts wide.level.val = K2.val := by simp [KernelTower.Shape.parts, two, m]
      split
      · next eq =>
        have one : short.level.val = 1 := by rw [eq]; rfl
        exact model 1#usize K2 K2 (by simp [KernelTower.Shape.parts, one]) whole.symm (by simp) (by decide) hk2
          (by rw [whole]; omega)
      · next ne =>
        have : short.level.val ≠ 1 := fun h => ne (UScalar.eq_of_val_eq h)
        have two' : short.level.val = 2 := by omega
        have whole' : (shape s).parts short.level.val = K2.val := by simp [KernelTower.Shape.parts, two', m]
        split
        · next eq =>
          subst eq
          exact model 3#usize 3#usize 5#usize whole'.symm whole.symm rfl (by decide) (by decide) (by rw [whole]; rfl)
        · next ne =>
          have : K2.val ≠ 3 := fun h => ne (UScalar.eq_of_val_eq h)
          have two'' : K2.val = 2 := by omega
          exact model 2#usize 2#usize 3#usize (by rw [whole', two'']; rfl) (by rw [whole, two'']; rfl) rfl (by decide)
            (by decide) (by rw [whole, two'']; rfl)

/-! ## The entry points -/

/-- The shape and the modulus of a kernel. -/
def shapeOf : FieldTower.word.Word → KernelTower.Shape
  | .Two s => shape s
  | .Three s => shape s
  | .Four s => shape s
  | .TwoTwo s => shape s
  | .ThreeTwo s => shape s
  | .TwoThree s => shape s

def modulusOf : FieldTower.word.Word → FieldTower.word.Modulus
  | .Two s => s.modulus
  | .Three s => s.modulus
  | .Four s => s.modulus
  | .TwoTwo s => s.modulus
  | .ThreeTwo s => s.modulus
  | .TwoThree s => s.modulus

/-- What `recognize` guarantees. -/
structure Ready (w : FieldTower.word.Word) (p : Nat) : Prop where
  modulus : IsModulus (modulusOf w)
  same : (modulusOf w).p.val = p
  valid : (shapeOf w).Valid p

/-- Canonical elements of one level in the first `count` cells. -/
structure Elements (s : KernelTower.Shape) (p : Nat) (x : FieldTower.reduce.Operand U64) (count : Nat) : Prop where
  degree : x.degree.val = s.degree x.level.val
  holds : Holds x count
  canonical : ∀ i < count, ∀ c ∈ cellOf x i, c < p

theorem Elements.cell {s : KernelTower.Shape} {p : Nat} {x : FieldTower.reduce.Operand U64} {count : Nat} (h : Elements s p x count)
    {i : Nat} (hi : i < count) : KernelTower.Canonical p (s.degree x.level.val) (cellOf x i) := by
  refine ⟨?_, h.canonical i hi⟩
  have := h.holds i hi
  rw [cellOf, nats_length, List.length_take, List.length_drop, ← h.degree]
  omega

section Entry

variable {p : Nat} [NeZero p] {w : FieldTower.word.Word} {count : Usize} {x y : FieldTower.reduce.Operand U64} {out : Slice U64}

theorem product_length {s : KernelTower.Shape} (valid : s.Valid p) (small : p < 2 ^ 31) {lx ly : Nat} (fits : s.Fits (max lx ly))
    {a b : List Nat} (ha : KernelTower.Canonical p (s.degree lx) a) (hb : KernelTower.Canonical p (s.degree ly) b) :
    (s.product p lx ly a b).length = s.degree (max lx ly) := by
  have := ((s.tower p (max lx ly)).multiply (KernelTower.tower_valid valid fits) (s.lift valid _ a) (s.lift valid _ b)).property
  rw [KernelTower.product_eq valid small fits ha hb, List.length_map, this, KernelTower.tower_width valid]

theorem shape_mul_spec {K1 K2 : Usize} {s : FieldTower.word.Shape K1 K2} (hm : IsModulus s.modulus) (same : s.modulus.p.val = p)
    (valid : (shape s).Valid p) (fits : (shape s).Fits (max x.level.val y.level.val)) (hx : Elements (shape s) p x count.val)
    (hy : Elements (shape s) p y count.val) (size : out.val.length = count.val * (shape s).degree (max x.level.val y.level.val)) :
    s.mul count x y out ⦃ r => nats r.val = ((List.range count.val).map fun i =>
      (shape s).product p x.level.val y.level.val (cellOf x i) (cellOf y i)).flatten ⦄ := by
  have hk : 1 ≤ K1.val ∧ K1.val ≤ 4 := by have := valid.k; simp only [shape] at this; omega
  have small : p < 2 ^ 31 := same ▸ hm.small
  have lengths : ∀ i < count.val, _ := fun i hi => product_length valid small fits (hx.cell hi) (hy.cell hi)
  have positive (level : Nat) : 0 < (shape s).degree level := by
    match level with
    | 0 => exact Nat.one_pos
    | 1 => exact hk.1
    | level + 2 => exact Nat.mul_pos valid.m hk.1
  unfold FieldTower.word.Shape.mul
  unfold KernelTower.Shape.product at lengths ⊢
  split
  · next le =>
    have le : x.level.val ≤ y.level.val := le
    rw [Nat.max_eq_right le] at size fits lengths
    simp only [le, ite_true] at lengths ⊢
    rw [← hy.degree] at size lengths
    have := mul_ordered_spec hm hk valid.m le fits hx.degree hy.degree hx.holds hy.holds size (hy.degree ▸ positive _)
      (by rw [same]; exact lengths)
    rwa [same] at this
  · next gt =>
    have gt : ¬x.level.val ≤ y.level.val := gt
    have le : y.level.val ≤ x.level.val := by omega
    rw [Nat.max_eq_left le] at size fits lengths
    simp only [gt, ite_false] at lengths ⊢
    rw [← hx.degree] at size lengths
    have := mul_ordered_spec hm hk valid.m le fits hy.degree hx.degree hy.holds hx.holds size (hx.degree ▸ positive _)
      (by rw [same]; exact lengths)
    rwa [same] at this

omit [NeZero p] in
theorem shape_sum_spec {K1 K2 : Usize} {s : FieldTower.word.Shape K1 K2} (hm : IsModulus s.modulus) (same : s.modulus.p.val = p)
    (valid : (shape s).Valid p) (fits : (shape s).Fits (max x.level.val y.level.val)) (hx : Elements (shape s) p x count.val)
    (hy : Elements (shape s) p y count.val) (size : out.val.length = (shape s).degree (max x.level.val y.level.val)) :
    s.sum count x y out ⦃ r => nats r.val =
      (shape s).productSum p x.level.val y.level.val (cellsOf x y count.val) ⦄ := by
  have hk : 2 ≤ K1.val ∧ K1.val ≤ 4 := by have := valid.k; simp only [shape] at this; omega
  unfold FieldTower.word.Shape.sum KernelTower.Shape.productSum
  split
  · next le =>
    have le : x.level.val ≤ y.level.val := le
    rw [Nat.max_eq_right le] at size fits
    simp only [le, ite_true]
    have := sum_ordered_spec hm hk valid.m le fits hx.degree hy.degree hx.holds hy.holds (by rw [size, hy.degree])
    rwa [same] at this
  · next gt =>
    have gt : ¬x.level.val ≤ y.level.val := gt
    have le : y.level.val ≤ x.level.val := by omega
    rw [Nat.max_eq_left le] at size fits
    simp only [gt, ite_false]
    have := sum_ordered_spec hm hk valid.m le fits hy.degree hx.degree hy.holds hx.holds (by rw [size, hx.degree])
    have swapped : (cellsOf x y count.val).map Prod.swap = cellsOf y x count.val := by simp [cellsOf, Function.comp_def]
    rwa [same, ← swapped] at this

theorem apply_mul_spec (ready : Ready w p) (fits : (shapeOf w).Fits (max x.level.val y.level.val))
    (hx : Elements (shapeOf w) p x count.val) (hy : Elements (shapeOf w) p y count.val)
    (size : out.val.length = count.val * (shapeOf w).degree (max x.level.val y.level.val)) :
    w.apply .Mul count x y out ⦃ r => nats r.val = ((List.range count.val).map fun i =>
      (shapeOf w).product p x.level.val y.level.val (cellOf x i) (cellOf y i)).flatten ⦄ := by
  obtain ⟨hm, same, valid⟩ := ready
  cases w <;> exact shape_mul_spec hm same valid fits hx hy size

omit [NeZero p] in
theorem apply_add_spec (ready : Ready w p) (hx : Elements (shapeOf w) p x count.val) (hy : Elements (shapeOf w) p y count.val)
    (size : out.val.length = count.val * max x.degree.val y.degree.val) :
    w.apply .Add count x y out ⦃ r => nats r.val = ((List.range count.val).map fun i =>
      (shapeOf w).addSub (KernelTower.madd p) x.level.val y.level.val (cellOf x i) (cellOf y i)).flatten ⦄ := by
  obtain ⟨hm, same, valid⟩ := ready
  have positive : 0 < x.degree.val := by
    have hk : 1 ≤ (shapeOf w).k := by have := valid.k; omega
    rw [hx.degree]
    match x.level.val with
    | 0 => exact Nat.one_pos
    | 1 => exact hk
    | level + 2 => exact Nat.mul_pos valid.m hk
  have := add_cells_spec (modulusOf w) hx.holds hy.holds positive size
  rw [same, hx.degree, hy.degree] at this
  cases w <;> exact this

omit [NeZero p] in
theorem apply_sub_spec (ready : Ready w p) (hx : Elements (shapeOf w) p x count.val) (hy : Elements (shapeOf w) p y count.val)
    (size : out.val.length = count.val * max x.degree.val y.degree.val) :
    w.apply .Sub count x y out ⦃ r => nats r.val = ((List.range count.val).map fun i =>
      (shapeOf w).addSub (KernelTower.msub p) x.level.val y.level.val (cellOf x i) (cellOf y i)).flatten ⦄ := by
  obtain ⟨hm, same, valid⟩ := ready
  have positive : 0 < x.degree.val := by
    have hk : 1 ≤ (shapeOf w).k := by have := valid.k; omega
    rw [hx.degree]
    match x.level.val with
    | 0 => exact Nat.one_pos
    | 1 => exact hk
    | level + 2 => exact Nat.mul_pos valid.m hk
  have := sub_cells_spec (modulusOf w) hx.holds hy.holds positive size
  rw [same, hx.degree, hy.degree] at this
  cases w <;> exact this

omit [NeZero p] in
theorem word_sum_spec (ready : Ready w p) (fits : (shapeOf w).Fits (max x.level.val y.level.val))
    (hx : Elements (shapeOf w) p x count.val) (hy : Elements (shapeOf w) p y count.val)
    (size : out.val.length = (shapeOf w).degree (max x.level.val y.level.val)) :
    w.sum count x y out ⦃ r => nats r.val = (shapeOf w).productSum p x.level.val y.level.val (cellsOf x y count.val) ⦄ := by
  obtain ⟨hm, same, valid⟩ := ready
  cases w <;> exact shape_sum_spec hm same valid fits hx hy size

end Entry

/-! ## Selection -/

/-- The levels of the Rust code as lists of natural numbers. -/
def natLevels (levels : List (Usize × alloc.vec.Vec (Usize × alloc.vec.Vec U64))) : List KernelTower.Level :=
  levels.map fun level => (level.1.val, level.2.val.map fun term => (term.1.val, nats term.2.val))

theorem is_constant_spec (terms : alloc.vec.Vec (Usize × alloc.vec.Vec U64)) :
    FieldTower.word.is_constant terms ⦃ b =>
      b = KernelTower.isConstant (terms.val.map fun term => (term.1.val, nats term.2.val)) ⦄ := by
  unfold FieldTower.word.is_constant
  simp only [alloc.vec.Vec.is_empty, bind_ok, alloc.vec.Vec.index_slice_index]
  match h : terms.val with
  | [] => simp [h, KernelTower.isConstant]
  | [(power, value)] =>
    have one : (terms.len = 1#usize) := by apply UScalar.eq_of_val_eq; simp [h]
    rw [ite_eq_right (by simp [h]), ite_eq_left one]
    apply spec_bind (alloc.vec.Vec.index_usize_spec terms 0#usize (by simp [h]))
    rintro ⟨power', value'⟩ eq
    have eq : (power', value') = (power, value) := by rw [eq]; simp [h]
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    refine (spec_ok _).mpr ?_
    simp only [List.map_cons, List.map_nil, KernelTower.isConstant]
    by_cases zero : power' = 0#usize
    · simp [zero]
    · have : power'.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
      simp [zero, this]
  | a :: b :: rest =>
    have : ¬(terms.len = 1#usize) := by intro eq; have := congrArg UScalar.val eq; simp [h] at this
    rw [ite_eq_right (by simp [h]), ite_eq_right this, spec_ok]
    rfl

theorem constant_spec (D : Usize) (terms : alloc.vec.Vec (Usize × alloc.vec.Vec U64))
    (canonical : ∀ term ∈ terms.val, term.2.val.length = D.val) :
    FieldTower.word.constant D terms ⦃ r =>
      nats r.val = KernelTower.constant D.val (terms.val.map fun term => (term.1.val, nats term.2.val)) ⦄ := by
  unfold FieldTower.word.constant
  simp only [alloc.vec.Vec.is_empty, bind_ok, alloc.vec.Vec.index_slice_index, lift, Array.to_slice_mut]
  match h : terms.val with
  | [] =>
    rw [ite_eq_left (by simp [h]), spec_ok]
    exact repeat_nats D 0#u64
  | (power, value) :: rest =>
    rw [ite_eq_right (by simp [h])]
    apply spec_bind (alloc.vec.Vec.index_usize_spec terms 0#usize (by simp [h]))
    rintro ⟨power', value'⟩ eq
    have eq : (power', value') = (power, value) := by rw [eq]; simp [h]
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    have length := canonical (power', value') (by rw [h]; simp)
    simp only at length
    apply spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by
      simp only [Array.length_to_slice, alloc.vec.Vec.deref, Slice.length]; simpa using length.symm))
    rintro s2 rfl
    rw [spec_ok, Array.from_slice_val _ _ (by simpa [alloc.vec.Vec.deref] using length)]
    simp [KernelTower.constant, alloc.vec.Vec.deref]

theorem new_spec {K1 : Usize} (K2 : Usize) (hk : 1 ≤ K1.val) (m : FieldTower.word.Modulus) (first : Std.Array U64 1#usize)
    (r2 : Std.Array U64 K1) :
    FieldTower.word.Shape.new K2 m first r2 ⦃ s => s.modulus = m ∧
      shape s = KernelTower.Shape.new K1.val K2.val (nats first.val) (nats r2.val) ⦄ := by
  have hr := r2.property
  have hf := first.property
  unfold FieldTower.word.Shape.new
  apply spec_bind (Pₘ := fun plain => plain = ((nats r2.val).drop 1).all (· == 0))
  · refine range_spec (f := fun iter plain => FieldTower.word.Shape.new_loop iter r2 plain)
      (done := Result.ok) (fun iter s => by rw [FieldTower.word.Shape.new_loop]; rfl)
      (fun j plain => 1 ≤ j ∧ plain = (((nats r2.val).take j).drop 1).all (· == 0)) K1 ?_ ?_ _ 1#usize true rfl (by simpa using hk) ?_
    · intro plain inv
      rw [spec_ok, inv.2, List.take_of_length_le (l := nats r2.val) (by rw [nats_length]; omega)]
    · intro j rest plain hj inv next
      step as ⟨i, hi⟩
      apply next
      refine ⟨by omega, ?_⟩
      have hj' : j.val < (nats r2.val).length := by rw [nats_length]; omega
      rw [← List.take_append_getElem hj', List.drop_append_of_le_length (by rw [List.length_take]; omega), List.all_append, ← inv.2]
      simp only [List.all_cons, List.all_nil, Bool.and_true, nats_get, hi]
      congr 1
      by_cases zero : r2.val[j.val] = 0#u64
      · simp [zero]
      · have : r2.val[j.val].val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
        simp [zero, this]
    · simp
  · intro plain h
    step as ⟨i, hi⟩
    simp only [shape, KernelTower.Shape.new, h, hi, nats_index]

/-- `Word::recognize` finds the kernels that `KernelTower.recognize` finds, with the constants of the modulus. -/
theorem recognize_spec {p : U64} {levels : Slice (Usize × alloc.vec.Vec (Usize × alloc.vec.Vec U64))}
    (canonical : KernelTower.CanonicalLevels p.val 1 (natLevels levels.val)) :
    FieldTower.word.Word.recognize p levels ⦃ found =>
      found.map shapeOf = KernelTower.recognize p.val (natLevels levels.val) ∧
        ∀ w, found = some w → IsModulus (modulusOf w) ∧ (modulusOf w).p = p ⦄ := by
  have rejected (h : p.val ≤ 2 ^ 24 ∨ 2 ^ 31 ≤ p.val) : (none : Option FieldTower.word.Word).map shapeOf =
      KernelTower.recognize p.val (natLevels levels.val) ∧
        ∀ w, (none : Option FieldTower.word.Word) = some w → IsModulus (modulusOf w) ∧ (modulusOf w).p = p := by
    refine ⟨?_, fun w h => nomatch h⟩
    unfold KernelTower.recognize; rw [ite_eq_left h]; rfl
  unfold FieldTower.word.Word.recognize
  step as ⟨i, hi, _⟩
  have low : i.val = 2 ^ 24 := by rw [hi]; simp [U64.size_eq]
  split
  · next le =>
    have le : p.val ≤ i.val := le
    exact (spec_ok _).mpr (rejected (by omega))
  next gt =>
  have gt : ¬p.val ≤ i.val := gt
  step as ⟨i1, hi1, _⟩
  have high : i1.val = 2 ^ 31 := by rw [hi1]; simp [U64.size_eq]
  split
  · next ge =>
    have ge : i1.val ≤ p.val := ge
    exact (spec_ok _).mpr (rejected (by omega))
  next lt =>
  have lt : ¬i1.val ≤ p.val := lt
  have range : ¬(p.val ≤ 2 ^ 24 ∨ 2 ^ 31 ≤ p.val) := by omega
  step as ⟨i2, hi2, _⟩
  have two : i2.val = word := by rw [hi2]; simp [U128.size_eq, word]
  simp only [lift, bind_ok]
  apply spec_bind (U128.div_spec i2 (by rw [wide_val]; omega)); intro i4 hi4
  apply spec_bind (U128.rem_spec i2 (by rw [wide_val]; omega)); intro i7 hi7
  have hm : IsModulus ⟨p, UScalar.cast .U64 i4, UScalar.cast .U64 i7⟩ := by
    refine ⟨by simp only; omega, by simp only; omega, ?_, ?_⟩
    · simp only [narrow_val, hi4, wide_val, two]
      exact Nat.mod_eq_of_lt (Nat.div_lt_self (by decide) (by omega))
    · simp only [narrow_val, hi7, wide_val, two]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by unfold word; omega))
  generalize UScalar.cast .U64 i4 = inverse at hm ⊢
  generalize UScalar.cast .U64 i7 = rest at hm ⊢
  have found {K1 K2 : Usize} {s : FieldTower.word.Shape K1 K2} {w : FieldTower.word.Word} (h : s.modulus = ⟨p, inverse, rest⟩)
      (at_w : modulusOf w = s.modulus) : ∀ w', some w = some w' → IsModulus (modulusOf w') ∧ (modulusOf w').p = p := by
    intro w' eq
    obtain rfl := Option.some.inj eq
    rw [at_w, h]
    exact ⟨hm, rfl⟩
  refine range_spec (S := Unit) (f := fun iter _ => FieldTower.word.Word.recognize_loop iter levels p inverse rest)
    (fun iter s => by rw [FieldTower.word.Word.recognize_loop]; rfl)
    (fun j _ => ∀ i < j, ∀ level, (natLevels levels.val)[i]? = some level → KernelTower.isConstant level.2 = true)
    _ ?_ ?_ _ 0#usize () rfl (by simp) (by simp)
  · intro _ inv
    have all : (natLevels levels.val).all (fun level => KernelTower.isConstant level.2) = true := by
      rw [List.all_eq_true]
      intro level member
      obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp member
      refine inv i ?_ level (by rw [List.getElem?_eq_getElem hi, eq])
      have := hi; rw [natLevels, List.length_map] at this; simpa using this
    obtain ⟨expected, model⟩ : ∃ expected, expected = KernelTower.recognize p.val (natLevels levels.val) := ⟨_, rfl⟩
    rw [← model]
    unfold KernelTower.recognize at model
    rw [ite_eq_right range, ite_eq_left all] at model
    clear inv all
    simp only [core.slice.Slice.is_empty, bind_ok]
    -- One kernel with the relations of the levels.
    have build {K1 : Usize} (K2 : Usize) (hk : 1 ≤ K1.val) (a : Std.Array U64 1#usize) (b : Std.Array U64 K1)
        (wrap : FieldTower.word.Shape K1 K2 → FieldTower.word.Word) (hw : ∀ s, shapeOf (wrap s) = shape s ∧ modulusOf (wrap s) = s.modulus)
        (h : expected = some (.new K1.val K2.val (nats a.val) (nats b.val))) :
        (do
          let s ← FieldTower.word.Shape.new K2 { p, inverse, word := rest } a b
          Result.ok (some (wrap s))) ⦃ found => found.map shapeOf = expected ∧
            ∀ w, found = some w → IsModulus (modulusOf w) ∧ (modulusOf w).p = p ⦄ := by
      apply spec_bind (new_spec K2 hk _ a b); rintro s ⟨h1, h2⟩
      refine (spec_ok _).mpr ⟨?_, found h1 (hw s).2⟩
      rw [Option.map_some, (hw s).1, h2, h]
    have none_found (h : expected = none) :
        (Result.ok (none : Option FieldTower.word.Word)) ⦃ found => found.map shapeOf = expected ∧
          ∀ w, found = some w → IsModulus (modulusOf w) ∧ (modulusOf w).p = p ⦄ :=
      (spec_ok _).mpr ⟨h.symm, fun w h => nomatch h⟩
    match h : levels.val with
    | [] =>
      rw [ite_eq_left (by simp [h])]
      exact build 1#usize (by decide) _ _ .Two (fun _ => ⟨rfl, rfl⟩) (by rw [model, h, repeat_nats]; rfl)
    | (k1, first) :: others =>
      rw [ite_eq_right (by simp [h])]
      rw [h] at canonical model
      apply spec_bind (Slice.index_usize_spec levels 0#usize (by simp [h]))
      rintro ⟨k1', first'⟩ eq
      have eq : (k1', first') = (k1, first) := by rw [eq]; simp [h]
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      apply spec_bind (constant_spec 1#usize first' fun term member =>
        ((canonical.1 (term.1.val, nats term.2.val) (List.mem_map.mpr ⟨term, member, rfl⟩)).1 ▸ (nats_length _).symm))
      intro a ha
      have one : (1#usize).val = 1 := rfl
      rw [one] at ha
      match others with
      | [] =>
        rw [ite_eq_left (by apply UScalar.eq_of_val_eq; simp [h])]
        simp only [natLevels, List.map_cons, List.map_nil] at model
        split
        · next eq => exact build 1#usize (by decide) _ _ .Two (fun _ => ⟨rfl, rfl⟩) (by rw [model, eq, repeat_nats, ha]; rfl)
        · next eq => exact build 1#usize (by decide) _ _ .Three (fun _ => ⟨rfl, rfl⟩) (by rw [model, eq, repeat_nats, ha]; rfl)
        · next eq => exact build 1#usize (by decide) _ _ .Four (fun _ => ⟨rfl, rfl⟩) (by rw [model, eq, repeat_nats, ha]; rfl)
        · next n2 n3 n4 =>
          refine none_found (model.trans ?_)
          split <;> first
            | rfl
            | (rename_i same; simp only [List.cons.injEq, Prod.mk.injEq, reduceCtorEq, and_false] at same; done)
            | (rename_i same; simp only [List.cons.injEq, Prod.mk.injEq, imp_false] at *; omega)
      | [(k2, second)] =>
        rw [ite_eq_right (by intro eq; have := congrArg UScalar.val eq; simp [h] at this)]
        rw [ite_eq_right (by intro gt; have : 2 < levels.len.val := gt; simp [h] at this)]
        apply spec_bind (Slice.index_usize_spec levels 1#usize (by simp [h]))
        rintro ⟨k2', second'⟩ eq
        have eq : (k2', second') = (k2, second) := by rw [eq]; simp [h]
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        have widths (K1 : Usize) (hk : k1'.val = K1.val) : ∀ term ∈ second'.val, term.2.val.length = K1.val := by
          intro term member
          have := (canonical.2.1 (term.1.val, nats term.2.val) (List.mem_map.mpr ⟨term, member, rfl⟩)).1
          rw [nats_length] at this
          rw [this]; simp only [hk, Nat.mul_one]
        simp only [natLevels, List.map_cons, List.map_nil] at model
        simp only [uncurry_apply_pair]
        split
        · next eq =>
          split
          · next eq' =>
            apply spec_bind (constant_spec 2#usize second' (widths _ eq)); intro b hb
            exact build 2#usize (by decide) _ _ .TwoTwo (fun _ => ⟨rfl, rfl⟩) (by rw [model, eq, eq', ha, hb]; rfl)
          · next eq' =>
            apply spec_bind (constant_spec 2#usize second' (widths _ eq)); intro b hb
            exact build 3#usize (by decide) _ _ .TwoThree (fun _ => ⟨rfl, rfl⟩) (by rw [model, eq, eq', ha, hb]; rfl)
          · next n2 n3 =>
            refine none_found (model.trans ?_)
            split <;> first
              | rfl
              | (rename_i same; simp only [List.cons.injEq, Prod.mk.injEq, reduceCtorEq, and_false] at same; done)
              | (rename_i same; simp only [List.cons.injEq, Prod.mk.injEq, imp_false] at *; omega)
        · next eq =>
          split
          · next eq' =>
            apply spec_bind (constant_spec 3#usize second' (widths _ eq)); intro b hb
            exact build 2#usize (by decide) _ _ .ThreeTwo (fun _ => ⟨rfl, rfl⟩) (by rw [model, eq, eq', ha, hb]; rfl)
          · next n2 =>
            refine none_found (model.trans ?_)
            split <;> first
              | rfl
              | (rename_i same; simp only [List.cons.injEq, Prod.mk.injEq, reduceCtorEq, and_false] at same; done)
              | (rename_i same; simp only [List.cons.injEq, Prod.mk.injEq, imp_false] at *; omega)
        · next n2 n3 =>
          refine none_found (model.trans ?_)
          split <;> first
            | rfl
            | (rename_i same; simp only [List.cons.injEq, Prod.mk.injEq, reduceCtorEq, and_false] at same; done)
            | (rename_i same; simp only [List.cons.injEq, Prod.mk.injEq, imp_false] at *; omega)
      | second :: third :: more =>
        rw [ite_eq_right (by intro eq; have := congrArg UScalar.val eq; simp [h] at this)]
        rw [ite_eq_left (show levels.len > 2#usize by change 2 < levels.len.val; simp [h])]
        refine none_found (model.trans ?_)
        simp only [natLevels, List.map_cons]
        split <;> first
          | rfl
          | (rename_i same; simp only [List.cons.injEq, reduceCtorEq, and_false] at same)
  · intro j more _ hj inv next
    have hj' : j.val < levels.val.length := by simpa using hj
    apply spec_bind (Slice.index_usize_spec levels j (by simpa using hj'))
    rintro ⟨degree, terms⟩ eq
    apply spec_bind (is_constant_spec terms); intro b hb
    have here : (natLevels levels.val)[j.val]? = some (degree.val, terms.val.map fun term => (term.1.val, nats term.2.val)) := by
      rw [natLevels, List.getElem?_map, List.getElem?_eq_getElem hj', ← eq]; rfl
    split
    · next constant =>
      refine next () fun i hi level at_i => ?_
      by_cases last : i = j.val
      · subst last
        rw [here] at at_i
        obtain rfl := Option.some.inj at_i
        rw [← hb]; exact constant
      · exact inv i (by omega) level at_i
    · next other =>
      refine (spec_ok _).mpr ⟨?_, fun w h => nomatch h⟩
      have : ¬(natLevels levels.val).all (fun level => KernelTower.isConstant level.2) = true := by
        rw [List.all_eq_true]
        intro all
        have := all _ (List.mem_of_getElem? here)
        rw [← hb] at this
        exact other this
      unfold KernelTower.recognize; rw [ite_eq_right range, ite_eq_right this]; rfl

/-! ## The Rust code and the generic tower -/

section Correctness

variable {p : U64} [NeZero p.val] {levels : Slice (Usize × alloc.vec.Vec (Usize × alloc.vec.Vec U64))}
  {w : FieldTower.word.Word} {count : Usize} {x y : FieldTower.reduce.Operand U64} {out : Slice U64}

/-- **If `recognize` returns a kernel, the modulus is between `2^24` and `2^31`, and the levels of the kernel are the given
ones.** -/
theorem recognize_correct (canonical : KernelTower.CanonicalLevels p.val 1 (natLevels levels.val)) :
    FieldTower.word.Word.recognize p levels ⦃ found => ∀ w, found = some w → Ready w p.val ∧ 2 ^ 24 < p.val ∧ p.val < 2 ^ 31 ∧
      (shapeOf w).Fits levels.val.length ∧ ∀ level ≤ levels.val.length,
        (shapeOf w).tower p.val level = KernelTower.towerOf p.val ((natLevels levels.val).take level) ⦄ := by
  refine spec_mono (recognize_spec canonical) fun found ⟨model, constants⟩ w eq => ?_
  subst eq
  obtain ⟨hm, same⟩ := constants w rfl
  obtain ⟨low, high, valid, fits, tower⟩ := KernelTower.recognize_correct model.symm canonical
  rw [natLevels, List.length_map] at fits tower
  exact ⟨⟨hm, congrArg UScalar.val same, valid⟩, low, high, fits, tower⟩

/-- **`Word::apply` multiplies as the generic tower does, in every cell.** -/
theorem apply_mul_correct (ready : Ready w p.val) (fits : (shapeOf w).Fits (max x.level.val y.level.val))
    (hx : Elements (shapeOf w) p.val x count.val) (hy : Elements (shapeOf w) p.val y count.val)
    (size : out.val.length = count.val * (shapeOf w).degree (max x.level.val y.level.val)) :
    w.apply .Mul count x y out ⦃ r => nats r.val = ((List.range count.val).map fun i =>
      (((shapeOf w).tower p.val (max x.level.val y.level.val)).multiply (KernelTower.tower_valid ready.valid fits)
        ((shapeOf w).lift ready.valid _ (cellOf x i)) ((shapeOf w).lift ready.valid _ (cellOf y i))).val.map Fin.val).flatten ⦄ := by
  refine spec_mono (apply_mul_spec ready fits hx hy size) fun r hr => ?_
  have small : p.val < 2 ^ 31 := ready.same ▸ ready.modulus.small
  rw [hr]
  congr 1
  apply List.map_congr_left
  intro i member
  have hi := List.mem_range.mp member
  exact KernelTower.product_eq ready.valid small fits (hx.cell hi) (hy.cell hi)

/-- **`Word::sum` returns the sum of the generic products of all cells.** -/
theorem sum_correct (ready : Ready w p.val) (fits : (shapeOf w).Fits (max x.level.val y.level.val))
    (hx : Elements (shapeOf w) p.val x count.val) (hy : Elements (shapeOf w) p.val y count.val) (few : count.val < 2 ^ 32)
    (size : out.val.length = (shapeOf w).degree (max x.level.val y.level.val)) :
    w.sum count x y out ⦃ r => nats r.val = (KernelTower.sumOfProducts (KernelTower.tower_valid ready.valid fits)
      ((List.range count.val).map fun i => ((shapeOf w).lift ready.valid _ (cellOf x i),
        (shapeOf w).lift ready.valid _ (cellOf y i)))).val.map Fin.val ⦄ := by
  refine spec_mono (word_sum_spec ready fits hx hy size) fun r hr => ?_
  have small : p.val < 2 ^ 31 := ready.same ▸ ready.modulus.small
  have := KernelTower.productSum_eq ready.valid small fits (cellsOf x y count.val) (by simpa [cellsOf] using few) (by
    intro c member
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
    exact ⟨hx.cell (List.mem_range.mp hi), hy.cell (List.mem_range.mp hi)⟩)
  rw [hr, this, cellsOf, List.map_map]
  rfl

/-- **`Word::apply` adds and subtracts as the generic tower does, in every cell.** -/
theorem apply_add_correct (ready : Ready w p.val) (hx : Elements (shapeOf w) p.val x count.val)
    (hy : Elements (shapeOf w) p.val y count.val) (size : out.val.length = count.val * max x.degree.val y.degree.val) :
    w.apply .Add count x y out ⦃ r => nats r.val = ((List.range count.val).map fun i =>
      (((shapeOf w).tower p.val (max x.level.val y.level.val)).addElement ((shapeOf w).lift ready.valid _ (cellOf x i))
        ((shapeOf w).lift ready.valid _ (cellOf y i))).val.map Fin.val).flatten ⦄ := by
  refine spec_mono (apply_add_spec ready hx hy size) fun r hr => ?_
  have small : p.val < 2 ^ 31 := ready.same ▸ ready.modulus.small
  rw [hr]
  congr 1
  apply List.map_congr_left
  intro i member
  have hi := List.mem_range.mp member
  exact KernelTower.add_eq ready.valid small (hx.cell hi) (hy.cell hi)

theorem apply_sub_correct (ready : Ready w p.val) (hx : Elements (shapeOf w) p.val x count.val)
    (hy : Elements (shapeOf w) p.val y count.val) (size : out.val.length = count.val * max x.degree.val y.degree.val) :
    w.apply .Sub count x y out ⦃ r => nats r.val = ((List.range count.val).map fun i =>
      (((shapeOf w).tower p.val (max x.level.val y.level.val)).subElement ((shapeOf w).lift ready.valid _ (cellOf x i))
        ((shapeOf w).lift ready.valid _ (cellOf y i))).val.map Fin.val).flatten ⦄ := by
  refine spec_mono (apply_sub_spec ready hx hy size) fun r hr => ?_
  have small : p.val < 2 ^ 31 := ready.same ▸ ready.modulus.small
  rw [hr]
  congr 1
  apply List.map_congr_left
  intro i member
  have hi := List.mem_range.mp member
  exact KernelTower.sub_eq ready.valid small (hx.cell hi) (hy.cell hi)

end Correctness

#print axioms recognize_correct
#print axioms apply_mul_correct
#print axioms sum_correct
#print axioms apply_add_correct
#print axioms apply_sub_correct

end FieldTowerVerification.Kernel
