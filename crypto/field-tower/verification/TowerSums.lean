import TowerUnique

/-!
Products are summed in a wide ring and reduced once. The result has exactly the
coefficients of separate multiplications and additions.
-/

namespace TowerSpec

universe u

section Rows

variable {A B C S : Type u} [Lean.Grind.CommRing S]

/-- Accumulate a row of products into the lowest slots. -/
def addRow (step : B → C → C) : List B → List C → List C
  | [], cs => cs
  | _ :: _, [] => []
  | b :: bs, c :: cs => step b c :: addRow step bs cs

/-- Accumulate the product of coefficients `i` and `j` into slot `i + j`. -/
def addRows (step : A → B → C → C) : List A → List B → List C → List C
  | [], _, cs => cs
  | a :: as, bs, cs =>
    match addRow (step a) bs cs with
    | [] => []
    | c :: rest => c :: addRows step as bs rest

theorem addRow_length (step : B → C → C) (bs : List B) (cs : List C) :
    (addRow step bs cs).length = cs.length := by
  induction bs generalizing cs with
  | nil => rfl
  | cons b bs ih => cases cs <;> simp [addRow, ih]

theorem addRows_length (step : A → B → C → C) (as : List A) (bs : List B) (cs : List C) :
    (addRows step as bs cs).length = cs.length := by
  induction as generalizing cs with
  | nil => rfl
  | cons a as ih =>
    have length := addRow_length (step a) bs cs
    rw [addRows]
    split
    · next empty => rw [empty] at length; exact length
    · next c rest full =>
      rw [full] at length
      simpa [ih] using length

private theorem evalFrom_succ (X : S) (i : Nat) (xs : List S) :
    TowerLaws.evalFrom X (i + 1) xs = X * TowerLaws.evalFrom X i xs := by
  induction xs generalizing i with
  | nil => simp [TowerLaws.evalFrom, Lean.Grind.Semiring.mul_zero]
  | cons x xs ih =>
    simp only [TowerLaws.evalFrom, ih, Lean.Grind.Semiring.pow_succ]
    grind

private theorem addRow_eval (step : B → C → C) (h : B → S) (g : C → S) (c X : S)
    (hs : ∀ b acc, g (step b acc) = g acc + c * h b)
    (bs : List B) (cs : List C) (i : Nat) (fits : bs.length ≤ cs.length) :
    TowerLaws.evalFrom X i ((addRow step bs cs).map g) =
      TowerLaws.evalFrom X i (cs.map g) + c * TowerLaws.evalFrom X i (bs.map h) := by
  induction bs generalizing cs i with
  | nil => simp only [addRow, List.map_nil, TowerLaws.evalFrom]; grind
  | cons b bs ih =>
    cases cs with
    | nil => simp at fits
    | cons acc cs =>
      simp only [addRow, List.map_cons, TowerLaws.evalFrom, hs]
      rw [ih cs (i + 1) (by simpa using fits)]
      grind

theorem addRows_eval (step : A → B → C → C) (f : A → S) (h : B → S) (g : C → S) (X : S)
    (hs : ∀ a b acc, g (step a b acc) = g acc + f a * h b)
    (as : List A) (bs : List B) (cs : List C) (i : Nat)
    (nonempty : 0 < bs.length) (fits : as.length + bs.length ≤ cs.length + 1) :
    TowerLaws.evalFrom X i ((addRows step as bs cs).map g) =
      TowerLaws.evalFrom X i (cs.map g) +
        TowerLaws.evalFrom X 0 (as.map f) * TowerLaws.evalFrom X i (bs.map h) := by
  induction as generalizing cs i with
  | nil => simp only [addRows, List.map_nil, TowerLaws.evalFrom]; grind
  | cons a as ih =>
    simp only [List.length_cons] at fits
    have length := addRow_length (step a) bs cs
    have row := addRow_eval (step a) h g (f a) X (hs a) bs cs i (by omega)
    rw [addRows]
    split
    · next empty =>
      rw [empty] at length
      simp only [List.length_nil] at length
      omega
    · next c rest full =>
      rw [full] at length row
      simp only [List.length_cons] at length
      simp only [List.map_cons, TowerLaws.evalFrom] at row ⊢
      rw [ih rest (i + 1) (by omega), evalFrom_succ X i (bs.map h), evalFrom_succ X 0 (as.map f)]
      rw [Lean.Grind.Semiring.pow_zero]
      grind

end Rows

namespace Tower

variable {R W S : Type u} [Lean.Grind.CommRing R] [Lean.Grind.CommRing W] [Lean.Grind.CommRing S]

/-- An unreduced product. Each level keeps all `2k - 1` powers, and coefficients are in `W`. -/
def Wide (W : Type u) : Tower R → Type u
  | .base => W
  | .step lower rows => { xs : List (Wide W lower) // xs.length = rows.length + (rows.length - 1) }

def wideZero : (t : Tower R) → t.Wide W
  | .base => (0 : W)
  | .step lower _ => ⟨List.replicate _ (wideZero lower), List.length_replicate⟩

/-- Add a product to an unreduced sum. `lift` gives the canonical representative. -/
def accumulate (lift : R → W) : (t : Tower R) → t.Element → t.Element → t.Wide W → t.Wide W
  | .base, a, b, acc =>
    let sum : W := acc
    sum + lift (a.val.headD 0) * lift (b.val.headD 0)
  | .step lower rows, a, b, acc =>
    ⟨addRows (accumulate lift lower) (splitElement lower rows a) (splitElement lower rows b) acc.val,
      (addRows_length _ _ _ _).trans acc.property⟩

/-- Reduce the coefficients once, then the levels from the lowest to the highest. -/
def collapse (q : RingMap W R) : (t : Tower R) → t.Valid → t.Wide W → t.Element
  | .base, _, w => ⟨[q.toFun w], rfl⟩
  | .step lower rows, h, w =>
    let cs := reduceHigh lower.zeroElement lower.addElement (lower.multiply h.1)
      (packCoeffs lower rows h.2.2.2) (rows.length - 1) (w.val.map (collapse q lower h.1))
    ⟨(cs.map Subtype.val).flatten, by
      rw [flattenCoeffs_length, reduceHigh_length, packCoeffs_length, width]
      · simpa only [packCoeffs_length] using h.2.1
      · simpa only [packCoeffs_length, List.length_map] using w.property⟩

def evalWide (q : RingMap W R) (f : RingMap R S) (x : Nat → S) : (t : Tower R) → t.Wide W → S
  | .base, w => f.toFun (q.toFun w)
  | .step lower _, w => TowerLaws.evalFrom (x lower.depth) 0 (w.val.map (evalWide q f x lower))

private theorem evalFrom_zeros (X : S) (i n : Nat) :
    TowerLaws.evalFrom X i (List.replicate n 0) = 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, TowerLaws.evalFrom, ih]
    grind

theorem evalWide_zero (q : RingMap W R) (f : RingMap R S) (x : Nat → S) (t : Tower R) :
    evalWide q f x t t.wideZero = 0 := by
  induction t with
  | base => simp only [evalWide, wideZero, q.map_zero, f.map_zero]
  | step lower rows ih =>
    simp only [evalWide, wideZero, List.map_replicate, ih]
    exact evalFrom_zeros _ _ _

theorem evalWide_accumulate (q : RingMap W R) (lift : R → W) (hl : ∀ r, q.toFun (lift r) = r)
    (f : RingMap R S) (x : Nat → S) (t : Tower R) (h : t.Valid) (a b : t.Element) (acc : t.Wide W) :
    evalWide q f x t (t.accumulate lift a b acc) =
      evalWide q f x t acc + t.eval f x a.val * t.eval f x b.val := by
  induction t with
  | base =>
    have sum (u : W) (r s : R) : f.toFun (q.toFun (u + lift r * lift s)) =
        f.toFun (q.toFun u) + f.toFun r * f.toFun s := by
      rw [q.map_add, q.map_mul, f.map_add, f.map_mul, hl, hl]
    exact sum acc _ _
  | step lower rows ih =>
    have ha := splitElement_length lower rows a
    have hb := splitElement_length lower rows b
    have hk := h.2.1
    have rowsEval := addRows_eval (accumulate lift lower)
      (fun c => lower.eval f x c.val) (fun c => lower.eval f x c.val) (evalWide q f x lower)
      (x lower.depth) (fun a b acc => ih h.1 a b acc)
      (splitElement lower rows a) (splitElement lower rows b) acc.val 0
      (by omega) (by rw [ha, hb, acc.property]; omega)
    simpa only [evalWide, accumulate, splitElement, map_packCoeffs, eval] using rowsEval

theorem eval_collapse (q : RingMap W R) (f : RingMap R S) (x : Nat → S)
    (t : Tower R) (h : t.Valid) (hr : t.Realizes f x) (w : t.Wide W) :
    t.eval f x (t.collapse q h w).val = evalWide q f x t w := by
  induction t with
  | base => rfl
  | step lower rows ih =>
    have hp : (packCoeffs lower rows h.2.2.2).length = rows.length := packCoeffs_length _ _ _
    have reducedLength := reduceHigh_length lower.zeroElement lower.addElement (lower.multiply h.1)
      (packCoeffs lower rows h.2.2.2) (rows.length - 1) (w.val.map (collapse q lower h.1))
      (by rw [hp]; exact h.2.1) (by rw [hp, List.length_map]; exact w.property)
    have root : (x lower.depth) ^ (packCoeffs lower rows h.2.2.2).length =
        TowerLaws.evalFrom (x lower.depth) 0
          ((packCoeffs lower rows h.2.2.2).map (fun c => lower.eval f x c.val)) := by
      rw [hp]
      simpa only [map_packCoeffs] using hr.2
    have reduced := reduceHigh_eval lower.zeroElement lower.addElement (lower.multiply h.1)
      (fun c => lower.eval f x c.val) (x lower.depth)
      (eval_zeroElement lower f x) (eval_addElement lower f x)
      (fun a b => eval_multiply lower h.1 a b f x hr.1)
      (packCoeffs lower rows h.2.2.2) (rows.length - 1) (w.val.map (collapse q lower h.1))
      (by rw [hp]; exact h.2.1) (by rw [hp, List.length_map]; exact w.property) root
    rw [collapse]
    change (Tower.step lower rows).eval f x (List.map Subtype.val _).flatten = _
    rw [eval_flattenCoeffs lower rows f x _ (reducedLength.trans hp), reduced, evalWide,
      List.map_map]
    simp only [Function.comp_def, ih h.1 hr.1]

/-- Sum all products without reduction, then reduce once. -/
def deferredSum (q : RingMap W R) (lift : R → W) (t : Tower R) (h : t.Valid)
    (pairs : List (t.Element × t.Element)) : t.Element :=
  t.collapse q h (pairs.foldl (fun acc p => t.accumulate lift p.1 p.2 acc) t.wideZero)

/-- Multiply and add one pair at a time. -/
def separateSum (t : Tower R) (h : t.Valid) (pairs : List (t.Element × t.Element)) : t.Element :=
  pairs.foldl (fun sum p => t.addElement sum (t.multiply h p.1 p.2)) t.zeroElement

private theorem evalWide_fold (q : RingMap W R) (lift : R → W) (hl : ∀ r, q.toFun (lift r) = r)
    (f : RingMap R S) (x : Nat → S) (t : Tower R) (h : t.Valid) (hr : t.Realizes f x)
    (pairs : List (t.Element × t.Element)) (acc : t.Wide W) (sum : t.Element)
    (same : evalWide q f x t acc = t.eval f x sum.val) :
    evalWide q f x t (pairs.foldl (fun acc p => t.accumulate lift p.1 p.2 acc) acc) =
      t.eval f x (pairs.foldl (fun sum p => t.addElement sum (t.multiply h p.1 p.2)) sum).val := by
  induction pairs generalizing acc sum with
  | nil => exact same
  | cons p pairs ih =>
    apply ih
    rw [evalWide_accumulate q lift hl f x t h, same, eval_addElement, eval_multiply t h _ _ f x hr]

/-- The sum that is reduced once has the same coefficients as separate operations. -/
theorem deferredSum_eq_separateSum (q : RingMap W R) (lift : R → W) (hl : ∀ r, q.toFun (lift r) = r)
    (t : Tower R) (h : t.Valid) (pairs : List (t.Element × t.Element)) :
    t.deferredSum q lift h pairs = t.separateSum h pairs := by
  apply Subtype.ext
  apply eq_of_eval_eq t h (t.deferredSum q lift h pairs).property (t.separateSum h pairs).property
  intro V _ f x model
  rw [deferredSum, eval_collapse q f x t h model]
  exact evalWide_fold q lift hl f x t h model pairs _ _
    ((evalWide_zero q f x t).trans (eval_zeroElement t f x).symm)

section MixedLevels

omit [Lean.Grind.CommRing R] in
private theorem blocks_split (w c r : Nat) (xs : List R) (h : xs.length = r * (c * w)) :
    blocks w (r * c) xs = (blocks (c * w) r xs).flatMap (blocks w c) := by
  have append (m n : Nat) (ys : List R) :
      blocks w (m + n) ys = blocks w m (ys.take (m * w)) ++ blocks w n (ys.drop (m * w)) := by
    induction m generalizing ys with
    | zero => simp [blocks]
    | succ m ih =>
      rw [show m + 1 + n = (m + n) + 1 by omega, blocks, blocks, ih, List.cons_append]
      rw [List.take_take, List.drop_take, List.drop_drop, Nat.succ_mul]
      rw [Nat.min_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel, Nat.add_comm w]
  induction r generalizing xs with
  | zero => simp [blocks]
  | succ r ih =>
    rw [Nat.succ_mul, Nat.add_comm, append, ih, blocks, List.flatMap_cons]
    rw [List.length_drop, h, Nat.succ_mul, Nat.add_sub_cancel]

/-- Apply an operation of a lower level to each of its blocks. -/
def mapBlocks (width count : Nat) (g : List R → List R) (xs : List R) : List R :=
  ((blocks width count xs).map g).flatten

omit [Lean.Grind.CommRing R] in
private theorem mapBlocks_length (w c : Nat) (g : List R → List R)
    (hg : ∀ xs, xs.length = w → (g xs).length = w) (xs : List R) (h : xs.length = c * w) :
    (mapBlocks w c g xs).length = c * w := by
  have flat : ∀ rows : List (List R), (∀ row ∈ rows, row.length = w) →
      (rows.map g).flatten.length = rows.length * w := by
    intro rows uniform
    induction rows with
    | nil => simp
    | cons row rows ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
      rw [hg row (uniform row (List.mem_cons_self ..)),
        ih (fun r member => uniform r (List.mem_cons_of_mem _ member)), Nat.succ_mul, Nat.add_comm]
  rw [mapBlocks, flat _ (blocks_uniform h), blocks_length]

private theorem evalFrom_scale (X c : S) (i : Nat) (xs : List S) :
    TowerLaws.evalFrom X i (xs.map (fun a => c * a)) = c * TowerLaws.evalFrom X i xs := by
  induction xs generalizing i with
  | nil => simp only [List.map_nil, TowerLaws.evalFrom]; grind
  | cons a xs ih =>
    simp only [List.map_cons, TowerLaws.evalFrom, ih]
    grind

/-- If an operation scales every lower value by `c`, applying it to each block scales the whole value. -/
theorem eval_mapBlocks {p t : Tower R} (hp : p.IsPrefix t) (ht : t.Valid) (g : List R → List R)
    (f : RingMap R S) (x : Nat → S) (c : S)
    (hw : ∀ xs, xs.length = p.width → (g xs).length = p.width)
    (hg : ∀ xs, xs.length = p.width → p.eval f x (g xs) = c * p.eval f x xs) :
    ∃ count, t.width = count * p.width ∧ ∀ xs, xs.length = t.width →
      t.eval f x (mapBlocks p.width count g xs) = c * t.eval f x xs := by
  induction hp with
  | refl =>
    refine ⟨1, (Nat.one_mul _).symm, fun xs h => ?_⟩
    have whole : mapBlocks p.width 1 g xs = g xs := by
      simp [mapBlocks, blocks, ← h]
    rw [whole, hg xs h]
  | @step lower rows _ ih =>
    obtain ⟨count, widths, scaled⟩ := ih ht.1
    refine ⟨rows.length * count, by rw [width, widths, Nat.mul_assoc], fun xs h => ?_⟩
    have h' : xs.length = rows.length * (count * p.width) := by rw [h, width, widths]
    have split : mapBlocks p.width (rows.length * count) g xs =
        ((blocks lower.width rows.length xs).map (mapBlocks p.width count g)).flatten := by
      rw [mapBlocks, blocks_split _ _ _ _ h', widths]
      simp only [List.flatMap, List.map_flatten, List.map_map, List.flatten_flatten]
      rfl
    have uniform := blocks_uniform (show xs.length = rows.length * lower.width from h)
    have mapped : ∀ row ∈ (blocks lower.width rows.length xs).map (mapBlocks p.width count g),
        row.length = lower.width := by
      intro row member
      obtain ⟨source, inside, rfl⟩ := List.mem_map.mp member
      rw [widths]
      exact mapBlocks_length _ _ g hw source (widths ▸ uniform source inside)
    have chunks : blocks lower.width rows.length
        ((blocks lower.width rows.length xs).map (mapBlocks p.width count g)).flatten =
          (blocks lower.width rows.length xs).map (mapBlocks p.width count g) := by
      simpa only [List.length_map, blocks_length] using blocks_of_flatten mapped
    rw [eval, split, chunks, List.map_map, eval, ← evalFrom_scale, List.map_map]
    congr 1
    apply List.map_congr_left
    intro row inside
    exact scaled row (uniform row inside)

/-- A lower-level operand multiplies a wider one block by block. -/
theorem mixedProduct_correct {p t : Tower R} (hp : p.IsPrefix t) (hv : p.Valid) (ht : t.Valid)
    (a : p.Element) (b : t.Element) (mul : List R → List R)
    (hm : ∀ y : p.Element, mul y.val = (p.multiply hv a y).val) :
    ∃ count, t.width = count * p.width ∧
      t.CorrectProduct (a.val ++ List.replicate (t.width - p.width) 0) b.val
        (mapBlocks p.width count mul b.val) := by
  have lengths : ∀ xs, xs.length = p.width → (mul xs).length = p.width := by
    intro xs h
    rw [hm ⟨xs, h⟩]
    exact (p.multiply hv a ⟨xs, h⟩).property
  have realizes : ∀ (T : Type u) [Lean.Grind.CommRing T] (f : RingMap R T) (x : Nat → T),
      t.Realizes f x → p.Realizes f x := by
    intro T _ f x
    clear hm lengths b
    induction hp with
    | refl => exact id
    | step _ ih => exact fun h => ih ht.1 h.1
  have positive := width_pos hv
  have counts : ∀ m n : Nat, m * p.width = n * p.width → m = n :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_right positive h
  have widths : ∃ count, t.width = count * p.width := by
    clear hm lengths realizes b counts
    induction hp with
    | refl => exact ⟨1, (Nat.one_mul _).symm⟩
    | @step lower rows _ ih =>
      obtain ⟨count, h⟩ := ih ht.1
      exact ⟨rows.length * count, by rw [width, h, Nat.mul_assoc]⟩
  obtain ⟨count, hc⟩ := widths
  refine ⟨count, hc, (correctProduct_iff_eval _ _ _ _).mpr ⟨ht, ?_, b.property, ?_, ?_⟩⟩
  · have le := hp.width_le ht
    simp only [List.length_append, List.length_replicate, a.property]
    omega
  · exact (mapBlocks_length _ _ mul lengths b.val (b.property.trans hc)).trans hc.symm
  · intro T _ f x model
    obtain ⟨other, ho, scaled⟩ := eval_mapBlocks hp ht mul f x (p.eval f x a.val) lengths (by
      intro xs h
      rw [hm ⟨xs, h⟩, eval_multiply p hv a ⟨xs, h⟩ f x (realizes T f x model)])
    have same : other = count := counts _ _ (ho.symm.trans hc)
    subst same
    rw [scaled b.val b.property, hp.eval_pad ht f x a.property]

end MixedLevels

end Tower

/-- `2^64` products of `w`-bit numbers fit in `2w + 64` bits. -/
theorem sum_fits (w : Nat) (pairs : List (Nat × Nat)) (count : pairs.length ≤ 2 ^ 64)
    (small : ∀ p ∈ pairs, p.1 < 2 ^ w ∧ p.2 < 2 ^ w) :
    (pairs.map (fun p => p.1 * p.2)).sum < 2 ^ (2 * w + 64) := by
  have bound : (pairs.map (fun p => p.1 * p.2)).sum ≤ pairs.length * ((2 ^ w - 1) * (2 ^ w - 1)) := by
    clear count
    induction pairs with
    | nil => simp
    | cons p pairs ih =>
      have head := small p (List.mem_cons_self ..)
      have tail := ih (fun p member => small p (List.mem_cons_of_mem _ member))
      have product : p.1 * p.2 ≤ (2 ^ w - 1) * (2 ^ w - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  have positive : 0 < 2 ^ w := Nat.pow_pos (by decide)
  have square : (2 ^ w - 1) * (2 ^ w - 1) < 2 ^ w * 2 ^ w :=
    Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) positive
  calc
    _ ≤ pairs.length * ((2 ^ w - 1) * (2 ^ w - 1)) := bound
    _ ≤ 2 ^ 64 * ((2 ^ w - 1) * (2 ^ w - 1)) := Nat.mul_le_mul_right _ count
    _ < 2 ^ 64 * (2 ^ w * 2 ^ w) := Nat.mul_lt_mul_of_pos_left square (by decide)
    _ = 2 ^ (2 * w + 64) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega

#print axioms addRows_eval
#print axioms Tower.evalWide_accumulate
#print axioms Tower.eval_collapse
#print axioms Tower.deferredSum_eq_separateSum
#print axioms Tower.eval_mapBlocks
#print axioms Tower.mixedProduct_correct
#print axioms sum_fits

end TowerSpec
