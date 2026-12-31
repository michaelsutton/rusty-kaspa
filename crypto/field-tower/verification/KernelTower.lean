import WordKernel
import DeferredSums

/-!
The kernels of `src/word.rs` return the coefficients of the generic tower for every canonical input. The definitions
follow the Rust functions on lists of natural numbers, including the wrapping of 64-bit and 128-bit words.
`aeneas/KernelRefinement.lean` proves that the extracted Rust code computes them.
-/

namespace KernelTower

open WordKernel TowerSpec

/-- `wrapping_add` and `wrapping_mul`. -/
def wadd (a b : Nat) : Nat := (a + b) % word
def wmul (a b : Nat) : Nat := (a * b) % word
def waddWide (a b : Nat) : Nat := (a + b) % (word * word)

/-- The slots of a product before any term is added. -/
def zeros : List Nat := List.replicate 7 0

/-- The first-level element at a power of the second level. -/
def part (k : Nat) (cs : List Nat) (power : Nat) : List Nat := (cs.drop (power * k)).take k

/-- The parts of two elements that contribute to a power of the second level. -/
def pairs (a b power : Nat) : List (Nat × Nat) :=
  (List.range a).filterMap fun i => if i ≤ power ∧ power - i < b then some (i, power - i) else none

section Definitions

variable (p : Nat)

/-- `Shape::convolve` and `Shape::convolve_wide`. -/
def convolve (x y slots : List Nat) : List Nat := addRows (fun a b slot => wadd slot (wmul a b)) x y slots
def convolveWide (x y slots : List Nat) : List Nat := addRows (fun a b slot => waddWide slot (wmul a b)) x y slots

/-- `Shape::fold_first`. -/
def foldFirst (k r₁ : Nat) (slots : List Nat) : List Nat :=
  (List.range k).map fun j =>
    let high := if j + k < 2 * k - 1 then wmul r₁ (reduce p (slots.getD (j + k) 0)) else 0
    reduce p (wadd (slots.getD j 0) high)

/-- `Modulus::add` and `Modulus::sub`. -/
def madd (a b : Nat) : Nat := min (wadd a b) (wrappingSub (wadd a b) p)
def msub (a b : Nat) : Nat := min (wrappingSub a b) (wadd (wrappingSub a b) p)

/-- `Modulus::tighten` for one slot. -/
def tight (v : Nat) : Nat :=
  let square := wmul p p
  let first := min v (wrappingSub v (wmul square 2))
  min first (wrappingSub first square)

/-- The degrees of the two levels and the constants of their relations. -/
structure Shape where
  k : Nat
  m : Nat
  r₁ : Nat
  r₂ : List Nat
  plain : Bool
deriving DecidableEq

variable (s : Shape)

/-- The number of first-level parts of an element. -/
def Shape.parts (level : Nat) : Nat := if level = 1 then 1 else s.m

/-- `Shape::fold_second`. -/
def Shape.foldSecond (high : List Nat) : List Nat :=
  if s.plain then high.map fun v => reduce p (wmul v (s.r₂.getD 0 0))
  else foldFirst p s.k s.r₁ (convolve s.r₂ high zeros)

/-- `Shape::join`. -/
def Shape.join (rows : List (List Nat)) : List Nat :=
  ((List.range (min rows.length s.m)).map fun i =>
    if i + s.m < rows.length then List.zipWith (madd p) (rows.getD i []) (s.foldSecond p (rows.getD (i + s.m) []))
    else rows.getD i []).flatten

/-- The slots of one power in `Shape::cell_product`. -/
def Shape.row (a b : Nat) (x y : List Nat) (power : Nat) : List Nat :=
  (pairs a b power).foldl (fun slots ij => convolve (part s.k x ij.1) (part s.k y ij.2)
    (if ij.2 = 0 ∧ 4 < (ij.1 + 1) * s.k then slots.map (tight p) else slots)) zeros

/-- `Shape::cell_mul`. The levels satisfy `short ≤ wide`. -/
def Shape.mul (short wide : Nat) (x y : List Nat) : List Nat :=
  if short = 0 then y.map fun v => reduce p (wmul (x.getD 0 0) v) else
  let (a, b) := (s.parts short, s.parts wide)
  s.join p ((List.range (a + b - 1)).map fun power => foldFirst p s.k s.r₁ (s.row p a b x y power))

/-- The slots of one power in `Shape::cell_sums`. -/
def Shape.wideRow (a b : Nat) (cells : List (List Nat × List Nat)) (power : Nat) : List Nat :=
  cells.foldl (fun slots c => (pairs a b power).foldl
    (fun slots ij => convolveWide (part s.k c.1 ij.1) (part s.k c.2 ij.2) slots) slots) zeros

/-- The number of coefficients in an element. -/
def Shape.degree : Nat → Nat
  | 0 => 1
  | 1 => s.k
  | _ => s.m * s.k

/-- `Shape::sum_ordered`: the products of all cells are added in 128 bits and reduced once. -/
def Shape.sum (short wide : Nat) (cells : List (List Nat × List Nat)) : List Nat :=
  if short = 0 then
    (cells.foldl (fun sums c => List.zipWith (fun sum v => waddWide sum (wmul (c.1.getD 0 0) v)) sums c.2)
      (List.replicate (s.degree wide) 0)).map (reduceWide p)
  else
    let (a, b) := (s.parts short, s.parts wide)
    s.join p ((List.range (a + b - 1)).map fun power =>
      foldFirst p s.k s.r₁ ((s.wideRow a b cells power).map (reduceWide p)))

/-- `Shape::mul` and `Shape::sum` take the operand of the lower level first. -/
def Shape.product (lx ly : Nat) (x y : List Nat) : List Nat :=
  if lx ≤ ly then s.mul p lx ly x y else s.mul p ly lx y x

def Shape.productSum (lx ly : Nat) (cells : List (List Nat × List Nat)) : List Nat :=
  if lx ≤ ly then s.sum p lx ly cells else s.sum p ly lx (cells.map Prod.swap)

/-- `Modulus::add_cell` and `Modulus::sub_cell`. -/
def Shape.addSub (op : Nat → Nat → Nat) (lx ly : Nat) (x y : List Nat) : List Nat :=
  (List.range (max (s.degree lx) (s.degree ly))).map fun j => op (x.getD j 0) (y.getD j 0)

/-- The constants are canonical, and `plain` says that `r₂` is in the base field. -/
structure Shape.Valid : Prop where
  k : s.k = 2 ∨ s.k = 3 ∨ s.k = 4
  m : 1 ≤ s.m
  r₁ : s.r₁ < p
  r₂ : s.r₂.length = s.k ∧ ∀ c ∈ s.r₂, c < p
  plain : s.plain = true → ∀ j, 0 < j → s.r₂.getD j 0 = 0

/-- The levels that a kernel has. -/
def Shape.Fits (level : Nat) : Prop :=
  level ≤ 1 ∨ level = 2 ∧ ((s.k = 2 ∧ s.m = 2) ∨ (s.k = 3 ∧ s.m = 2) ∨ (s.k = 2 ∧ s.m = 3))

end Definitions

/-! ## Values of residues -/

section Values

universe u

variable {p : Nat} [NeZero p] {V : Type} [Lean.Grind.CommRing V] (f : RingMap (Fin p) V)

/-- The value of a word in a model of the tower. -/
def val (n : Nat) : V := f.toFun (Fin.ofNat p n)

theorem val_zero : val f 0 = 0 := by
  have : Fin.ofNat p 0 = 0 := rfl
  rw [val, this, f.map_zero]

theorem val_add (a b : Nat) : val f (a + b) = val f a + val f b := by
  rw [val, val, val, ← f.map_add]
  congr 1
  apply Fin.ext
  simp [Fin.val_add]

theorem val_mul (a b : Nat) : val f (a * b) = val f a * val f b := by
  rw [val, val, val, ← f.map_mul]
  congr 1
  apply Fin.ext
  simp [Fin.val_mul, Nat.mul_mod]

theorem val_mod {a b : Nat} (h : a % p = b % p) : val f a = val f b := by
  rw [val, val]
  congr 1
  exact Fin.ext h

theorem val_reduce {x : Nat} (hp : 0 < p) (small : p < 2 ^ 31) (hx : x < word) : val f (reduce p x) = val f x := by
  apply val_mod
  rw [reduce_eq hp small hx, Nat.mod_mod]

/-- The value of coefficients at a generator. -/
def poly (x : V) (cs : List Nat) : V := TowerLaws.evalFrom x 0 (cs.map (val f))

/-- Canonical coefficients. -/
def Canonical (p k : Nat) (cs : List Nat) : Prop := cs.length = k ∧ ∀ c ∈ cs, c < p

end Values

/-! ## The first level -/

section First

variable {p : Nat} [NeZero p] {V : Type} [Lean.Grind.CommRing V] (f : RingMap (Fin p) V)

/-- The value of the slots of a product. A first level of degree `k` uses `2 * k - 1` of them. -/
def slotValue (k : Nat) (x : V) (slots : List Nat) : V := poly f x (slots.take (2 * k - 1))

/-- What `foldFirst` needs: every slot fits a word, and a slot that a high power joins leaves room for it. -/
structure Slots (p k : Nat) (slots : List Nat) : Prop where
  length : slots.length = 7
  fits : ∀ v ∈ slots, v < word
  room : ∀ j, j + k < 2 * k - 1 → slots.getD j 0 ≤ 3 * (p * p)

/-- The slots hold at most `t` products each. -/
structure Bounded (p t : Nat) (slots : List Nat) : Prop where
  length : slots.length = 7
  le : ∀ v ∈ slots, v ≤ t * (p * p)
  lt : ∀ v ∈ slots, v < 4 * (p * p)

omit [NeZero p] in
private theorem mul_le (hp : 0 < p) {a b : Nat} (ha : a < p) (hb : b < p) : a * b < p * p :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt hb)) ((Nat.mul_lt_mul_right hp).mpr ha)

omit [NeZero p] in
private theorem wmul_eq (hp : 0 < p) (small : p < 2 ^ 31) {a b : Nat} (ha : a < p) (hb : b < p) : wmul a b = a * b := by
  have := mul_le hp ha hb
  have := four_squares small
  exact Nat.mod_eq_of_lt (by omega)

private theorem two {xs : List Nat} (h : xs.length = 2) : ∃ a b, xs = [a, b] := by
  match xs, h with
  | [a, b], _ => exact ⟨a, b, rfl⟩

private theorem three {xs : List Nat} (h : xs.length = 3) : ∃ a b c, xs = [a, b, c] := by
  match xs, h with
  | [a, b, c], _ => exact ⟨a, b, c, rfl⟩

private theorem four {xs : List Nat} (h : xs.length = 4) : ∃ a b c d, xs = [a, b, c, d] := by
  match xs, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

private theorem seven {xs : List Nat} (h : xs.length = 7) : ∃ a b c d e f g, xs = [a, b, c, d, e, f, g] := by
  match xs, h with
  | [a, b, c, d, e, f, g], _ => exact ⟨a, b, c, d, e, f, g, rfl⟩

/-- `foldFirst` returns canonical coefficients with the value of the slots. -/
theorem foldFirst_correct {k r₁ : Nat} (hk : k = 2 ∨ k = 3 ∨ k = 4) (hp : 0 < p) (small : p < 2 ^ 31) (hr : r₁ < p)
    (x : V) (relation : x ^ k = val f r₁) {slots : List Nat} (h : Slots p k slots) :
    Canonical p k (foldFirst p k r₁ slots) ∧ poly f x (foldFirst p k r₁ slots) = slotValue f k x slots := by
  obtain ⟨length, fits, room⟩ := h
  have high {v : Nat} (hv : v < word) : wmul r₁ (reduce p v) = r₁ * reduce p v :=
    wmul_eq hp small hr (reduce_lt hp small hv)
  have join {a v : Nat} (ha : a ≤ 3 * (p * p)) (hv : v < word) :
      wadd a (r₁ * reduce p v) = a + r₁ * reduce p v ∧ a + r₁ * reduce p v < word := by
    have := fold_fits small ha hr (reduce_lt hp small hv)
    exact ⟨Nat.mod_eq_of_lt this, this⟩
  have plain {a : Nat} (ha : a < word) : wadd a 0 = a := Nat.mod_eq_of_lt (by simpa using ha)
  obtain ⟨a, b, c, d, e, e', e'', rfl⟩ := seven length
  have fa := fits a (by simp); have fb := fits b (by simp); have fc := fits c (by simp); have fd := fits d (by simp)
  have fe := fits e (by simp); have fe' := fits e' (by simp); have fe'' := fits e'' (by simp)
  rcases hk with rfl | rfl | rfl
  · have ha := room 0 (by decide)
    simp only [List.getD_cons_zero] at ha
    have eq : foldFirst p 2 r₁ [a, b, c, d, e, e', e''] = [reduce p (a + r₁ * reduce p c), reduce p b] := by
      simp [foldFirst, List.range_succ, high fc, (join ha fc).1, plain fb]
    rw [eq]
    refine ⟨⟨rfl, ?_⟩, ?_⟩
    · intro v member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact reduce_lt hp small (join ha fc).2
      · exact reduce_lt hp small fb
    · simp only [slotValue, poly, List.take, List.map_cons, List.map_nil, TowerLaws.evalFrom,
        val_reduce f hp small (join ha fc).2, val_reduce f hp small fb, val_add, val_mul, val_reduce f hp small fc]
      grind
  · have ha := room 0 (by decide)
    have hb := room 1 (by decide)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at ha hb
    have eq : foldFirst p 3 r₁ [a, b, c, d, e, e', e''] =
        [reduce p (a + r₁ * reduce p d), reduce p (b + r₁ * reduce p e), reduce p c] := by
      simp [foldFirst, List.range_succ, high fd, high fe, (join ha fd).1, (join hb fe).1, plain fc]
    rw [eq]
    refine ⟨⟨rfl, ?_⟩, ?_⟩
    · intro v member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · exact reduce_lt hp small (join ha fd).2
      · exact reduce_lt hp small (join hb fe).2
      · exact reduce_lt hp small fc
    · simp only [slotValue, poly, List.take, List.map_cons, List.map_nil, TowerLaws.evalFrom,
        val_reduce f hp small (join ha fd).2, val_reduce f hp small (join hb fe).2, val_reduce f hp small fc, val_add,
        val_mul, val_reduce f hp small fd, val_reduce f hp small fe]
      grind
  · have ha := room 0 (by decide)
    have hb := room 1 (by decide)
    have hc := room 2 (by decide)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at ha hb hc
    have eq : foldFirst p 4 r₁ [a, b, c, d, e, e', e''] = [reduce p (a + r₁ * reduce p e),
        reduce p (b + r₁ * reduce p e'), reduce p (c + r₁ * reduce p e''), reduce p d] := by
      simp [foldFirst, List.range_succ, high fe, high fe', high fe'', (join ha fe).1, (join hb fe').1, (join hc fe'').1,
        plain fd]
    rw [eq]
    refine ⟨⟨rfl, ?_⟩, ?_⟩
    · intro v member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl
      · exact reduce_lt hp small (join ha fe).2
      · exact reduce_lt hp small (join hb fe').2
      · exact reduce_lt hp small (join hc fe'').2
      · exact reduce_lt hp small fd
    · simp only [slotValue, poly, List.take, List.map_cons, List.map_nil, TowerLaws.evalFrom,
        val_reduce f hp small (join ha fe).2, val_reduce f hp small (join hb fe').2,
            val_reduce f hp small (join hc fe'').2,
        val_reduce f hp small fd, val_add, val_mul, val_reduce f hp small fe, val_reduce f hp small fe',
        val_reduce f hp small fe'']
      grind

/-- One more product in 64-bit slots. -/
theorem convolve_correct {k t : Nat} (hk : k = 2 ∨ k = 3 ∨ k = 4) (few : t + k ≤ 4) (hp : 0 < p) (small : p < 2 ^ 31)
    (g : V) {x y slots : List Nat} (hx : Canonical p k x) (hy : Canonical p k y) (hs : Bounded p t slots) :
    Slots p k (convolve x y slots) ∧ Bounded p (t + k) (convolve x y slots) ∧
      slotValue f k g (convolve x y slots) = slotValue f k g slots + poly f g x * poly f g y := by
  have room := four_squares small
  have scale : (t + k) * (p * p) ≤ 4 * (p * p) := Nat.mul_le_mul_right _ few
  obtain ⟨length, le, _⟩ := hs
  obtain ⟨s₀, s₁, s₂, s₃, s₄, s₅, s₆, rfl⟩ := seven length
  have l0 := le s₀ (by simp); have l1 := le s₁ (by simp); have l2 := le s₂ (by simp); have l3 := le s₃ (by simp)
  have l4 := le s₄ (by simp); have l5 := le s₅ (by simp); have l6 := le s₆ (by simp)
  rcases hk with rfl | rfl | rfl
  · rw [Nat.add_mul] at scale
    obtain ⟨a₀, a₁, rfl⟩ := two hx.1
    obtain ⟨b₀, b₁, rfl⟩ := two hy.1
    have ha₀ := hx.2 a₀ (by simp); have ha₁ := hx.2 a₁ (by simp)
    have hb₀ := hy.2 b₀ (by simp); have hb₁ := hy.2 b₁ (by simp)
    have m00 := mul_le hp ha₀ hb₀
    have m01 := mul_le hp ha₀ hb₁
    have m10 := mul_le hp ha₁ hb₀
    have m11 := mul_le hp ha₁ hb₁
    have eq : convolve [a₀, a₁] [b₀, b₁] [s₀, s₁, s₂, s₃, s₄, s₅, s₆] =
        [s₀ + a₀ * b₀, s₁ + a₀ * b₁ + a₁ * b₀, s₂ + a₁ * b₁, s₃, s₄, s₅, s₆] := by
      simp only [convolve, addRows, addRow,
        wmul_eq hp small ha₀ hb₀, wmul_eq hp small ha₀ hb₁, wmul_eq hp small ha₁ hb₀, wmul_eq hp small ha₁ hb₁, wadd,
        Nat.mod_add_mod, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_⟩ <;> exact Nat.mod_eq_of_lt (by omega)
    rw [eq]
    refine ⟨⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩, ?_⟩
    · intro v member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      omega
    · intro j hj
      have : j = 0 := by omega
      subst this
      simp only [List.getD_cons_zero]
      omega
    · intro v member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rw [Nat.add_mul]
      omega
    · intro v member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      omega
    · simp only [slotValue, poly, List.take, List.map_cons, List.map_nil, TowerLaws.evalFrom, val_add, val_mul]
      grind
  · rw [Nat.add_mul] at scale
    obtain ⟨a₀, a₁, a₂, rfl⟩ := three hx.1
    obtain ⟨b₀, b₁, b₂, rfl⟩ := three hy.1
    have ha₀ := hx.2 a₀ (by simp); have ha₁ := hx.2 a₁ (by simp); have ha₂ := hx.2 a₂ (by simp)
    have hb₀ := hy.2 b₀ (by simp); have hb₁ := hy.2 b₁ (by simp); have hb₂ := hy.2 b₂ (by simp)
    have m00 := mul_le hp ha₀ hb₀
    have m01 := mul_le hp ha₀ hb₁
    have m02 := mul_le hp ha₀ hb₂
    have m10 := mul_le hp ha₁ hb₀
    have m11 := mul_le hp ha₁ hb₁
    have m12 := mul_le hp ha₁ hb₂
    have m20 := mul_le hp ha₂ hb₀
    have m21 := mul_le hp ha₂ hb₁
    have m22 := mul_le hp ha₂ hb₂
    have eq : convolve [a₀, a₁, a₂] [b₀, b₁, b₂] [s₀, s₁, s₂, s₃, s₄, s₅, s₆] =
        [s₀ + a₀ * b₀, s₁ + a₀ * b₁ + a₁ * b₀, s₂ + a₀ * b₂ + a₁ * b₁ + a₂ * b₀, s₃ + a₁ * b₂ + a₂ * b₁,
          s₄ + a₂ * b₂, s₅, s₆] := by
      simp only [convolve, addRows, addRow,
        wmul_eq hp small ha₀ hb₀, wmul_eq hp small ha₀ hb₁, wmul_eq hp small ha₀ hb₂, wmul_eq hp small ha₁ hb₀,
        wmul_eq hp small ha₁ hb₁, wmul_eq hp small ha₁ hb₂, wmul_eq hp small ha₂ hb₀, wmul_eq hp small ha₂ hb₁,
        wmul_eq hp small ha₂ hb₂, wadd,
        Nat.mod_add_mod, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact Nat.mod_eq_of_lt (by omega)
    rw [eq]
    refine ⟨⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩, ?_⟩
    · intro v member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      omega
    · intro j hj
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> omega
    · intro v member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rw [Nat.add_mul]
      omega
    · intro v member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      omega
    · simp only [slotValue, poly, List.take, List.map_cons, List.map_nil, TowerLaws.evalFrom, val_add, val_mul]
      grind
  · rw [Nat.add_mul] at scale
    obtain ⟨a₀, a₁, a₂, a₃, rfl⟩ := four hx.1
    obtain ⟨b₀, b₁, b₂, b₃, rfl⟩ := four hy.1
    have ha₀ := hx.2 a₀ (by simp); have ha₁ := hx.2 a₁ (by simp); have ha₂ := hx.2 a₂ (by simp); have ha₃ :=
        hx.2 a₃ (by simp)
    have hb₀ := hy.2 b₀ (by simp); have hb₁ := hy.2 b₁ (by simp); have hb₂ := hy.2 b₂ (by simp); have hb₃ :=
        hy.2 b₃ (by simp)
    have m00 := mul_le hp ha₀ hb₀
    have m01 := mul_le hp ha₀ hb₁
    have m02 := mul_le hp ha₀ hb₂
    have m03 := mul_le hp ha₀ hb₃
    have m10 := mul_le hp ha₁ hb₀
    have m11 := mul_le hp ha₁ hb₁
    have m12 := mul_le hp ha₁ hb₂
    have m13 := mul_le hp ha₁ hb₃
    have m20 := mul_le hp ha₂ hb₀
    have m21 := mul_le hp ha₂ hb₁
    have m22 := mul_le hp ha₂ hb₂
    have m23 := mul_le hp ha₂ hb₃
    have m30 := mul_le hp ha₃ hb₀
    have m31 := mul_le hp ha₃ hb₁
    have m32 := mul_le hp ha₃ hb₂
    have m33 := mul_le hp ha₃ hb₃
    have eq : convolve [a₀, a₁, a₂, a₃] [b₀, b₁, b₂, b₃] [s₀, s₁, s₂, s₃, s₄, s₅, s₆] =
        [s₀ + a₀ * b₀, s₁ + a₀ * b₁ + a₁ * b₀, s₂ + a₀ * b₂ + a₁ * b₁ + a₂ * b₀,
          s₃ + a₀ * b₃ + a₁ * b₂ + a₂ * b₁ + a₃ * b₀, s₄ + a₁ * b₃ + a₂ * b₂ + a₃ * b₁,
          s₅ + a₂ * b₃ + a₃ * b₂, s₆ + a₃ * b₃] := by
      simp only [convolve, addRows, addRow,
        wmul_eq hp small ha₀ hb₀, wmul_eq hp small ha₀ hb₁, wmul_eq hp small ha₀ hb₂, wmul_eq hp small ha₀ hb₃,
        wmul_eq hp small ha₁ hb₀, wmul_eq hp small ha₁ hb₁, wmul_eq hp small ha₁ hb₂, wmul_eq hp small ha₁ hb₃,
        wmul_eq hp small ha₂ hb₀, wmul_eq hp small ha₂ hb₁, wmul_eq hp small ha₂ hb₂, wmul_eq hp small ha₂ hb₃,
        wmul_eq hp small ha₃ hb₀, wmul_eq hp small ha₃ hb₁, wmul_eq hp small ha₃ hb₂, wmul_eq hp small ha₃ hb₃, wadd,
        Nat.mod_add_mod, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact Nat.mod_eq_of_lt (by omega)
    rw [eq]
    refine ⟨⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩, ?_⟩
    · intro v member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      omega
    · intro j hj
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> omega
    · intro v member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rw [Nat.add_mul]
      omega
    · intro v member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      omega
    · simp only [slotValue, poly, List.take, List.map_cons, List.map_nil, TowerLaws.evalFrom, val_add, val_mul]
      grind

/-- One more product in 128-bit slots, which hold at most `bound` before it. -/
private theorem convolveWide_correct {k : Nat} (hk : k = 2 ∨ k = 3 ∨ k = 4) (hp : 0 < p) (small : p < 2 ^ 31) (g : V)
    {bound : Nat} (fits : bound + 4 * (p * p) < word * word) {x y slots : List Nat} (hx : Canonical p k x)
    (hy : Canonical p k y) (length : slots.length = 7) (le : ∀ v ∈ slots, v ≤ bound) :
    (convolveWide x y slots).length = 7 ∧ (∀ v ∈ convolveWide x y slots, v ≤ bound + 4 * (p * p)) ∧
      slotValue f k g (convolveWide x y slots) = slotValue f k g slots + poly f g x * poly f g y := by
  obtain ⟨s₀, s₁, s₂, s₃, s₄, s₅, s₆, rfl⟩ := seven length
  have l0 := le s₀ (by simp); have l1 := le s₁ (by simp); have l2 := le s₂ (by simp); have l3 := le s₃ (by simp)
  have l4 := le s₄ (by simp); have l5 := le s₅ (by simp); have l6 := le s₆ (by simp)
  rcases hk with rfl | rfl | rfl
  · obtain ⟨a₀, a₁, rfl⟩ := two hx.1
    obtain ⟨b₀, b₁, rfl⟩ := two hy.1
    have ha₀ := hx.2 a₀ (by simp); have ha₁ := hx.2 a₁ (by simp)
    have hb₀ := hy.2 b₀ (by simp); have hb₁ := hy.2 b₁ (by simp)
    have m00 := mul_le hp ha₀ hb₀
    have m01 := mul_le hp ha₀ hb₁
    have m10 := mul_le hp ha₁ hb₀
    have m11 := mul_le hp ha₁ hb₁
    have eq : convolveWide [a₀, a₁] [b₀, b₁] [s₀, s₁, s₂, s₃, s₄, s₅, s₆] =
        [s₀ + a₀ * b₀, s₁ + a₀ * b₁ + a₁ * b₀, s₂ + a₁ * b₁, s₃, s₄, s₅, s₆] := by
      simp only [convolveWide, addRows, addRow,
        wmul_eq hp small ha₀ hb₀, wmul_eq hp small ha₀ hb₁, wmul_eq hp small ha₁ hb₀, wmul_eq hp small ha₁ hb₁,
            waddWide,
        Nat.mod_add_mod, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_⟩ <;> exact Nat.mod_eq_of_lt (by omega)
    rw [eq]
    refine ⟨rfl, ?_, ?_⟩
    · intro v member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      omega
    · simp only [slotValue, poly, List.take, List.map_cons, List.map_nil, TowerLaws.evalFrom, val_add, val_mul]
      grind
  · obtain ⟨a₀, a₁, a₂, rfl⟩ := three hx.1
    obtain ⟨b₀, b₁, b₂, rfl⟩ := three hy.1
    have ha₀ := hx.2 a₀ (by simp); have ha₁ := hx.2 a₁ (by simp); have ha₂ := hx.2 a₂ (by simp)
    have hb₀ := hy.2 b₀ (by simp); have hb₁ := hy.2 b₁ (by simp); have hb₂ := hy.2 b₂ (by simp)
    have m00 := mul_le hp ha₀ hb₀
    have m01 := mul_le hp ha₀ hb₁
    have m02 := mul_le hp ha₀ hb₂
    have m10 := mul_le hp ha₁ hb₀
    have m11 := mul_le hp ha₁ hb₁
    have m12 := mul_le hp ha₁ hb₂
    have m20 := mul_le hp ha₂ hb₀
    have m21 := mul_le hp ha₂ hb₁
    have m22 := mul_le hp ha₂ hb₂
    have eq : convolveWide [a₀, a₁, a₂] [b₀, b₁, b₂] [s₀, s₁, s₂, s₃, s₄, s₅, s₆] =
        [s₀ + a₀ * b₀, s₁ + a₀ * b₁ + a₁ * b₀, s₂ + a₀ * b₂ + a₁ * b₁ + a₂ * b₀, s₃ + a₁ * b₂ + a₂ * b₁,
          s₄ + a₂ * b₂, s₅, s₆] := by
      simp only [convolveWide, addRows, addRow,
        wmul_eq hp small ha₀ hb₀, wmul_eq hp small ha₀ hb₁, wmul_eq hp small ha₀ hb₂, wmul_eq hp small ha₁ hb₀,
        wmul_eq hp small ha₁ hb₁, wmul_eq hp small ha₁ hb₂, wmul_eq hp small ha₂ hb₀, wmul_eq hp small ha₂ hb₁,
        wmul_eq hp small ha₂ hb₂, waddWide,
        Nat.mod_add_mod, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact Nat.mod_eq_of_lt (by omega)
    rw [eq]
    refine ⟨rfl, ?_, ?_⟩
    · intro v member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      omega
    · simp only [slotValue, poly, List.take, List.map_cons, List.map_nil, TowerLaws.evalFrom, val_add, val_mul]
      grind
  · obtain ⟨a₀, a₁, a₂, a₃, rfl⟩ := four hx.1
    obtain ⟨b₀, b₁, b₂, b₃, rfl⟩ := four hy.1
    have ha₀ := hx.2 a₀ (by simp); have ha₁ := hx.2 a₁ (by simp); have ha₂ := hx.2 a₂ (by simp); have ha₃ :=
        hx.2 a₃ (by simp)
    have hb₀ := hy.2 b₀ (by simp); have hb₁ := hy.2 b₁ (by simp); have hb₂ := hy.2 b₂ (by simp); have hb₃ :=
        hy.2 b₃ (by simp)
    have m00 := mul_le hp ha₀ hb₀
    have m01 := mul_le hp ha₀ hb₁
    have m02 := mul_le hp ha₀ hb₂
    have m03 := mul_le hp ha₀ hb₃
    have m10 := mul_le hp ha₁ hb₀
    have m11 := mul_le hp ha₁ hb₁
    have m12 := mul_le hp ha₁ hb₂
    have m13 := mul_le hp ha₁ hb₃
    have m20 := mul_le hp ha₂ hb₀
    have m21 := mul_le hp ha₂ hb₁
    have m22 := mul_le hp ha₂ hb₂
    have m23 := mul_le hp ha₂ hb₃
    have m30 := mul_le hp ha₃ hb₀
    have m31 := mul_le hp ha₃ hb₁
    have m32 := mul_le hp ha₃ hb₂
    have m33 := mul_le hp ha₃ hb₃
    have eq : convolveWide [a₀, a₁, a₂, a₃] [b₀, b₁, b₂, b₃] [s₀, s₁, s₂, s₃, s₄, s₅, s₆] =
        [s₀ + a₀ * b₀, s₁ + a₀ * b₁ + a₁ * b₀, s₂ + a₀ * b₂ + a₁ * b₁ + a₂ * b₀,
          s₃ + a₀ * b₃ + a₁ * b₂ + a₂ * b₁ + a₃ * b₀, s₄ + a₁ * b₃ + a₂ * b₂ + a₃ * b₁,
          s₅ + a₂ * b₃ + a₃ * b₂, s₆ + a₃ * b₃] := by
      simp only [convolveWide, addRows, addRow,
        wmul_eq hp small ha₀ hb₀, wmul_eq hp small ha₀ hb₁, wmul_eq hp small ha₀ hb₂, wmul_eq hp small ha₀ hb₃,
        wmul_eq hp small ha₁ hb₀, wmul_eq hp small ha₁ hb₁, wmul_eq hp small ha₁ hb₂, wmul_eq hp small ha₁ hb₃,
        wmul_eq hp small ha₂ hb₀, wmul_eq hp small ha₂ hb₁, wmul_eq hp small ha₂ hb₂, wmul_eq hp small ha₂ hb₃,
        wmul_eq hp small ha₃ hb₀, wmul_eq hp small ha₃ hb₁, wmul_eq hp small ha₃ hb₂, wmul_eq hp small ha₃ hb₃,
            waddWide,
        Nat.mod_add_mod, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact Nat.mod_eq_of_lt (by omega)
    rw [eq]
    refine ⟨rfl, ?_, ?_⟩
    · intro v member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      omega
    · simp only [slotValue, poly, List.take, List.map_cons, List.map_nil, TowerLaws.evalFrom, val_add, val_mul]
      grind

/-! ## Rows -/

omit [NeZero p] in
private theorem tight_eq (hp : 0 < p) (small : p < 2 ^ 31) {v : Nat} (h : v < 4 * (p * p)) :
    tight p v < p * p ∧ tight p v % p = v % p := by
  have room := four_squares small
  have one : wmul p p = p * p := Nat.mod_eq_of_lt (by omega)
  have two : wmul (p * p) 2 = 2 * (p * p) := by
    rw [wmul, Nat.mul_comm (p * p) 2]; exact Nat.mod_eq_of_lt (by omega)
  have := tighten hp small h
  unfold tight
  simp only [one, two]
  exact this

private theorem tight_slots {t k : Nat} (hp : 0 < p) (small : p < 2 ^ 31) (g : V) {slots : List Nat}
    (h : Bounded p t slots) :
    Bounded p 1 (slots.map (tight p)) ∧ slotValue f k g (slots.map (tight p)) = slotValue f k g slots := by
  have each : ∀ v ∈ slots.map (tight p), v < p * p := by
    intro v member
    obtain ⟨u, inside, rfl⟩ := List.mem_map.mp member
    exact (tight_eq hp small (h.lt u inside)).1
  refine ⟨⟨by rw [List.length_map, h.length], fun v member => by have := each v member; omega,
    fun v member => by have := each v member; omega⟩, ?_⟩
  unfold slotValue poly
  rw [← List.map_take, List.map_map]
  congr 1
  apply List.map_congr_left
  intro v member
  exact val_mod f (tight_eq hp small (h.lt v (List.mem_of_mem_take member))).2

omit [NeZero p] in
theorem zeros_bounded (hp : 0 < p) : Bounded p 0 zeros := by
  have := Nat.mul_pos hp hp
  refine ⟨rfl, fun v member => ?_, fun v member => ?_⟩ <;> rw [List.eq_of_mem_replicate member] <;> omega

private theorem zeros_eval (g : V) (i n : Nat) :
    TowerLaws.evalFrom g i ((List.replicate n 0).map (val f)) = 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.map_cons, TowerLaws.evalFrom, val_zero, ih]; grind

theorem zeros_value (k : Nat) (g : V) : slotValue f k g zeros = 0 := by
  rw [slotValue, zeros, List.take_replicate]
  exact zeros_eval f g 0 _

/-- The value of the products of the parts that contribute to a power. -/
def pairValue (k : Nat) (g : V) (x y : List Nat) (ij : Nat × Nat) : V :=
  poly f g (part k x ij.1) * poly f g (part k y ij.2)

omit [NeZero p] in
theorem part_canonical {k n : Nat} {cs : List Nat} (h : Canonical p (n * k) cs) {i : Nat} (hi : i < n) :
    Canonical p k (part k cs i) := by
  have : (i + 1) * k ≤ n * k := Nat.mul_le_mul_right k hi
  rw [Nat.succ_mul] at this
  exact ⟨by rw [part, List.length_take, List.length_drop, h.1]; omega,
    fun c member => h.2 c (List.mem_of_mem_drop (List.mem_of_mem_take member))⟩

/-- The rows of `Shape::cell_product` for the shapes that have a second level, and for one part. -/
def Rows (k a b : Nat) : Prop :=
  (a = 1 ∧ (b = 1 ∨ b = 2 ∨ b = 3) ∧ (k = 2 ∨ k = 3 ∨ k = 4)) ∨ (a = 2 ∧ b = 2 ∧ (k = 2 ∨ k = 3)) ∨ (a = 3 ∧ b = 3 ∧
      k = 2)

private theorem row_correct {s : Shape} {a b : Nat} (shape : Rows s.k a b) (hp : 0 < p) (small : p < 2 ^ 31) (g : V)
    {x y : List Nat} (hx : Canonical p (a * s.k) x) (hy : Canonical p (b * s.k) y) {power : Nat} (hq : power < a + b - 1) :
    Slots p s.k (s.row p a b x y power) ∧
      slotValue f s.k g (s.row p a b x y power) =
          LinearReduction.sum ((pairs a b power).map (pairValue f s.k g x y)) := by
  have hk : s.k = 2 ∨ s.k = 3 ∨ s.k = 4 := by unfold Rows at shape; omega
  have zero := zeros_bounded hp
  have px {i : Nat} (h : i < a) := part_canonical hx h
  have py {i : Nat} (h : i < b) := part_canonical hy h
  -- One pair, after which `n` more follow.
  have first {i j : Nat} (hi : i < a) (hj : j < b) := convolve_correct f hk (t :=
      0) (by omega) hp small g (px hi) (py hj) zero
  have one {i j : Nat} (hi : i < a) (hj : j < b) :
      Slots p s.k (convolve (part s.k x i) (part s.k y j) zeros) ∧
        slotValue f s.k g (convolve (part s.k x i) (part s.k y j) zeros) = LinearReduction.sum ([(i,
            j)].map (pairValue f s.k g x y)) := by
    refine ⟨(first hi hj).1, ?_⟩
    rw [(first hi hj).2.2, zeros_value]
    simp only [List.map_cons, List.map_nil, LinearReduction.sum, pairValue]
    grind
  rcases shape with ⟨rfl, hb, _⟩ | ⟨rfl, rfl, hk'⟩ | ⟨rfl, rfl, hk'⟩
  · -- One pair in each row.
    have eq : pairs 1 b power = [(0, power)] := by
      have : power < b := by omega
      simp [pairs, List.range_succ, this]
    have small_row : ¬4 < (0 + 1) * s.k := by omega
    unfold Shape.row
    rw [eq]
    simp only [List.foldl_cons, List.foldl_nil, small_row, and_false, ite_false]
    exact one (by omega) (by omega)
  · have : power = 0 ∨ power = 1 ∨ power = 2 := by omega
    rcases this with rfl | rfl | rfl
    · have eq : pairs 2 2 0 = [(0, 0)] := by decide
      have small_row : ¬4 < (0 + 1) * s.k := by omega
      unfold Shape.row
      rw [eq]
      simp only [List.foldl_cons, List.foldl_nil, small_row, and_false, ite_false]
      exact one (by omega) (by omega)
    · have eq : pairs 2 2 1 = [(0, 1), (1, 0)] := by decide
      unfold Shape.row
      rw [eq]
      obtain ⟨_, bounded, value⟩ := first (i := 0) (j := 1) (by omega) (by omega)
      rcases hk' with hk' | hk'
      · have small_row : ¬4 < (1 + 1) * s.k := by omega
        obtain ⟨slots, _, value'⟩ := convolve_correct f hk (by omega) hp small g (px (i := 1) (by omega)) (py (i :=
            0) (by omega)) bounded
        simp only [List.foldl_cons, List.foldl_nil, small_row, and_false, ite_false, Nat.one_ne_zero, false_and]
        refine ⟨slots, ?_⟩
        rw [value', value, zeros_value]
        simp only [List.map_cons, List.map_nil, LinearReduction.sum, pairValue]
        grind
      · have large_row : 4 < (1 + 1) * s.k := by omega
        obtain ⟨tightened, same⟩ := tight_slots f (k := s.k) hp small g bounded
        obtain ⟨slots, _, value'⟩ := convolve_correct f hk (by omega) hp small g (px (i := 1) (by omega)) (py (i :=
            0) (by omega)) tightened
        simp only [List.foldl_cons, List.foldl_nil, large_row, and_true, ite_true, Nat.one_ne_zero, false_and,
            ite_false]
        refine ⟨slots, ?_⟩
        rw [value', same, value, zeros_value]
        simp only [List.map_cons, List.map_nil, LinearReduction.sum, pairValue]
        grind
    · have eq : pairs 2 2 2 = [(1, 1)] := by decide
      unfold Shape.row
      rw [eq]
      simp only [List.foldl_cons, List.foldl_nil, Nat.one_ne_zero, false_and, ite_false]
      exact one (by omega) (by omega)
  · have two {i j i' j' : Nat} (hi : i < 3) (hj : j < 3) (hi' : i' < 3) (hj' : j' < 3) :=
      convolve_correct f hk (t := 0 + s.k) (by omega) hp small g (px hi') (py hj') (first hi hj).2.1
    have : power = 0 ∨ power = 1 ∨ power = 2 ∨ power = 3 ∨ power = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · have eq : pairs 3 3 0 = [(0, 0)] := by decide
      have small_row : ¬4 < (0 + 1) * s.k := by omega
      unfold Shape.row
      rw [eq]
      simp only [List.foldl_cons, List.foldl_nil, small_row, and_false, ite_false]
      exact one (by omega) (by omega)
    · have eq : pairs 3 3 1 = [(0, 1), (1, 0)] := by decide
      have small_row : ¬4 < (1 + 1) * s.k := by omega
      obtain ⟨slots, _, value⟩ := two (i := 0) (j := 1) (i' := 1) (j' := 0) (by omega) (by omega) (by omega) (by omega)
      unfold Shape.row
      rw [eq]
      simp only [List.foldl_cons, List.foldl_nil, small_row, and_false, ite_false, Nat.one_ne_zero, false_and]
      refine ⟨slots, ?_⟩
      rw [value, (first (by omega) (by omega)).2.2, zeros_value]
      simp only [List.map_cons, List.map_nil, LinearReduction.sum, pairValue]
      grind
    · have eq : pairs 3 3 2 = [(0, 2), (1, 1), (2, 0)] := by decide
      have large_row : 4 < (2 + 1) * s.k := by omega
      obtain ⟨_, bounded, value⟩ := two (i := 0) (j := 2) (i' := 1) (j' :=
          1) (by omega) (by omega) (by omega) (by omega)
      obtain ⟨tightened, same⟩ := tight_slots f (k := s.k) hp small g bounded
      obtain ⟨slots, _, value'⟩ := convolve_correct f hk (by omega) hp small g (px (i := 2) (by omega)) (py (i :=
          0) (by omega)) tightened
      unfold Shape.row
      rw [eq]
      simp only [List.foldl_cons, List.foldl_nil, large_row, and_true, ite_true, Nat.succ_ne_zero, false_and,
        ite_false]
      refine ⟨slots, ?_⟩
      rw [value', same, value, (first (by omega) (by omega)).2.2, zeros_value]
      simp only [List.map_cons, List.map_nil, LinearReduction.sum, pairValue]
      grind
    · have eq : pairs 3 3 3 = [(1, 2), (2, 1)] := by decide
      obtain ⟨slots, _, value⟩ := two (i := 1) (j := 2) (i' := 2) (j' := 1) (by omega) (by omega) (by omega) (by omega)
      unfold Shape.row
      rw [eq]
      simp only [List.foldl_cons, List.foldl_nil, Nat.succ_ne_zero, false_and, ite_false]
      refine ⟨slots, ?_⟩
      rw [value, (first (by omega) (by omega)).2.2, zeros_value]
      simp only [List.map_cons, List.map_nil, LinearReduction.sum, pairValue]
      grind
    · have eq : pairs 3 3 4 = [(2, 2)] := by decide
      unfold Shape.row
      rw [eq]
      simp only [List.foldl_cons, List.foldl_nil, Nat.succ_ne_zero, false_and, ite_false]
      exact one (by omega) (by omega)

/-! ## Elements -/

theorem madd_correct (hp : 0 < p) (small : p < 2 ^ 31) {a b : Nat} (ha : a < p) (hb : b < p) :
    madd p a b < p ∧ val f (madd p a b) = val f a + val f b := by
  have sum : wadd a b = a + b := Nat.mod_eq_of_lt (by unfold word; omega)
  have eq : madd p a b = (a + b) % p := by unfold madd; rw [sum]; exact add_eq small ha hb
  rw [eq]
  exact ⟨Nat.mod_lt _ hp, by rw [← val_add]; exact val_mod f (Nat.mod_mod ..)⟩

private theorem scale_correct (hp : 0 < p) (small : p < 2 ^ 31) {a c : Nat} (ha : a < p) (hc : c < p) :
    reduce p (wmul a c) < p ∧ val f (reduce p (wmul a c)) = val f a * val f c := by
  have product := mul_le hp ha hc
  have room := four_squares small
  rw [wmul_eq hp small ha hc]
  exact ⟨reduce_lt hp small (by omega), by rw [val_reduce f hp small (by omega), val_mul]⟩

private theorem scaled (hp : 0 < p) (small : p < 2 ^ 31) {a : Nat} (ha : a < p) (g : V) (i : Nat) {cs : List Nat}
    (h : ∀ c ∈ cs, c < p) :
    (∀ c ∈ cs.map (fun v => reduce p (wmul a v)), c < p) ∧
      TowerLaws.evalFrom g i ((cs.map fun v => reduce p (wmul a v)).map (val f)) =
        val f a * TowerLaws.evalFrom g i (cs.map (val f)) := by
  induction cs generalizing i with
  | nil => simp only [List.map_nil, TowerLaws.evalFrom]; exact ⟨by simp, by grind⟩
  | cons c cs ih =>
    obtain ⟨canonical, value⟩ := ih (i + 1) fun c member => h c (List.mem_cons_of_mem _ member)
    have here := scale_correct f hp small ha (h c (List.mem_cons_self ..))
    refine ⟨?_, ?_⟩
    · intro v member
      rcases List.mem_cons.mp member with rfl | member
      · exact here.1
      · exact canonical v member
    · simp only [List.map_cons, TowerLaws.evalFrom, here.2, value]
      grind

/-- `Shape::fold_second` multiplies by the constant of the second relation. -/
private theorem foldSecond_correct {s : Shape} (valid : s.Valid p) (hp : 0 < p) (small : p < 2 ^ 31) (g : V)
    (first : g ^ s.k = val f s.r₁) {high : List Nat} (hh : Canonical p s.k high) :
    Canonical p s.k (s.foldSecond p high) ∧ poly f g (s.foldSecond p high) = poly f g high * poly f g s.r₂ := by
  unfold Shape.foldSecond
  split
  · next plain =>
    have zero := valid.plain plain
    have constant : poly f g s.r₂ = val f (s.r₂.getD 0 0) := by
      have rest : ∀ (cs : List Nat) (i : Nat), (∀ j, cs.getD j 0 =
          0) → TowerLaws.evalFrom g i (cs.map (val f)) = 0 := by
        intro cs
        induction cs with
        | nil => intros; rfl
        | cons c cs ih =>
          intro i all
          have here := all 0
          simp only [List.getD_cons_zero] at here
          simp only [List.map_cons, TowerLaws.evalFrom, here, val_zero, ih (i + 1) fun j => by simpa using all (j + 1)]
          grind
      cases eq : s.r₂ with
      | nil => simp only [poly, List.map_nil, TowerLaws.evalFrom, List.getD_nil, val_zero]
      | cons c cs =>
        rw [eq] at zero
        simp only [poly, List.map_cons, TowerLaws.evalFrom, List.getD_cons_zero,
          rest cs 1 fun j => by simpa using zero (j + 1) (by omega)]
        grind
    have hc : s.r₂.getD 0 0 < p := by
      rw [List.getD_eq_getElem?_getD]
      cases at_zero : s.r₂[0]? with
      | none => exact hp
      | some c => exact valid.r₂.2 c (List.mem_of_getElem? at_zero)
    have commute : (high.map fun v => reduce p (wmul v (s.r₂.getD 0 0))) =
        high.map fun v => reduce p (wmul (s.r₂.getD 0 0) v) := by
      apply List.map_congr_left
      intro v _
      rw [wmul, wmul, Nat.mul_comm]
    obtain ⟨canonical, value⟩ := scaled f hp small hc g 0 hh.2
    rw [commute, constant]
    refine ⟨⟨by rw [List.length_map, hh.1], canonical⟩, ?_⟩
    unfold poly
    rw [value]
    grind
  · obtain ⟨slots, _, value⟩ := convolve_correct f valid.k (t := 0) (by have := valid.k; omega) hp small g valid.r₂ hh
      (zeros_bounded hp)
    obtain ⟨canonical, same⟩ := foldFirst_correct f valid.k hp small valid.r₁ g first slots
    refine ⟨canonical, ?_⟩
    rw [same, value, zeros_value]
    grind

private theorem maddAll_correct (hp : 0 < p) (small : p < 2 ^ 31) (g : V) {xs ys : List Nat}
    (hx : ∀ x ∈ xs, x < p) (hy : ∀ y ∈ ys, y < p) (same : xs.length = ys.length) (i : Nat) :
    (∀ v ∈ List.zipWith (madd p) xs ys, v < p) ∧
      TowerLaws.evalFrom g i ((List.zipWith (madd p) xs ys).map (val f)) =
        TowerLaws.evalFrom g i (xs.map (val f)) + TowerLaws.evalFrom g i (ys.map (val f)) := by
  induction xs generalizing ys i with
  | nil =>
    have : ys = [] := List.length_eq_zero_iff.mp same.symm
    subst this
    refine ⟨by simp, ?_⟩
    simp only [List.zipWith_nil_left, List.map_nil, TowerLaws.evalFrom]
    grind
  | cons x xs ih =>
    match ys, same with
    | y :: ys, same =>
      obtain ⟨canonical, value⟩ := ih (ys := ys) (fun v m => hx v (by simp [m])) (fun v m => hy v (by simp [m]))
        (by simpa using same) (i + 1)
      have here := madd_correct f hp small (hx x (by simp)) (hy y (by simp))
      refine ⟨?_, ?_⟩
      · intro v member
        rw [List.zipWith_cons_cons] at member
        rcases List.mem_cons.mp member with rfl | member
        · exact here.1
        · exact canonical v member
      · simp only [List.zipWith_cons_cons, List.map_cons, TowerLaws.evalFrom, here.2, value]
        grind

/-- The value of an element, where `g` and `h` generate the two levels. -/
def Shape.value (s : Shape) (g h : V) (level : Nat) (cs : List Nat) : V :=
  if level = 0 then val f (cs.getD 0 0)
  else TowerLaws.evalFrom h 0 ((List.range (s.parts level)).map fun i => poly f g (part s.k cs i))

/-- The generators satisfy the relations of the levels up to `level`. -/
structure Shape.Model (s : Shape) (g h : V) (level : Nat) : Prop where
  first : 1 ≤ level → g ^ s.k = val f s.r₁
  second : 2 ≤ level → h ^ s.m = poly f g s.r₂

omit [NeZero p] in
private theorem part_append {k : Nat} {a b : List Nat} (ha : a.length = k) (i : Nat) :
    part k (a ++ b) 0 = a ∧ part k (a ++ b) (i + 1) = part k b i := by
  refine ⟨by simp [part, ← ha], ?_⟩
  unfold part
  rw [Nat.succ_mul, Nat.add_comm, ← List.drop_drop, ← ha, List.drop_left]

/-- `Shape::join` folds the powers from `m` on. -/
private theorem join_value {s : Shape} (valid : s.Valid p) (hp : 0 < p) (small : p < 2 ^ 31) {g h : V} {a b : Nat}
    {level : Nat} (model : s.Model f g h level) (levels : (level = 1 ∧ a = 1 ∧ b = 1) ∨
        (level = 2 ∧ s.Fits 2 ∧ b = s.m ∧ (a = 1 ∨ a = s.m)))
    (row : Nat → List Nat) (canonical : ∀ i < a + b - 1, Canonical p s.k (row i)) :
    Canonical p (s.degree level) (s.join p ((List.range (a + b - 1)).map row)) ∧
      s.value f g h level (s.join p ((List.range (a + b - 1)).map row)) =
        TowerLaws.evalFrom h 0 ((List.range (a + b - 1)).map fun i => poly f g (row i)) := by
  have add {i j : Nat} (hi : i < a + b - 1) (hj : j < a + b - 1) (first : g ^ s.k = val f s.r₁) :
      Canonical p s.k (List.zipWith (madd p) (row i) (s.foldSecond p (row j))) ∧
        poly f g (List.zipWith (madd p) (row i) (s.foldSecond p (row j))) =
          poly f g (row i) + poly f g (row j) * poly f g s.r₂ := by
    obtain ⟨ch, vh⟩ := foldSecond_correct f valid hp small g first (canonical j hj)
    obtain ⟨c, v⟩ := maddAll_correct f hp small g (canonical i hi).2 ch.2 ((canonical i hi).1.trans ch.1.symm) 0
    exact ⟨⟨by rw [List.length_zipWith, (canonical i hi).1, ch.1, Nat.min_self], c⟩, by rw [← vh]; exact v⟩
  have pack2 {u v : List Nat} (hu : Canonical p s.k u) (hv : Canonical p s.k v) : Canonical p (2 * s.k) (u ++ v) := by
    refine ⟨by rw [List.length_append, hu.1, hv.1]; omega, fun c member => ?_⟩
    rcases List.mem_append.mp member with member | member
    · exact hu.2 c member
    · exact hv.2 c member
  have pack3 {u v w : List Nat} (hu : Canonical p s.k u) (hv : Canonical p s.k v) (hw : Canonical p s.k w) :
      Canonical p (3 * s.k) (u ++ (v ++ w)) := by
    have rest := pack2 hv hw
    refine ⟨by rw [List.length_append, hu.1, rest.1]; omega, fun c member => ?_⟩
    rcases List.mem_append.mp member with member | member
    · exact hu.2 c member
    · exact rest.2 c member
  have whole {u : List Nat} (hu : Canonical p s.k u) : part s.k u 0 = u := by
    simp only [part, Nat.zero_mul, List.drop_zero]
    exact List.take_of_length_le (Nat.le_of_eq hu.1)
  have value2 {u v : List Nat} (hu : Canonical p s.k u) (hv : Canonical p s.k v) (hm : s.m = 2) :
      s.value f g h 2 (u ++ v) = poly f g u + poly f g v * h := by
    simp only [Shape.value, Shape.parts, hm, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, List.cons_append, TowerLaws.evalFrom, (part_append (b := v) hu.1 0).1, (part_append (b :=
          v) hu.1 0).2, whole hv,
      show ¬2 = 1 by omega, show ¬2 = 0 by omega, ite_false]
    grind
  have value3 {u v w : List Nat} (hu : Canonical p s.k u) (hv : Canonical p s.k v) (hw : Canonical p s.k w) (hm : s.m = 3) :
      s.value f g h 2 (u ++ (v ++ w)) = poly f g u + poly f g v * h + poly f g w * h ^ 2 := by
    simp only [Shape.value, Shape.parts, hm, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, List.cons_append, TowerLaws.evalFrom, (part_append (b := v ++ w) hu.1 0).1,
      (part_append (b := v ++ w) hu.1 0).2, (part_append (b := v ++ w) hu.1 1).2, (part_append (b := w) hv.1 0).1,
      (part_append (b := w) hv.1 0).2, whole hw, show ¬2 = 1 by omega, show ¬2 = 0 by omega, ite_false]
    grind
  rcases levels with ⟨rfl, rfl, rfl⟩ | ⟨rfl, fits, hb, ha⟩
  · have eq : s.join p ((List.range (1 + 1 - 1)).map row) = row 0 := by
      have := valid.m
      have least : min 1 s.m = 1 := by omega
      have none : s.m ≠ 0 := by omega
      simp [Shape.join, List.range_succ, least, none]
    rw [eq]
    have c := canonical 0 (by omega)
    refine ⟨c, ?_⟩
    simp only [Shape.value, Shape.parts, Nat.one_ne_zero, ite_true, ite_false, List.range_succ, List.range_zero,
        List.nil_append,
      List.map_cons, List.map_nil, whole c]
  · have first := model.first (by omega)
    have second := model.second (by omega)
    have hm : s.m = 2 ∨ s.m = 3 := by unfold Shape.Fits at fits; omega
    rcases hm with hm | hm <;> rcases ha with rfl | ha <;> subst hb <;> (try subst ha) <;> rw [hm] at canonical add ⊢
    · have eq : s.join p ((List.range (1 + 2 - 1)).map row) = row 0 ++ row 1 := by
        simp [Shape.join, List.range_succ, hm]
      have c₀ := canonical 0 (by omega); have c₁ := canonical 1 (by omega)
      rw [eq]
      refine ⟨by change Canonical p (s.m * s.k) _; rw [hm]; exact pack2 c₀ c₁, ?_⟩
      rw [value2 c₀ c₁ hm]
      simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
        List.cons_append, TowerLaws.evalFrom]
      grind
    · have eq : s.join p ((List.range (2 + 2 - 1)).map row) =
          List.zipWith (madd p) (row 0) (s.foldSecond p (row 2)) ++ row 1 := by
        simp [Shape.join, List.range_succ, hm]
      obtain ⟨c₀, v₀⟩ := add (i := 0) (j := 2) (by omega) (by omega) first
      have c₁ := canonical 1 (by omega)
      rw [eq]
      refine ⟨by change Canonical p (s.m * s.k) _; rw [hm]; exact pack2 c₀ c₁, ?_⟩
      rw [value2 c₀ c₁ hm, v₀, ← second, hm]
      simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
        List.cons_append, TowerLaws.evalFrom]
      grind
    · have eq : s.join p ((List.range (1 + 3 - 1)).map row) = row 0 ++ (row 1 ++ row 2) := by
        simp [Shape.join, List.range_succ, hm]
      have c₀ := canonical 0 (by omega); have c₁ := canonical 1 (by omega); have c₂ := canonical 2 (by omega)
      rw [eq]
      refine ⟨by change Canonical p (s.m * s.k) _; rw [hm]; exact pack3 c₀ c₁ c₂, ?_⟩
      rw [value3 c₀ c₁ c₂ hm]
      simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
        List.cons_append, TowerLaws.evalFrom]
      grind
    · have eq : s.join p ((List.range (3 + 3 - 1)).map row) =
          List.zipWith (madd p) (row 0) (s.foldSecond p (row 3)) ++
            (List.zipWith (madd p) (row 1) (s.foldSecond p (row 4)) ++ row 2) := by
        simp [Shape.join, List.range_succ, hm]
      obtain ⟨c₀, v₀⟩ := add (i := 0) (j := 3) (by omega) (by omega) first
      obtain ⟨c₁, v₁⟩ := add (i := 1) (j := 4) (by omega) (by omega) first
      have c₂ := canonical 2 (by omega)
      rw [eq]
      refine ⟨by change Canonical p (s.m * s.k) _; rw [hm]; exact pack3 c₀ c₁ c₂, ?_⟩
      rw [value3 c₀ c₁ c₂ hm, v₀, v₁, ← second, hm]
      simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
        List.cons_append, TowerLaws.evalFrom]
      grind

/-! ## Products and sums of one level or two -/

omit [NeZero p] in
private theorem parts_rows {s : Shape} {level : Nat} (h : 1 ≤ level) (fits : s.Fits level) :
    s.degree level = s.parts level * s.k ∧ ((level = 1 ∧ s.parts level = 1) ∨
        (level = 2 ∧ s.Fits 2 ∧ s.parts level = s.m)) := by
  have : level = 1 ∨ level = 2 := by unfold Shape.Fits at fits; omega
  rcases this with rfl | rfl
  · exact ⟨by simp only [Shape.degree, Shape.parts, ite_true, Nat.one_mul], .inl ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, .inr ⟨rfl, fits, rfl⟩⟩

omit [NeZero p] in
private theorem rows_shape {s : Shape} (valid : s.Valid p) {short wide : Nat} (h : 1 ≤ short) (order : short ≤ wide)
    (fits : s.Fits wide) : Rows s.k (s.parts short) (s.parts wide) ∧
      ((wide = 1 ∧ s.parts short = 1 ∧ s.parts wide = 1) ∨
        (wide = 2 ∧ s.Fits 2 ∧ s.parts wide = s.m ∧ (s.parts short = 1 ∨ s.parts short = s.m))) := by
  have hk := valid.k
  have : (short = 1 ∧ wide = 1) ∨ (short = 1 ∧ wide = 2) ∨ (short = 2 ∧ wide = 2) := by unfold Shape.Fits at fits; omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨.inl ⟨rfl, .inl rfl, hk⟩, .inl ⟨rfl, rfl, rfl⟩⟩
  · refine ⟨.inl ⟨rfl, ?_, hk⟩, .inr ⟨rfl, fits, rfl, .inl rfl⟩⟩
    change s.m = 1 ∨ s.m = 2 ∨ s.m = 3
    unfold Shape.Fits at fits; omega
  · refine ⟨.inr ?_, .inr ⟨rfl, fits, rfl, .inr rfl⟩⟩
    change (s.m = 2 ∧ s.m = 2 ∧ (s.k = 2 ∨ s.k = 3)) ∨ (s.m = 3 ∧ s.m = 3 ∧ s.k = 2)
    unfold Shape.Fits at fits; omega

/-- The powers of a product are the sums over the pairs of parts. -/
private theorem pairs_value {k a b : Nat} (shape : Rows k a b) (X Y : Nat → V) (h : V) :
    TowerLaws.evalFrom h 0 ((List.range (a + b - 1)).map fun power =>
        LinearReduction.sum ((pairs a b power).map fun ij => X ij.1 * Y ij.2)) =
      TowerLaws.evalFrom h 0 ((List.range a).map X) * TowerLaws.evalFrom h 0 ((List.range b).map Y) := by
  rcases shape with ⟨rfl, rfl | rfl | rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.cons_append,
      pairs, List.filterMap_cons, List.filterMap_nil, TowerLaws.evalFrom, Nat.reduceAdd, Nat.reduceSub,
          Nat.reduceLeDiff,
      Nat.reduceLT, Nat.zero_le, Nat.sub_zero, Nat.sub_self, and_true, and_false, true_and, ite_true, ite_false,
      Nat.le_refl, Nat.lt_irrefl, Nat.lt_one_iff, Nat.succ_ne_zero, Nat.le_zero_eq,
      LinearReduction.sum, Nat.lt_add_one, Nat.zero_lt_succ] <;>
    grind

theorem part_value {s : Shape} (g h : V) {level : Nat} (positive : 1 ≤ level) (cs : List Nat) :
    s.value f g h level cs =
      TowerLaws.evalFrom h 0 ((List.range (s.parts level)).map fun i => poly f g (part s.k cs i)) := by
  have : level ≠ 0 := by omega
  simp only [Shape.value, this, ite_false]

/-- `Shape::mul` returns canonical coefficients with the value of the product. -/
theorem mul_value {s : Shape} (valid : s.Valid p) (hp : 0 < p) (small : p < 2 ^ 31) {g h : V} {short wide : Nat}
    (model : s.Model f g h wide) (order : short ≤ wide) (fits : s.Fits wide) {x y : List Nat}
    (hx : Canonical p (s.degree short) x) (hy : Canonical p (s.degree wide) y) :
    Canonical p (s.degree wide) (s.mul p short wide x y) ∧
      s.value f g h wide (s.mul p short wide x y) = s.value f g h short x * s.value f g h wide y := by
  by_cases zero : short = 0
  · subst zero
    obtain ⟨a, rfl⟩ : ∃ a, x = [a] := by
      match x, hx.1 with
      | [a], _ => exact ⟨a, rfl⟩
    have ha := hx.2 a (by simp)
    have eq : s.mul p 0 wide [a] y = y.map fun v => reduce p (wmul a v) := by simp [Shape.mul]
    rw [eq]
    refine ⟨⟨by rw [List.length_map]; exact hy.1, (scaled f hp small ha g 0 hy.2).1⟩, ?_⟩
    by_cases base : wide = 0
    · subst base
      match y, hy.1 with
      | [b], _ =>
        simp only [Shape.value, ite_true, List.map_cons, List.map_nil, List.getD_cons_zero]
        exact (scale_correct f hp small ha (hy.2 b (by simp))).2
    · rw [part_value f g h (level := wide) (by omega), part_value f g h (level := wide) (by omega)]
      simp only [Shape.value, ite_true, List.getD_cons_zero]
      have each (i : Nat) : poly f g (part s.k (y.map fun v => reduce p (wmul a v)) i) =
          val f a * poly f g (part s.k y i) := by
        unfold part poly
        rw [← List.map_drop, ← List.map_take]
        exact (scaled f hp small ha g 0 fun c member => hy.2 c (List.mem_of_mem_drop (List.mem_of_mem_take member))).2
      simp only [each]
      have out (is : List Nat) (n : Nat) : TowerLaws.evalFrom h n (is.map fun i => val f a * poly f g (part s.k y i)) =
          val f a * TowerLaws.evalFrom h n (is.map fun i => poly f g (part s.k y i)) := by
        induction is generalizing n with
        | nil => simp only [List.map_nil, TowerLaws.evalFrom]; grind
        | cons i is ih => simp only [List.map_cons, TowerLaws.evalFrom, ih]; grind
      exact out _ 0
  · obtain ⟨shape, levels⟩ := rows_shape valid (by omega) order fits
    have first := model.first (by omega)
    have fitsShort : s.Fits short := by unfold Shape.Fits at fits ⊢; omega
    rw [(parts_rows (by omega) fitsShort).1] at hx
    rw [(parts_rows (by omega) fits).1] at hy
    have row (power : Nat) (h : power < s.parts short + s.parts wide - 1) := row_correct f shape hp small g hx hy h
    have eq : s.mul p short wide x y = s.join p ((List.range (s.parts short + s.parts wide - 1)).map fun power =>
        foldFirst p s.k s.r₁ (s.row p (s.parts short) (s.parts wide) x y power)) := by
      simp only [Shape.mul, zero, ite_false]
    obtain ⟨canonical, value⟩ := join_value f valid hp small model levels
      (fun power => foldFirst p s.k s.r₁ (s.row p (s.parts short) (s.parts wide) x y power))
      fun i hi => (foldFirst_correct f valid.k hp small valid.r₁ g first (row i hi).1).1
    rw [eq]
    refine ⟨canonical, ?_⟩
    rw [value, part_value f g h (by omega), part_value f g h (by omega), ← pairs_value shape]
    congr 1
    apply List.map_congr_left
    intro i member
    have hi := List.mem_range.mp member
    rw [(foldFirst_correct f valid.k hp small valid.r₁ g first (row i hi).1).2, (row i hi).2]
    rfl

/-! ## Sums of products -/

omit [NeZero p] in
private theorem wadd_wide {a b : Nat} (h : a + b < word * word) : waddWide a b = a + b := Nat.mod_eq_of_lt h

omit [NeZero p] in
private theorem sum_split {A : Type} (cells : List A) (F G H : A → V) (h : V)
    (same : ∀ c ∈ cells, H c = F c + G c * h) :
    LinearReduction.sum (cells.map H) =
      LinearReduction.sum (cells.map F) + LinearReduction.sum (cells.map G) * h := by
  induction cells with
  | nil => simp only [List.map_nil, LinearReduction.sum]; grind
  | cons c cells ih =>
    simp only [List.map_cons, LinearReduction.sum, ih fun c member => same c (List.mem_cons_of_mem _ member),
      same c (List.mem_cons_self ..)]
    grind

private theorem wide_eval (hp : 0 < p) (small : p < 2 ^ 31) (g : V) (i : Nat) {xs : List Nat}
    (h : ∀ v ∈ xs, v < word * word) :
    TowerLaws.evalFrom g i ((xs.map (reduceWide p)).map (val f)) = TowerLaws.evalFrom g i (xs.map (val f)) := by
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro v member
  apply val_mod
  rw [reduceWide_eq hp small (h v member), Nat.mod_mod]

/-- Sums of a coefficient times an element. -/
private theorem scaledSum_correct (hp : 0 < p) (small : p < 2 ^ 31) (n : Nat)
    (cells : List (List Nat × List Nat)) (h : ∀ c ∈ cells, Canonical p 1 c.1 ∧ Canonical p n c.2)
    (bound : Nat) (fits : bound + cells.length * (p * p) < word * word) (sums : List Nat) (length : sums.length = n)
    (hs : ∀ v ∈ sums, v ≤ bound) (g : V) (i : Nat) :
    let out := cells.foldl (fun sums c => List.zipWith (fun sum v => waddWide sum (wmul (c.1.getD 0 0) v)) sums c.2)
      sums
    out.length = n ∧ (∀ v ∈ out, v < word * word) ∧ ∀ take drop : Nat,
      TowerLaws.evalFrom g i (((out.drop drop).take take).map (val f)) =
        TowerLaws.evalFrom g i (((sums.drop drop).take take).map (val f)) +
          LinearReduction.sum (cells.map fun c =>
            val f (c.1.getD 0 0) * TowerLaws.evalFrom g i (((c.2.drop drop).take take).map (val f))) := by
  induction cells generalizing bound sums with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul, Nat.add_zero] at fits
    refine ⟨length, fun v member => Nat.lt_of_le_of_lt (hs v member) fits, fun take drop => ?_⟩
    simp only [List.foldl_nil, List.map_nil, LinearReduction.sum]
    grind
  | cons c cells ih =>
    rw [List.length_cons, Nat.succ_mul] at fits
    obtain ⟨cx, cy⟩ := h c (List.mem_cons_self ..)
    obtain ⟨a, ha⟩ : ∃ a, c.1 = [a] := by
      match c.1, cx.1 with
      | [a], _ => exact ⟨a, rfl⟩
    have small_a : a < p := cx.2 a (by rw [ha]; simp)
    let next := List.zipWith (fun sum v => waddWide sum (wmul (c.1.getD 0 0) v)) sums c.2
    -- Each entry grows by one product.
    have grow : ∀ (sums ys : List Nat), (∀ v ∈ sums, v ≤ bound) → (∀ v ∈ ys, v < p) → sums.length = ys.length →
        (∀ v ∈ List.zipWith (fun sum v => waddWide sum (wmul a v)) sums ys, v ≤ bound + p * p) ∧ ∀ i take drop : Nat,
          TowerLaws.evalFrom g i
              ((((List.zipWith (fun sum v => waddWide sum (wmul a v)) sums ys).drop drop).take take).map (val f)) =
            TowerLaws.evalFrom g i (((sums.drop drop).take take).map (val f)) +
              val f a * TowerLaws.evalFrom g i (((ys.drop drop).take take).map (val f)) := by
      intro sums
      induction sums with
      | nil =>
        intro ys _ _ same
        have : ys = [] := List.length_eq_zero_iff.mp same.symm
        subst this
        refine ⟨by simp, fun i take drop => ?_⟩
        simp only [List.zipWith_nil_left, List.drop_nil, List.take_nil, List.map_nil, TowerLaws.evalFrom]
        grind
      | cons u sums inner =>
        intro ys hu hy same
        match ys, same with
        | y :: ys, same =>
          have product := mul_le hp small_a (hy y (by simp))
          have limit := hu u (by simp)
          have head : waddWide u (wmul a y) = u + a * y := by
            rw [wmul_eq hp small small_a (hy y (by simp))]; exact wadd_wide (by omega)
          obtain ⟨tail, value⟩ := inner ys (fun v m => hu v (by simp [m])) (fun v m => hy v (by simp [m]))
            (by simpa using same)
          refine ⟨?_, ?_⟩
          · intro v member
            rw [List.zipWith_cons_cons, head] at member
            rcases List.mem_cons.mp member with rfl | member
            · omega
            · exact tail v member
          · intro i take drop
            rw [List.zipWith_cons_cons, head]
            cases drop with
            | succ drop => simpa only [List.drop_succ_cons] using value i take drop
            | zero =>
              cases take with
              | zero => simp only [List.take_zero, List.map_nil, TowerLaws.evalFrom]; grind
              | succ take =>
                have rest := value (i + 1) take 0
                simp only [List.drop_zero] at rest
                simp only [List.drop_zero, List.take_succ_cons, List.map_cons, TowerLaws.evalFrom, rest, val_add,
                  val_mul]
                grind
    have step := grow sums c.2 hs cy.2 (length.trans cy.1.symm)
    have here : next = List.zipWith (fun sum v => waddWide sum (wmul a v)) sums c.2 := by simp [next, ha]
    obtain ⟨l, b, v⟩ := ih (fun c member => h c (List.mem_cons_of_mem _ member)) (bound + p * p) (by omega) next
      (by rw [here, List.length_zipWith, length, cy.1, Nat.min_self]) (by rw [here]; exact step.1)
    refine ⟨l, b, fun take drop => ?_⟩
    simp only [List.foldl_cons, List.map_cons, LinearReduction.sum] at v ⊢
    rw [show List.zipWith (fun sum v => waddWide sum (wmul (c.1.getD 0 0) v)) sums c.2 = next from rfl]
    rw [v take drop, here, step.2 i take drop, ha, List.getD_cons_zero]
    grind

private theorem eval_split {A : Type} (cells : List A) (h : V) (powers : List Nat) (F : Nat → A → V) (n : Nat) :
    TowerLaws.evalFrom h n (powers.map fun i => LinearReduction.sum (cells.map (F i))) =
      LinearReduction.sum (cells.map fun c => TowerLaws.evalFrom h n (powers.map fun i => F i c)) := by
  induction powers generalizing n with
  | nil =>
    induction cells with
    | nil => rfl
    | cons c cells ih => simp only [List.map_nil, TowerLaws.evalFrom, List.map_cons, LinearReduction.sum] at ih ⊢; grind
  | cons i powers ih =>
    simp only [List.map_cons, TowerLaws.evalFrom, ih]
    have := sum_split cells (fun c => TowerLaws.evalFrom h (n + 1) (powers.map fun i => F i c)) (F i)
      (fun c => F i c * h ^ n + TowerLaws.evalFrom h (n + 1) (powers.map fun i => F i c)) (h ^ n) (fun c _ => by grind)
    rw [this]
    grind

/-- The products of a list of pairs in 128-bit slots. -/
private theorem wide_pairs {k a b : Nat} (hk : k = 2 ∨ k = 3 ∨ k = 4) (hp : 0 < p) (small : p < 2 ^ 31) (g : V)
    {x y : List Nat} (hx : Canonical p (a * k) x) (hy : Canonical p (b * k) y) (ps : List (Nat × Nat))
    (inside : ∀ ij ∈ ps, ij.1 < a ∧ ij.2 < b) (bound : Nat) (fits : bound + ps.length * (4 * (p * p)) < word * word)
    (slots : List Nat) (length : slots.length = 7) (le : ∀ v ∈ slots, v ≤ bound) :
    let out := ps.foldl (fun slots ij => convolveWide (part k x ij.1) (part k y ij.2) slots) slots
    out.length = 7 ∧ (∀ v ∈ out, v ≤ bound + ps.length * (4 * (p * p))) ∧
      slotValue f k g out = slotValue f k g slots + LinearReduction.sum (ps.map (pairValue f k g x y)) := by
  induction ps generalizing bound slots with
  | nil =>
    refine ⟨length, fun v member => ?_, ?_⟩
    · have := le v member; simp only [List.length_nil]; omega
    · simp only [List.foldl_nil, List.map_nil, LinearReduction.sum]; grind
  | cons ij ps ih =>
    rw [List.length_cons, Nat.succ_mul] at fits
    have here := inside ij (List.mem_cons_self ..)
    obtain ⟨length', le', value'⟩ := convolveWide_correct f hk hp small g (bound := bound) (by omega)
      (part_canonical hx here.1) (part_canonical hy here.2) length le
    obtain ⟨l, b, v⟩ := ih (fun ij member => inside ij (List.mem_cons_of_mem _ member)) (bound + 4 * (p * p)) (by omega)
      _ length' le'
    refine ⟨l, fun u member => ?_, ?_⟩
    · have := b u member; rw [List.length_cons, Nat.succ_mul]; omega
    · simp only [List.foldl_cons, List.map_cons, LinearReduction.sum] at v ⊢
      rw [v, value', pairValue]
      grind

omit [NeZero p] in
private theorem pairs_inside {a b power : Nat} : ∀ ij ∈ pairs a b power, ij.1 < a ∧ ij.2 < b := by
  intro ij member
  obtain ⟨i, inside, eq⟩ := List.mem_filterMap.mp member
  split at eq
  · next h => obtain rfl := Option.some.inj eq; exact ⟨List.mem_range.mp inside, h.2⟩
  · cases eq

private theorem pairs_length (a b power : Nat) : (pairs a b power).length ≤ a := by
  have := List.length_filterMap_le (fun i => if i ≤ power ∧
      power - i < b then some (i, power - i) else none) (List.range a)
  rwa [List.length_range] at this

private theorem wideRow_correct {s : Shape} {a b : Nat} (hk : s.k = 2 ∨ s.k = 3 ∨ s.k = 4) (ha : a ≤ 3) (hp : 0 < p)
    (small : p < 2 ^ 31) (g : V) (power : Nat) (cells : List (List Nat × List Nat))
    (hc : ∀ c ∈ cells, Canonical p (a * s.k) c.1 ∧ Canonical p (b * s.k) c.2) (bound : Nat)
    (fits : bound + cells.length * (12 * (p * p)) < word * word) (slots : List Nat) (length : slots.length = 7)
    (le : ∀ v ∈ slots, v ≤ bound) :
    let out := cells.foldl (fun slots c => (pairs a b power).foldl
      (fun slots ij => convolveWide (part s.k c.1 ij.1) (part s.k c.2 ij.2) slots) slots) slots
    out.length = 7 ∧ (∀ v ∈ out, v < word * word) ∧ slotValue f s.k g out = slotValue f s.k g slots +
      LinearReduction.sum (cells.map fun c => LinearReduction.sum ((pairs a b power).map (pairValue f s.k g c.1 c.2))) := by
  induction cells generalizing bound slots with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul, Nat.add_zero] at fits
    refine ⟨length, fun v member => Nat.lt_of_le_of_lt (le v member) fits, ?_⟩
    simp only [List.foldl_nil, List.map_nil, LinearReduction.sum]
    grind
  | cons c cells ih =>
    rw [List.length_cons, Nat.succ_mul] at fits
    have count : (pairs a b power).length * (4 * (p * p)) ≤ 12 * (p * p) := by
      have := Nat.mul_le_mul_right (4 * (p * p)) (Nat.le_trans (pairs_length a b power) ha)
      omega
    have here := hc c (List.mem_cons_self ..)
    obtain ⟨length', le', value'⟩ :=
        wide_pairs f hk hp small g here.1 here.2 (pairs a b power) pairs_inside bound (by omega)
      slots length le
    obtain ⟨l, b', v⟩ := ih (fun c member => hc c (List.mem_cons_of_mem _ member)) (bound + 12 * (p * p)) (by omega) _
      length' fun u member => by have := le' u member; omega
    refine ⟨l, b', ?_⟩
    simp only [List.foldl_cons, List.map_cons, LinearReduction.sum] at v ⊢
    rw [v, value']
    grind

/-- `Shape::sum` returns canonical coefficients with the value of the sum of the products. -/
theorem sum_value {s : Shape} (valid : s.Valid p) (hp : 0 < p) (small : p < 2 ^ 31) {g h : V} {short wide : Nat}
    (model : s.Model f g h wide) (order : short ≤ wide) (fits : s.Fits wide) (cells : List (List Nat × List Nat))
    (few : cells.length < 2 ^ 32)
    (hc : ∀ c ∈ cells, Canonical p (s.degree short) c.1 ∧ Canonical p (s.degree wide) c.2) :
    Canonical p (s.degree wide) (s.sum p short wide cells) ∧
      s.value f g h wide (s.sum p short wide cells) =
        LinearReduction.sum (cells.map fun c => s.value f g h short c.1 * s.value f g h wide c.2) := by
  have room := four_squares small
  have capacity : 0 + cells.length * (12 * (p * p)) < word * word := by
    have : cells.length * (12 * (p * p)) ≤ 2 ^ 32 * (3 * word) := Nat.mul_le_mul (Nat.le_of_lt few) (by omega)
    have : 2 ^ 32 * (3 * word) < word * word := by decide
    omega
  by_cases zero : short = 0
  · subst zero
    have capacity : 0 + cells.length * (p * p) < word * word := by
      have := Nat.mul_le_mul_left cells.length (show p * p ≤ 12 * (p * p) by omega)
      omega
    obtain ⟨length, bounded, value⟩ := scaledSum_correct f hp small (s.degree wide) cells hc 0 capacity
      (List.replicate (s.degree wide) 0) (by simp) (by simp) g 0
    have eq : s.sum p 0 wide cells = (cells.foldl (fun sums cell =>
        List.zipWith (fun sum v => waddWide sum (wmul (cell.1.getD 0 0) v)) sums cell.2)
        (List.replicate (s.degree wide) 0)).map (reduceWide p) := by
      simp only [Shape.sum, ite_true]
    rw [eq]
    generalize cells.foldl (fun sums cell =>
        List.zipWith (fun sum v => waddWide sum (wmul (cell.1.getD 0 0) v)) sums cell.2)
        (List.replicate (s.degree wide) 0) = out at length bounded value
    refine ⟨⟨by rw [List.length_map, length], ?_⟩, ?_⟩
    · intro v member
      obtain ⟨u, inside, rfl⟩ := List.mem_map.mp member
      rw [reduceWide_eq hp small (bounded u inside)]
      exact Nat.mod_lt _ hp
    have each (take drop : Nat) :
        TowerLaws.evalFrom g 0 ((((out.map (reduceWide p)).drop drop).take take).map (val f)) =
          LinearReduction.sum (cells.map fun c =>
            val f (c.1.getD 0 0) * TowerLaws.evalFrom g 0 (((c.2.drop drop).take take).map (val f))) := by
      rw [← List.map_drop, ← List.map_take, wide_eval f hp small g 0 (fun v member =>
        bounded v (List.mem_of_mem_drop (List.mem_of_mem_take member))), value take drop, List.drop_replicate,
        List.take_replicate, zeros_eval]
      grind
    by_cases base : wide = 0
    · subst base
      have head {xs : List Nat} (hx : xs.length = 1) :
          val f (xs.getD 0 0) = TowerLaws.evalFrom g 0 (((xs.drop 0).take 1).map (val f)) := by
        match xs, hx with
        | [a], _ =>
          simp only [List.getD_cons_zero, List.drop_zero, List.take, List.map_cons, List.map_nil, TowerLaws.evalFrom]
          grind
      simp only [Shape.value, ite_true]
      rw [head (by rw [List.length_map, length]; rfl), each 1 0]
      congr 1
      apply List.map_congr_left
      intro c member
      rw [← head (hc c member).2.1]
    · rw [part_value f g h (by omega)]
      have rows (i : Nat) : poly f g (part s.k (out.map (reduceWide p)) i) =
          LinearReduction.sum (cells.map fun c => val f (c.1.getD 0 0) * poly f g (part s.k c.2 i)) :=
              each s.k (i * s.k)
      simp only [rows]
      rw [eval_split cells h _ fun i c => val f (c.1.getD 0 0) * poly f g (part s.k c.2 i)]
      congr 1
      apply List.map_congr_left
      intro c _
      rw [part_value f g h (level := wide) (by omega)]
      simp only [Shape.value, ite_true]
      have out (is : List Nat) (n : Nat) :
          TowerLaws.evalFrom h n (is.map fun i => val f (c.1.getD 0 0) * poly f g (part s.k c.2 i)) =
            val f (c.1.getD 0 0) * TowerLaws.evalFrom h n (is.map fun i => poly f g (part s.k c.2 i)) := by
        induction is generalizing n with
        | nil => simp only [List.map_nil, TowerLaws.evalFrom]; grind
        | cons i is ih => simp only [List.map_cons, TowerLaws.evalFrom, ih]; grind
      exact out _ 0
  · obtain ⟨shape, levels⟩ := rows_shape valid (by omega) order fits
    have first := model.first (by omega)
    have fitsShort : s.Fits short := by unfold Shape.Fits at fits ⊢; omega
    rw [(parts_rows (by omega) fitsShort).1] at hc
    have hc : ∀ c ∈ cells, Canonical p (s.parts short * s.k) c.1 ∧ Canonical p (s.parts wide * s.k) c.2 := by
      rw [← (parts_rows (by omega) fits).1]; exact hc
    have few_parts : s.parts short ≤ 3 := by unfold Rows at shape; omega
    have row (power : Nat) := wideRow_correct f (b :=
        s.parts wide) valid.k few_parts hp small g power cells hc 0 capacity zeros rfl
      fun v member => by rw [List.eq_of_mem_replicate member]; omega
    have square : p ≤ p * p := Nat.le_mul_of_pos_left _ hp
    have reduced (power : Nat) : Slots p s.k ((s.wideRow (s.parts short) (s.parts wide) cells power).map (reduceWide p)) ∧
        slotValue f s.k g ((s.wideRow (s.parts short) (s.parts wide) cells power).map (reduceWide p)) =
          LinearReduction.sum (cells.map fun c =>
            LinearReduction.sum ((pairs (s.parts short) (s.parts wide) power).map (pairValue f s.k g c.1 c.2))) := by
      obtain ⟨length, bounded, value⟩ := row power
      change (s.wideRow (s.parts short) (s.parts wide) cells power).length = 7 at length
      change ∀ v ∈ s.wideRow (s.parts short) (s.parts wide) cells power, v < word * word at bounded
      change slotValue f s.k g (s.wideRow (s.parts short) (s.parts wide) cells power) = _ at value
      have less : ∀ v ∈ (s.wideRow (s.parts short) (s.parts wide) cells power).map (reduceWide p), v < p := by
        intro v member
        obtain ⟨u, inside, rfl⟩ := List.mem_map.mp member
        rw [reduceWide_eq hp small (bounded u inside)]
        exact Nat.mod_lt _ hp
      refine ⟨⟨by rw [List.length_map, length], fun v member => by have := less v member; omega, fun j _ => ?_⟩, ?_⟩
      · rw [List.getD_eq_getElem?_getD]
        cases at_j : ((s.wideRow (s.parts short) (s.parts wide) cells power).map (reduceWide p))[j]? with
        | none => simp
        | some v => have := less v (List.mem_of_getElem? at_j); simp only [Option.getD_some]; omega
      · rw [slotValue, poly, ← List.map_take,
          wide_eval f hp small g 0 fun v member => bounded v (List.mem_of_mem_take member)]
        refine Eq.trans value ?_
        rw [zeros_value]
        grind
    have eq : s.sum p short wide cells = s.join p ((List.range (s.parts short + s.parts wide - 1)).map fun power =>
        foldFirst p s.k s.r₁ ((s.wideRow (s.parts short) (s.parts wide) cells power).map (reduceWide p))) := by
      simp only [Shape.sum, zero, ite_false]
    obtain ⟨canonical, value⟩ := join_value f valid hp small model levels
      (fun power => foldFirst p s.k s.r₁ ((s.wideRow (s.parts short) (s.parts wide) cells power).map (reduceWide p)))
      fun i _ => (foldFirst_correct f valid.k hp small valid.r₁ g first (reduced i).1).1
    rw [eq]
    refine ⟨canonical, ?_⟩
    rw [value]
    have rows : ∀ i, poly f g (foldFirst p s.k s.r₁ ((s.wideRow (s.parts short) (s.parts wide) cells i).map (reduceWide p))) =
        LinearReduction.sum (cells.map fun c =>
          LinearReduction.sum ((pairs (s.parts short) (s.parts wide) i).map (pairValue f s.k g c.1 c.2))) := fun i => by
      rw [(foldFirst_correct f valid.k hp small valid.r₁ g first (reduced i).1).2, (reduced i).2]
    simp only [rows]
    rw [eval_split cells h _ fun i c =>
      LinearReduction.sum ((pairs (s.parts short) (s.parts wide) i).map (pairValue f s.k g c.1 c.2))]
    congr 1
    apply List.map_congr_left
    intro c _
    rw [part_value f g h (by omega), part_value f g h (by omega), ← pairs_value shape]
    rfl

end First

/-! ## The generic tower -/

section Generic

variable (p : Nat) [NeZero p]

/-- The first level of a tower: `x ^ k = r₁`. -/
def Shape.first (s : Shape) : Tower (Fin p) :=
  .step .base ([Fin.ofNat p s.r₁] :: List.replicate (s.k - 1) [0])

/-- The levels of a tower. The second one is `y ^ m = r₂`. -/
def Shape.tower (s : Shape) : Nat → Tower (Fin p)
  | 0 => .base
  | 1 => s.first p
  | _ => .step (s.first p) (s.r₂.map (Fin.ofNat p) :: List.replicate (s.m - 1) (List.replicate s.k 0))

/-- The element of a level with the given coefficients, followed by zeros. -/
def Shape.element (s : Shape) (level : Nat) (cs : List Nat) : List (Fin p) :=
  (List.range (s.degree level)).map fun j => Fin.ofNat p (cs.getD j 0)

variable {p} {s : Shape}

private theorem positive : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)

theorem first_width (valid : s.Valid p) : (s.first p).width = s.k := by
  have : 2 ≤ s.k := by have := valid.k; omega
  simp only [Shape.first, Tower.width, List.length_cons, List.length_replicate]
  omega

theorem tower_width (valid : s.Valid p) (level : Nat) : (s.tower p level).width = s.degree level := by
  match level with
  | 0 => rfl
  | 1 => exact first_width valid
  | level + 2 =>
    have := valid.m
    simp only [Shape.tower, Tower.width, first_width valid, List.length_cons, List.length_replicate, Shape.degree]
    rw [Nat.sub_add_cancel this]

theorem tower_valid (valid : s.Valid p) {level : Nat} (fits : s.Fits level) : (s.tower p level).Valid := by
  have first : (s.first p).Valid := by
    have := valid.k
    refine ⟨trivial, ?_, ?_, ?_⟩
    · simp only [List.length_cons, List.length_replicate]; omega
    · simp only [List.length_cons, List.length_replicate]; omega
    · intro c member
      rcases List.mem_cons.mp member with rfl | member
      · rfl
      · rw [List.eq_of_mem_replicate member]; rfl
  match level with
  | 0 => trivial
  | 1 => exact first
  | level + 2 =>
    have : 2 ≤ s.m ∧ s.m ≤ 3 := by unfold Shape.Fits at fits; omega
    refine ⟨first, ?_, ?_, ?_⟩
    · simp only [List.length_cons, List.length_replicate]; omega
    · simp only [List.length_cons, List.length_replicate]; omega
    · intro c member
      rw [first_width valid]
      rcases List.mem_cons.mp member with rfl | member
      · rw [List.length_map, valid.r₂.1]
      · rw [List.eq_of_mem_replicate member, List.length_replicate]

theorem element_length (valid : s.Valid p) (level : Nat) (cs : List Nat) :
    (s.element p level cs).length = (s.tower p level).width := by
  rw [tower_width valid, Shape.element, List.length_map, List.length_range]

/-- The element as a value of the generic tower. -/
def Shape.lift (s : Shape) (valid : s.Valid p) (level : Nat) (cs : List Nat) : (s.tower p level).Element :=
  ⟨s.element p level cs, element_length valid level cs⟩

omit [NeZero p] in
private theorem degree_le (valid : s.Valid p) {a b : Nat} (h : a ≤ b) : s.degree a ≤ s.degree b := by
  have : 2 ≤ s.k := by have := valid.k; omega
  have : s.k ≤ s.m * s.k := Nat.le_mul_of_pos_left _ valid.m
  match a, b with
  | 0, 0 => exact Nat.le_refl _
  | 0, 1 => simp only [Shape.degree]; omega
  | 0, b + 2 => simp only [Shape.degree]; omega
  | 1, 0 => omega
  | 1, 1 => exact Nat.le_refl _
  | 1, b + 2 => simp only [Shape.degree]; omega
  | a + 2, 0 => omega
  | a + 2, 1 => omega
  | a + 2, b + 2 => exact Nat.le_refl _

private theorem element_eq {level : Nat} {cs : List Nat} (h : cs.length ≤ s.degree level) :
    s.element p level cs = cs.map (Fin.ofNat p) ++ List.replicate (s.degree level - cs.length) 0 := by
  apply List.ext_getElem
  · simp only [Shape.element, List.length_map, List.length_range, List.length_append, List.length_replicate]; omega
  · intro j hj _
    simp only [Shape.element, List.getElem_map, List.getElem_range, List.getElem_append, List.length_map]
    split
    · next inside => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some]
    · next outside =>
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none, List.getElem_replicate]
      rfl

private theorem tower_prefix {a b : Nat} (h : a ≤ b) : (s.tower p a).IsPrefix (s.tower p b) := by
  match a, b with
  | 0, 0 => exact .refl
  | 0, 1 => exact .step .refl
  | 0, b + 2 => exact .step (.step .refl)
  | 1, 0 => omega
  | 1, 1 => exact .refl
  | 1, b + 2 => exact .step .refl
  | a + 2, 0 => omega
  | a + 2, 1 => omega
  | a + 2, b + 2 => exact .refl

section Evaluation

variable {V : Type} [Lean.Grind.CommRing V] (f : RingMap (Fin p) V) (x : Nat → V)

private theorem first_eval (valid : s.Valid p) {cs : List Nat} (h : cs.length = s.k) :
    (s.first p).eval f x (cs.map (Fin.ofNat p)) = poly f (x 0) cs := by
  rcases valid.k with hk | hk | hk
  · rw [hk] at h
    obtain ⟨a, b, rfl⟩ := two h
    simp [Shape.first, Tower.eval, Tower.width, Tower.depth, blocks, poly, val, hk]
  · rw [hk] at h
    obtain ⟨a, b, c, rfl⟩ := three h
    simp [Shape.first, Tower.eval, Tower.width, Tower.depth, blocks, poly, val, hk]
  · rw [hk] at h
    obtain ⟨a, b, c, d, rfl⟩ := four h
    simp [Shape.first, Tower.eval, Tower.width, Tower.depth, blocks, poly, val, hk]

private theorem blocks_parts (k n : Nat) (cs : List Nat) :
    blocks k n (cs.map (Fin.ofNat p)) = (List.range n).map fun i => (part k cs i).map (Fin.ofNat p) := by
  induction n generalizing cs with
  | zero => rfl
  | succ n ih =>
    rw [blocks, ← List.map_take, ← List.map_drop, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp only [part, Nat.zero_mul, List.drop_zero]
    · apply List.map_congr_left
      intro i _
      simp only [Function.comp, part, List.drop_drop, Nat.succ_mul, Nat.add_comm]

theorem tower_eval (valid : s.Valid p) (level : Nat) {cs : List Nat} (h : cs.length = s.degree level) :
    (s.tower p level).eval f x (cs.map (Fin.ofNat p)) = s.value f (x 0) (x 1) level cs := by
  match level with
  | 0 =>
    match cs, h with
    | [a], _ => rfl
  | 1 =>
    have whole : part s.k cs 0 = cs := by
      simp only [part, Nat.zero_mul, List.drop_zero]
      exact List.take_of_length_le (Nat.le_of_eq h)
    refine (first_eval f x valid h).trans ?_
    simp only [Shape.value, Shape.parts, Nat.one_ne_zero, ite_true, ite_false, List.range_succ, List.range_zero,
        List.nil_append,
      List.map_cons, List.map_nil, whole, TowerLaws.evalFrom]
    grind
  | level + 2 =>
    have whole : cs.length = s.m * s.k := h
    have count : List.length (s.r₂.map (Fin.ofNat p) :: List.replicate (s.m - 1) (List.replicate s.k (0 : Fin p))) =
        s.m := by
      have := valid.m
      simp only [List.length_cons, List.length_replicate]; omega
    rw [part_value f (x 0) (x 1) (level := level + 2) (by omega)]
    simp only [Shape.tower, Tower.eval, count, first_width valid, blocks_parts, List.map_map]
    have parts : s.parts (level + 2) = s.m := by simp [Shape.parts]
    have depth : (s.first p).depth = 1 := rfl
    rw [parts, depth]
    congr 1
    apply List.map_congr_left
    intro i member
    have : (i + 1) * s.k ≤ s.m * s.k := Nat.mul_le_mul_right _ (List.mem_range.mp member)
    rw [Nat.succ_mul] at this
    exact first_eval f x valid (by rw [part, List.length_take, List.length_drop]; omega)

theorem lift_eval (valid : s.Valid p) {level top : Nat} (le : level ≤ top) (fits : s.Fits top) {cs : List Nat}
    (h : cs.length = s.degree level) :
    (s.tower p top).eval f x (s.lift valid top cs).val = s.value f (x 0) (x 1) level cs := by
  have pad := (tower_prefix (s := s) (p := p) le).eval_pad (tower_valid valid fits) f x
    (xs := cs.map (Fin.ofNat p)) (by rw [List.length_map, h, tower_width valid])
  rw [tower_width valid, tower_width valid, ← h] at pad
  change (s.tower p top).eval f x (s.element p top cs) = _
  rw [element_eq (h ▸ degree_le valid le), pad, tower_eval f x valid level h]

private theorem eval_zeros (t : V) (n i : Nat) : TowerLaws.evalFrom t i (List.replicate n (0 : V)) = 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, TowerLaws.evalFrom, ih]; grind

theorem model_of_realizes (valid : s.Valid p) {level : Nat} (h : (s.tower p level).Realizes f x) :
    s.Model f (x 0) (x 1) level := by
  have first : (s.first p).Realizes f x → x 0 ^ s.k = val f s.r₁ := by
    intro realizes
    have relation := realizes.2
    have count : (s.k - 1) + 1 = s.k := by have := valid.k; omega
    simp only [List.length_cons, List.length_replicate, count, Tower.depth, List.map_cons, List.map_replicate,
      TowerLaws.evalFrom, Tower.eval, List.headD_cons, f.map_zero, eval_zeros] at relation
    rw [relation, val]
    grind
  match level with
  | 0 => exact ⟨by omega, by omega⟩
  | 1 => exact ⟨fun _ => first h, by omega⟩
  | level + 2 =>
    refine ⟨fun _ => first h.1, fun _ => ?_⟩
    have relation := h.2
    have zero : (s.first p).eval f x (List.replicate s.k 0) = 0 := by
      have := first_eval f x valid (cs := List.replicate s.k 0) List.length_replicate
      rw [List.map_replicate] at this
      exact this.trans (zeros_eval f (x 0) 0 s.k)
    have count : (s.m - 1) + 1 = s.m := Nat.sub_add_cancel valid.m
    have depth : (s.first p).depth = 1 := rfl
    simp only [List.length_cons, List.length_replicate, count, List.map_cons, List.map_replicate, TowerLaws.evalFrom,
      first_eval f x valid valid.r₂.1, zero, eval_zeros, depth] at relation
    rw [relation]
    grind

end Evaluation

private theorem values {cs : List Nat} (h : ∀ c ∈ cs, c < p) : (cs.map (Fin.ofNat p)).map Fin.val = cs := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id cs]
  apply List.map_congr_left
  intro c member
  exact Nat.mod_eq_of_lt (h c member)

/-- Canonical coefficients are those of an element that has the same value in every model. -/
private theorem eq_of_models (valid : s.Valid p) {level : Nat} (fits : s.Fits level) {out : List Nat}
    (canonical : Canonical p (s.degree level) out) (target : (s.tower p level).Element)
    (same : ∀ (V : Type) [Lean.Grind.CommRing V] (f : RingMap (Fin p) V) (g : Nat → V), (s.tower p level).Realizes f g →
      s.value f (g 0) (g 1) level out = (s.tower p level).eval f g target.val) :
    out = target.val.map Fin.val := by
  have eq : out.map (Fin.ofNat p) = target.val := by
    refine Tower.eq_of_eval_eq _ (tower_valid valid fits) (by rw [List.length_map, canonical.1, tower_width valid])
      target.property ?_
    intro V _ f g realizes
    rw [tower_eval f g valid level canonical.1, same V f g realizes]
  rw [← eq, values canonical.2]

/-- The map to the zero ring, where every relation holds. -/
private def zeroMap : RingMap (Fin p) (Fin 1) where
  toFun _ := 0
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_neg _ := rfl

private theorem zeroModel (level : Nat) : s.Model (zeroMap (p := p)) 0 0 level :=
  ⟨fun _ => Subsingleton.elim .., fun _ => Subsingleton.elim ..⟩

/-- **A product has the coefficients of the generic product, for operands of any two levels.** -/
theorem product_eq (valid : s.Valid p) (small : p < 2 ^ 31) {lx ly : Nat} (fits : s.Fits (max lx ly))
    {x y : List Nat} (hx : Canonical p (s.degree lx) x) (hy : Canonical p (s.degree ly) y) :
    s.product p lx ly x y = ((s.tower p (max lx ly)).multiply (tower_valid valid fits) (s.lift valid _ x)
      (s.lift valid _ y)).val.map Fin.val := by
  generalize top : max lx ly = level at fits ⊢
  unfold Shape.product
  split
  · next order =>
    obtain rfl : level = ly := by omega
    refine eq_of_models valid fits (mul_value zeroMap valid positive small (zeroModel _) order fits hx hy).1 _ ?_
    intro V _ f g realizes
    rw [(mul_value f valid positive small (model_of_realizes f g valid realizes) order fits hx hy).2,
      Tower.eval_multiply _ _ _ _ f g realizes, lift_eval f g valid order fits hx.1,
      lift_eval f g valid (Nat.le_refl _) fits hy.1]
  · next order =>
    obtain rfl : level = lx := by omega
    have order : ly ≤ level := by omega
    refine eq_of_models valid fits (mul_value zeroMap valid positive small (zeroModel _) order fits hy hx).1 _ ?_
    intro V _ f g realizes
    rw [(mul_value f valid positive small (model_of_realizes f g valid realizes) order fits hy hx).2,
      Tower.eval_multiply _ _ _ _ f g realizes, lift_eval f g valid order fits hy.1,
      lift_eval f g valid (Nat.le_refl _) fits hx.1]
    grind

/-- A sum of products with the generic operations. -/
def sumOfProducts {t : Tower (Fin p)} (h : t.Valid) : List (t.Element × t.Element) → t.Element
  | [] => t.zeroElement
  | c :: cells => t.addElement (t.multiply h c.1 c.2) (sumOfProducts h cells)

private theorem eval_sumOfProducts {V : Type} [Lean.Grind.CommRing V] {t : Tower (Fin p)} (h : t.Valid)
    (f : RingMap (Fin p) V) (g : Nat → V) (realizes : t.Realizes f g) (cells : List (t.Element × t.Element)) :
    t.eval f g (sumOfProducts h cells).val =
      LinearReduction.sum (cells.map fun c => t.eval f g c.1.val * t.eval f g c.2.val) := by
  induction cells with
  | nil => exact Tower.eval_zeroElement t f g
  | cons c cells ih =>
    rw [sumOfProducts, Tower.eval_addElement, Tower.eval_multiply _ _ _ _ f g realizes, ih]
    rfl

/-- **A sum of products, reduced once, has the coefficients of the generic products and additions.** -/
theorem productSum_eq (valid : s.Valid p) (small : p < 2 ^ 31) {lx ly : Nat} (fits : s.Fits (max lx ly))
    (cells : List (List Nat × List Nat)) (few : cells.length < 2 ^ 32)
    (hc : ∀ c ∈ cells, Canonical p (s.degree lx) c.1 ∧ Canonical p (s.degree ly) c.2) :
    s.productSum p lx ly cells = (sumOfProducts (tower_valid valid fits)
      (cells.map fun c => (s.lift valid _ c.1, s.lift valid _ c.2))).val.map Fin.val := by
  generalize top : max lx ly = level at fits ⊢
  unfold Shape.productSum
  split
  · next order =>
    obtain rfl : level = ly := by omega
    refine eq_of_models valid fits (sum_value zeroMap valid positive small (zeroModel _) order fits cells few hc).1 _ ?_
    intro V _ f g realizes
    rw [(sum_value f valid positive small (model_of_realizes f g valid realizes) order fits cells few hc).2,
      eval_sumOfProducts _ f g realizes, List.map_map]
    congr 1
    apply List.map_congr_left
    intro c member
    simp only [Function.comp, lift_eval f g valid order fits (hc c member).1.1,
      lift_eval f g valid (Nat.le_refl _) fits (hc c member).2.1]
  · next order =>
    obtain rfl : level = lx := by omega
    have order : ly ≤ level := by omega
    have few' : (cells.map Prod.swap).length < 2 ^ 32 := by rw [List.length_map]; exact few
    have hc' : ∀ c ∈ cells.map Prod.swap, Canonical p (s.degree ly) c.1 ∧ Canonical p (s.degree level) c.2 := by
      intro c member
      obtain ⟨d, inside, rfl⟩ := List.mem_map.mp member
      exact ⟨(hc d inside).2, (hc d inside).1⟩
    refine eq_of_models valid fits (sum_value zeroMap valid positive small (zeroModel _) order fits _ few' hc').1 _ ?_
    intro V _ f g realizes
    rw [(sum_value f valid positive small (model_of_realizes f g valid realizes) order fits _ few' hc').2,
      eval_sumOfProducts _ f g realizes, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro c member
    simp only [Function.comp, Prod.swap, lift_eval f g valid order fits (hc c member).2.1,
      lift_eval f g valid (Nat.le_refl _) fits (hc c member).1.1]
    grind

private theorem coefficient_lt {k : Nat} {cs : List Nat} (h : Canonical p k cs) (j : Nat) : cs.getD j 0 < p := by
  rw [List.getD_eq_getElem?_getD]
  cases at_j : cs[j]? with
  | none => exact positive
  | some c => exact h.2 c (List.mem_of_getElem? at_j)

omit [NeZero p] in
private theorem degree_max (valid : s.Valid p) (lx ly : Nat) :
    max (s.degree lx) (s.degree ly) = s.degree (max lx ly) := by
  rcases Nat.le_total lx ly with h | h
  · rw [Nat.max_eq_right h, Nat.max_eq_right (degree_le valid h)]
  · rw [Nat.max_eq_left h, Nat.max_eq_left (degree_le valid h)]

private theorem addSub_eq (valid : s.Valid p) (op : Nat → Nat → Nat) (generic : Fin p → Fin p → Fin p)
    (same : ∀ a b, a < p → b < p → op a b = (generic (Fin.ofNat p a) (Fin.ofNat p b)).val) {lx ly : Nat}
      {x y : List Nat}
    (hx : Canonical p (s.degree lx) x) (hy : Canonical p (s.degree ly) y) :
    s.addSub op lx ly x y =
      (List.zipWith generic (s.element p (max lx ly) x) (s.element p (max lx ly) y)).map Fin.val := by
  rw [Shape.addSub, degree_max valid, Shape.element, Shape.element, List.zipWith_map, List.zipWith_self, List.map_map]
  apply List.map_congr_left
  intro j _
  exact same _ _ (coefficient_lt hx j) (coefficient_lt hy j)

/-- **Sums and differences have the coefficients of the generic operations.** -/
theorem add_eq (valid : s.Valid p) (small : p < 2 ^ 31) {lx ly : Nat} {x y : List Nat}
    (hx : Canonical p (s.degree lx) x) (hy : Canonical p (s.degree ly) y) :
    s.addSub (madd p) lx ly x y =
      ((s.tower p (max lx ly)).addElement (s.lift valid _ x) (s.lift valid _ y)).val.map Fin.val := by
  refine addSub_eq valid _ (· + ·) (fun a b ha hb => ?_) hx hy
  have sum : wadd a b = a + b := Nat.mod_eq_of_lt (by unfold word; omega)
  unfold madd
  rw [sum, WordKernel.add_eq small ha hb]
  simp [Fin.val_add]

theorem sub_eq (valid : s.Valid p) (small : p < 2 ^ 31) {lx ly : Nat} {x y : List Nat}
    (hx : Canonical p (s.degree lx) x) (hy : Canonical p (s.degree ly) y) :
    s.addSub (msub p) lx ly x y =
      ((s.tower p (max lx ly)).subElement (s.lift valid _ x) (s.lift valid _ y)).val.map Fin.val := by
  refine addSub_eq valid _ (· - ·) (fun a b ha hb => ?_) hx hy
  unfold msub wadd
  rw [WordKernel.sub_eq small ha hb]
  simp only [Fin.sub_def, Fin.ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  congr 1
  omega

/-! ## Selection -/

/-- The sparse relation of a level: `x ^ degree` is the sum of the terms, each a power and its coefficient. -/
abbrev Level := Nat × List (Nat × List Nat)

/-- The coefficients of all powers. -/
def dense (width : Nat) (level : Level) : List (List Nat) :=
  (List.range level.1).map fun i => (level.2.lookup i).getD (List.replicate width 0)

/-- The tower that a list of levels describes. -/
def towerOf (p : Nat) [NeZero p] (levels : List Level) : Tower (Fin p) :=
  levels.foldl (fun lower level => .step lower ((dense lower.width level).map (·.map (Fin.ofNat p)))) .base

/-- The coefficients of the relations are canonical. -/
def CanonicalLevels (p : Nat) : Nat → List Level → Prop
  | _, [] => True
  | width, level :: levels => (∀ term ∈ level.2, Canonical p width term.2) ∧ CanonicalLevels p (level.1 * width) levels

/-- `is_constant`. -/
def isConstant : List (Nat × List Nat) → Bool
  | [] => true
  | [(power, _)] => power == 0
  | _ => false

/-- `constant`. -/
def constant (width : Nat) : List (Nat × List Nat) → List Nat
  | [] => List.replicate width 0
  | (_, value) :: _ => value

/-- `Shape::new`. -/
def Shape.new (k m : Nat) (first r₂ : List Nat) : Shape := ⟨k, m, first.getD 0 0, r₂, (r₂.drop 1).all (· == 0)⟩

/-- `Word::recognize`. -/
def recognize (p : Nat) (levels : List Level) : Option Shape :=
  if p ≤ 2 ^ 24 ∨ 2 ^ 31 ≤ p then none
  else if levels.all fun level => isConstant level.2 then
    match levels with
    | [] => some (.new 2 1 [0] (List.replicate 2 0))
    | [(2, first)] => some (.new 2 1 (constant 1 first) (List.replicate 2 0))
    | [(3, first)] => some (.new 3 1 (constant 1 first) (List.replicate 3 0))
    | [(4, first)] => some (.new 4 1 (constant 1 first) (List.replicate 4 0))
    | [(2, first), (2, second)] => some (.new 2 2 (constant 1 first) (constant 2 second))
    | [(3, first), (2, second)] => some (.new 3 2 (constant 1 first) (constant 3 second))
    | [(2, first), (3, second)] => some (.new 2 3 (constant 1 first) (constant 2 second))
    | _ => none
  else none

private theorem constant_correct {width : Nat} {terms : List (Nat × List Nat)} (h : isConstant terms = true)
    (canonical : ∀ term ∈ terms, Canonical p width term.2) :
    Canonical p width (constant width terms) ∧
      ∀ degree, dense width (degree + 1,
          terms) = constant width terms :: List.replicate degree (List.replicate width 0) := by
  match terms, h with
  | [], _ =>
    refine ⟨⟨List.length_replicate, fun c member => by rw [List.eq_of_mem_replicate member]; exact positive⟩, ?_⟩
    intro degree
    simp only [dense, constant, List.lookup, Option.getD_none, List.map_const', List.length_range, List.replicate_succ]
  | [(power, value)], h =>
    obtain rfl : power = 0 := by simpa [isConstant] using h
    refine ⟨canonical (0, value) (List.mem_singleton.mpr rfl), ?_⟩
    intro degree
    simp only [dense, constant, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    rw [List.eq_replicate_iff]
    refine ⟨by simp, ?_⟩
    intro b member
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    simp [Function.comp, List.lookup]

omit [NeZero p] in
private theorem single {r : List Nat} (h : Canonical p 1 r) : ∃ a, r = [a] ∧ a < p := by
  match r, h with
  | [a], h => exact ⟨a, rfl, h.2 a (by simp)⟩

omit [NeZero p] in
private theorem new_valid {k m : Nat} {first r₂ : List Nat} (hk : k = 2 ∨ k = 3 ∨ k = 4) (hm : 1 ≤ m)
    (hf : Canonical p 1 first) (hr : Canonical p k r₂) : (Shape.new k m first r₂).Valid p := by
  obtain ⟨a, rfl, ha⟩ := single hf
  refine ⟨hk, hm, ha, hr, fun plain j hj => ?_⟩
  have all : ∀ v ∈ r₂.drop 1, v = 0 := by simpa [Shape.new] using plain
  change r₂.getD j 0 = 0
  rw [List.getD_eq_getElem?_getD]
  cases at_j : r₂[j]? with
  | none => rfl
  | some v =>
    refine all v (List.mem_of_getElem? (i := j - 1) ?_)
    rw [List.getElem?_drop, show 1 + (j - 1) = j by omega, at_j]

private theorem first_tower {k m : Nat} {terms : List (Nat × List Nat)} {r₂ : List Nat} (h : isConstant terms = true)
    (canonical : ∀ term ∈ terms, Canonical p 1 term.2) :
    towerOf p [(k + 1, terms)] = (Shape.new (k + 1) m (constant 1 terms) r₂).first p := by
  obtain ⟨cr, shape⟩ := constant_correct h canonical
  obtain ⟨a, eq, _⟩ := single cr
  simp only [towerOf, List.foldl_cons, List.foldl_nil, Tower.width, shape, eq, Shape.first, Shape.new, List.map_cons,
    List.map_nil, List.map_replicate, Nat.add_sub_cancel, List.replicate_one, List.getD_cons_zero]
  rfl

private theorem second_tower {k m : Nat} {first second : List (Nat × List Nat)} (h : isConstant first = true)
    (canonical : ∀ term ∈ first, Canonical p 1 term.2) (h₂ : isConstant second = true)
    (canonical₂ : ∀ term ∈ second, Canonical p (k + 1) term.2) :
    towerOf p [(k + 1, first), (m + 1, second)] =
      (Shape.new (k + 1) (m + 1) (constant 1 first) (constant (k + 1) second)).tower p 2 := by
  have width : ((Shape.new (k + 1) (m + 1) (constant 1 first) (constant (k + 1) second)).first p).width = k + 1 := by
    simp [Shape.first, Shape.new, Tower.width]
  have split : towerOf p [(k + 1, first), (m + 1, second)] = .step (towerOf p [(k + 1, first)])
      ((dense (towerOf p [(k + 1, first)]).width (m + 1, second)).map (·.map (Fin.ofNat p))) := rfl
  rw [split, first_tower (m := m + 1) (r₂ := constant (k + 1) second) h canonical, width,
      (constant_correct h₂ canonical₂).2 m]
  simp only [Shape.tower, List.map_cons, List.map_replicate, Shape.new, Nat.add_sub_cancel]
  rfl

/-- **The kernels are used for moduli between `2^24` and `2^31`, and for the tower that the levels describe.** -/
theorem recognize_correct {levels : List Level} (h : recognize p levels =
    some s) (canonical : CanonicalLevels p 1 levels) :
    2 ^ 24 < p ∧ p < 2 ^ 31 ∧ s.Valid p ∧ s.Fits levels.length ∧
      ∀ level ≤ levels.length, s.tower p level = towerOf p (levels.take level) := by
  unfold recognize at h
  split at h
  · cases h
  · next range =>
    refine ⟨by omega, by omega, ?_⟩
    have zeros (n : Nat) : Canonical p n (List.replicate n 0) :=
      ⟨List.length_replicate, fun c member => by rw [List.eq_of_mem_replicate member]; exact positive⟩
    split at h
    · next all =>
      have one {k : Nat} {first : List (Nat × List Nat)} (hk : k + 1 = 2 ∨ k + 1 = 3 ∨ k + 1 = 4)
          (c : isConstant first = true) (h : CanonicalLevels p 1 [(k + 1, first)]) :
          let s := Shape.new (k + 1) 1 (constant 1 first) (List.replicate (k + 1) 0)
          s.Valid p ∧ s.Fits 1 ∧ ∀ level ≤ 1, s.tower p level = towerOf p ([(k + 1, first)].take level) := by
        refine ⟨new_valid hk (Nat.le_refl _) (constant_correct c h.1).1 (zeros _), .inl (Nat.le_refl _), ?_⟩
        intro level le
        match level, le with
        | 0, _ => rfl
        | 1, _ => exact (first_tower c h.1).symm
        | level + 2, le => omega
      have two {k m : Nat} {first second : List (Nat × List Nat)}
          (hk : (k + 1 = 2 ∧ m + 1 = 2) ∨ (k + 1 = 3 ∧ m + 1 = 2) ∨ (k + 1 = 2 ∧ m + 1 = 3))
          (c : isConstant first = true) (c₂ : isConstant second = true)
          (h : CanonicalLevels p 1 [(k + 1, first), (m + 1, second)]) :
          let s := Shape.new (k + 1) (m + 1) (constant 1 first) (constant (k + 1) second)
          s.Valid p ∧ s.Fits 2 ∧ ∀ level ≤ 2, s.tower p level = towerOf p ([(k + 1, first),
              (m + 1, second)].take level) := by
        have h₂ : ∀ term ∈ second, Canonical p (k + 1) term.2 := by have := h.2.1; rwa [Nat.mul_one] at this
        refine ⟨new_valid (by omega) (by omega) (constant_correct c h.1).1 (constant_correct c₂ h₂).1, .inr ⟨rfl, hk⟩,
            ?_⟩
        intro level le
        match level, le with
        | 0, _ => rfl
        | 1, _ => exact (first_tower c h.1).symm
        | 2, _ => exact (second_tower c h.1 c₂ h₂).symm
        | level + 3, le => omega
      split at h <;> first
        | (obtain rfl := Option.some.inj h
           simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at all
           first
             | exact one (by omega) all canonical
             | exact two (by omega) all.1 all.2 canonical
             | (refine ⟨new_valid (.inl rfl) (Nat.le_refl _) (zeros 1) (zeros 2), .inl (Nat.zero_le _), ?_⟩
                intro level le
                obtain rfl : level = 0 := by simpa using le
                rfl))
        | cases h
    · cases h

/-- The extension fields of Stwo, RISC Zero and SP1, and towers of degree 6 over the same moduli. -/
example : [
    (2 ^ 31 - 1, [(2, [(0, [2 ^ 31 - 2])]), (2, [(0, [2, 1])])]),
    (15 * 2 ^ 27 + 1, [(4, [(0, [15 * 2 ^ 27 - 10])])]),
    (127 * 2 ^ 24 + 1, [(4, [(0, [3])])]),
    (2 ^ 31 - 1, [(3, [(0, [5])]), (2, [(0, [2 ^ 31 - 2, 0, 0])])]),
    (15 * 2 ^ 27 + 1, [(3, [(0, [31])]), (2, [(0, [0, 1, 0])])]),
    (127 * 2 ^ 24 + 1, [(2, [(0, [3])]), (3, [(0, [1, 1])])])].all
      (fun field => (recognize field.1 field.2).isSome) = true := by decide

end Generic

end KernelTower

#print axioms KernelTower.recognize_correct
#print axioms KernelTower.product_eq
#print axioms KernelTower.productSum_eq
#print axioms KernelTower.add_eq
#print axioms KernelTower.sub_eq
