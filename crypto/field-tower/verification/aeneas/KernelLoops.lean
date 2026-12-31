import FieldTower
import KernelTower

/-!
The extracted loops of `src/word.rs` on one cell compute the definitions of `KernelTower` and do not panic.
-/

namespace FieldTowerVerification.Kernel

open Aeneas Aeneas.Std Aeneas.Std.WP
open WordKernel (word wrappingSub)

/-- The values of a list of machine integers. -/
def nats {ty : UScalarTy} (xs : List (UScalar ty)) : List Nat := xs.map (·.val)

@[simp] theorem nats_length {ty : UScalarTy} (xs : List (UScalar ty)) : (nats xs).length = xs.length := List.length_map _

theorem nats_getD {ty : UScalarTy} (xs : List (UScalar ty)) (j : Nat) (h : j < xs.length) :
    (nats xs).getD j 0 = xs[j].val := by
  rw [nats, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]; rfl

/-! ## Loops -/

/-- A loop over a range preserves an invariant. `next` is the body, which ends in the call for the rest of the range. -/
theorem range_spec {S T : Type} {f : core.ops.range.Range Usize → S → Result T}
    {next : Usize → core.ops.range.Range Usize → S → Result T} {done : S → Result T}
    (unfold_f : ∀ iter s, f iter s = do
      let (o, rest) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
      match o with
      | none => done s
      | some j => next j rest s)
    (inv : Nat → S → Prop) {Q : T → Prop} (stop : Usize)
    (finish : ∀ s, inv stop.val s → done s ⦃ t => Q t ⦄)
    (step : ∀ (j : Usize) rest s, j.val < stop.val → inv j.val s →
      (∀ s', inv (j.val + 1) s' → f rest s' ⦃ t => Q t ⦄) → next j rest s ⦃ t => Q t ⦄) :
    ∀ (n : Nat) (start : Usize) s, stop.val - start.val = n → start.val ≤ stop.val → inv start.val s →
      f { start := start, «end» := stop } s ⦃ t => Q t ⦄ := by
  intro n
  induction n with
  | zero =>
    intro start s size le start_inv
    rw [unfold_f]
    apply spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec _ (by simp only; omega))
    rintro ⟨o, rest⟩ ⟨rfl, _⟩
    have : start.val = stop.val := by omega
    exact finish s (this ▸ start_inv)
  | succ n ih =>
    intro start s size le start_inv
    rw [unfold_f]
    apply spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec _ (by simp only; omega))
    rintro ⟨o, rest⟩ ⟨rfl, first, last⟩
    refine step start rest s (by omega) start_inv fun s' inv' => ?_
    obtain ⟨start', stop'⟩ := rest
    simp only at first last
    subst last
    exact ih start' s' (by omega) (by omega) (first ▸ inv')

theorem range_empty {S T : Type} {f : core.ops.range.Range Usize → S → Result T}
    {next : Usize → core.ops.range.Range Usize → S → Result T} {done : S → Result T}
    (unfold_f : ∀ iter s, f iter s = do
      let (o, rest) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
      match o with
      | none => done s
      | some j => next j rest s)
    {Q : T → Prop} {start stop : Usize} (le : stop.val ≤ start.val) {s : S} (h : done s ⦃ t => Q t ⦄) :
    f { start := start, «end» := stop } s ⦃ t => Q t ⦄ := by
  rw [unfold_f]
  apply spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec _ (by simp only; omega))
  rintro ⟨o, rest⟩ ⟨rfl, _⟩
  exact h

/-! ## Arithmetic modulo a 31-bit modulus -/

/-- The constants that `Word::recognize` derives from the modulus. -/
structure IsModulus (m : FieldTower.word.Modulus) : Prop where
  positive : 0 < m.p.val
  small : m.p.val < 2 ^ 31
  inverse : m.inverse.val = word / m.p.val
  rest : m.word.val = word % m.p.val

theorem size64 : UScalar.size UScalarTy.U64 = word := by simp [word, U64.size_eq]

theorem size128 : UScalar.size UScalarTy.U128 = word * word := by simp [word, U128.size_eq]

theorem below (x : U64) : x.val < word := by have := x.hSize; rwa [size64] at this

theorem below_wide (x : U128) : x.val < word * word := by have := x.hSize; rwa [size128] at this

theorem min_val (a b : U64) : (core.cmp.impls.OrdU64.min a b).val = min a.val b.val := by
  simp only [core.cmp.impls.OrdU64.min]
  split <;> scalar_tac

theorem wrapping_add_val (a b : U64) : (core.num.U64.wrapping_add a b).val = KernelTower.wadd a.val b.val := by
  rw [core.num.U64.wrapping_add_val_eq, KernelTower.wadd, size64]

theorem wrapping_mul_val (a b : U64) : (core.num.U64.wrapping_mul a b).val = KernelTower.wmul a.val b.val := by
  rw [core.num.U64.wrapping_mul_val_eq, KernelTower.wmul, size64]

theorem wrapping_sub_val (a b : U64) : (core.num.U64.wrapping_sub a b).val = wrappingSub a.val b.val := by
  have := below b
  rw [core.num.U64.wrapping_sub_val_eq, wrappingSub, size64]
  congr 1
  omega

theorem wide_val (x : U64) : (core.convert.num.FromU128U64.from x).val = x.val :=
  core.convert.num.FromU128U64.from_val_eq x

theorem narrow_val (x : U128) : (UScalar.cast .U64 x).val = x.val % word := by
  rw [UScalar.cast_val_eq]; rfl

theorem reduce_spec {m : FieldTower.word.Modulus} (hm : IsModulus m) (x : U64) :
    m.reduce x ⦃ r => r.val = WordKernel.reduce m.p.val x.val ⦄ := by
  have hx := below x
  have hi := below m.inverse
  unfold FieldTower.word.Modulus.reduce
  simp only [lift, bind_ok]
  step as ⟨i, estimate, _⟩
  have product : x.val * m.inverse.val < word * word := Nat.mul_lt_mul'' hx hi
  have quotient : (UScalar.cast .U64 i).val = x.val * (word / m.p.val) / word := by
    rw [narrow_val, estimate, core.num.U128.wrapping_mul_val_eq, wide_val, wide_val, size128, Nat.mod_eq_of_lt product,
      Nat.shiftRight_eq_div_pow, ← hm.inverse]
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul product)
  simp only [min_val, wrapping_sub_val, wrapping_mul_val, quotient]
  rfl

theorem reduce_wide_spec {m : FieldTower.word.Modulus} (hm : IsModulus m) (x : U128) :
    m.reduce_wide x ⦃ r => r.val = WordKernel.reduceWide m.p.val x.val ⦄ := by
  have hx := below_wide x
  unfold FieldTower.word.Modulus.reduce_wide
  simp only [lift, bind_ok]
  step as ⟨i, shifted, _⟩
  apply spec_bind (reduce_spec hm _); intro high h_high
  apply spec_bind (reduce_spec hm _); intro low h_low
  refine spec_mono (reduce_spec hm _) fun r hr => ?_
  have top : (UScalar.cast .U64 i).val = x.val / word := by
    rw [narrow_val, shifted, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hx)
  rw [hr, wrapping_add_val, wrapping_mul_val, h_high, h_low, top, narrow_val, hm.rest, WordKernel.reduceWide]
  have small : ∀ y, y < word → WordKernel.reduce m.p.val y < m.p.val := fun y hy =>
    WordKernel.reduce_lt hm.positive hm.small hy
  have a := small _ (Nat.div_lt_of_lt_mul hx)
  have b := small _ (Nat.mod_lt x.val (show 0 < word by decide))
  have c := Nat.mod_lt word hm.positive
  have room := WordKernel.four_squares hm.small
  have product : WordKernel.reduce m.p.val (x.val / word) * (word % m.p.val) ≤ m.p.val * m.p.val :=
    Nat.mul_le_mul (Nat.le_of_lt a) (Nat.le_of_lt c)
  have square : m.p.val ≤ m.p.val * m.p.val := Nat.le_mul_of_pos_left _ hm.positive
  have first : KernelTower.wmul (WordKernel.reduce m.p.val (x.val / word)) (word % m.p.val) =
      WordKernel.reduce m.p.val (x.val / word) * (word % m.p.val) := Nat.mod_eq_of_lt (by omega)
  rw [first, KernelTower.wadd, Nat.mod_eq_of_lt (by omega)]

theorem add_spec (m : FieldTower.word.Modulus) (a b : U64) :
    m.add a b ⦃ r => r.val = KernelTower.madd m.p.val a.val b.val ⦄ := by
  unfold FieldTower.word.Modulus.add
  simp only [lift, bind_ok, spec_ok]
  rw [min_val, wrapping_sub_val, wrapping_add_val, KernelTower.madd]

theorem sub_spec (m : FieldTower.word.Modulus) (a b : U64) :
    m.sub a b ⦃ r => r.val = KernelTower.msub m.p.val a.val b.val ⦄ := by
  unfold FieldTower.word.Modulus.sub
  simp only [lift, bind_ok, spec_ok]
  rw [min_val, wrapping_add_val, wrapping_sub_val, KernelTower.msub]

/-! ## Lists -/

section Lists

variable {A B C : Type}

theorem addRow_ge (f : B → C → C) (bs : List B) (cs : List C) (j : Nat) (h : bs.length ≤ j) :
    (TowerSpec.addRow f bs cs)[j]? = cs[j]? := by
  induction bs generalizing cs j with
  | nil => rfl
  | cons b bs ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      cases j with
      | zero => simp at h
      | succ j => simpa [TowerSpec.addRow] using ih cs j (by simpa using h)

theorem addRow_snoc (f : B → C → C) (bs : List B) (b : B) (cs : List C) (h : bs.length < cs.length) :
    TowerSpec.addRow f (bs ++ [b]) cs = (TowerSpec.addRow f bs cs).set bs.length (f b cs[bs.length]) := by
  induction bs generalizing cs with
  | nil =>
    cases cs with
    | nil => simp at h
    | cons c cs => rfl
  | cons b' bs ih =>
    cases cs with
    | nil => simp at h
    | cons c cs => simpa [TowerSpec.addRow] using ih cs (by simpa using h)

theorem addRows_snoc (f : A → B → C → C) (us : List A) (a : A) (bs : List B) (cs : List C) :
    TowerSpec.addRows f (us ++ [a]) bs cs = (TowerSpec.addRows f us bs cs).take us.length ++
      TowerSpec.addRow (f a) bs ((TowerSpec.addRows f us bs cs).drop us.length) := by
  induction us generalizing cs with
  | nil =>
    simp only [List.nil_append, TowerSpec.addRows, List.length_nil, List.take_zero, List.drop_zero]
    split
    · next h => exact h.symm
    · next h => exact h.symm
  | cons a' us ih =>
    simp only [List.cons_append, TowerSpec.addRows]
    split
    · next h =>
      simp only [List.take_nil, List.drop_nil, List.nil_append]
      cases bs <;> rfl
    · next c rest h => simp only [ih rest, List.length_cons, List.take_succ_cons, List.drop_succ_cons, List.cons_append]

/-- One step of a row that starts at offset `a`. -/
theorem row_step (f : B → C → C) (pre : List C) (ys : List B) (a b : Nat) (hb : b < ys.length) (h : a + b < pre.length) :
    let now := pre.take a ++ TowerSpec.addRow f (ys.take b) (pre.drop a)
    now[a + b]? = pre[a + b]? ∧
      now.set (a + b) (f ys[b] pre[a + b]) = pre.take a ++ TowerSpec.addRow f (ys.take (b + 1)) (pre.drop a) := by
  have ha : (pre.take a).length = a := by rw [List.length_take]; omega
  have hy : (ys.take b).length = b := by rw [List.length_take]; omega
  intro now
  constructor
  · rw [List.getElem?_append_right (by omega), ha, Nat.add_sub_cancel_left, addRow_ge f _ _ _ (by omega), List.getElem?_drop]
  · rw [List.set_append_right _ _ (by omega), ha, Nat.add_sub_cancel_left, ← List.take_append_getElem hb]
    have := addRow_snoc f (ys.take b) ys[b] (pre.drop a) (by rw [hy, List.length_drop]; omega)
    rw [this]
    simp only [hy, List.getElem_drop]

end Lists

/-! ## The first level -/

theorem set_nats {ty : UScalarTy} (xs : List (UScalar ty)) (j : Nat) (v : UScalar ty) : nats (xs.set j v) = (nats xs).set j v.val :=
  List.map_set

theorem nats_getElem? {ty : UScalarTy} (xs : List (UScalar ty)) (j : Nat) (h : j < xs.length) :
    (nats xs)[j]? = some xs[j].val := by
  rw [nats, List.getElem?_map, List.getElem?_eq_getElem h]; rfl

theorem set_filled {xs : List Nat} {F : Nat → Nat} {j v : Nat} (h : ∀ i < j, xs[i]? = some (F i)) (hj : j < xs.length)
    (hv : v = F j) : ∀ i < j + 1, (xs.set j v)[i]? = some (F i) := by
  intro i hi
  rw [List.getElem?_set]
  split
  · next eq => subst eq; simp [hv]
  · next ne => exact h i (by omega)

theorem filled {xs : List Nat} {F : Nat → Nat} {n : Nat} (length : xs.length = n) (h : ∀ i < n, xs[i]? = some (F i)) :
    xs = (List.range n).map F := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · rw [h i hi, List.getElem?_map, List.getElem?_range hi]; rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

theorem range_map {xs : List Nat} (f : Nat → Nat) : xs.map f = (List.range xs.length).map fun j => f (xs.getD j 0) := by
  refine filled (by simp) fun i hi => ?_
  rw [List.getElem?_map, List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

theorem range_zip {xs ys : List Nat} (f : Nat → Nat → Nat) (same : xs.length = ys.length) :
    List.zipWith f xs ys = (List.range xs.length).map fun j => f (xs.getD j 0) (ys.getD j 0) := by
  refine filled (by simp [same]) fun i hi => ?_
  have hi' : i < ys.length := by omega
  rw [List.getElem?_zipWith, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hi']
  rfl

/-- One step of a row of a convolution, for slots of any width. -/
theorem row_update {ty : UScalarTy} {f : Nat → Nat → Nat} {pre ys : List Nat} {s : List (UScalar ty)} {a b : Nat}
    (hb : b < ys.length) (hs : s.length = pre.length) (h : a + b < pre.length)
    (inv : nats s = pre.take a ++ TowerSpec.addRow f (ys.take b) (pre.drop a)) {v : UScalar ty}
    (hv : v.val = f ys[b] (s[a + b]'(by omega)).val) :
    nats (s.set (a + b) v) = pre.take a ++ TowerSpec.addRow f (ys.take (b + 1)) (pre.drop a) := by
  obtain ⟨read, write⟩ := row_step f pre ys a b hb h
  have value : (s[a + b]'(by omega)).val = pre[a + b] := by
    have := nats_getElem? s (a + b) (by omega)
    rw [inv, read, List.getElem?_eq_getElem h] at this
    exact (Option.some.inj this).symm
  rw [set_nats, hv, value, inv]
  exact write

theorem rows_step {f : Nat → Nat → Nat → Nat} {xs ys pre : List Nat} {a : Nat} (ha : a < xs.length) :
    TowerSpec.addRows f (xs.take (a + 1)) ys pre = (TowerSpec.addRows f (xs.take a) ys pre).take a ++
      TowerSpec.addRow (f xs[a]) ys ((TowerSpec.addRows f (xs.take a) ys pre).drop a) := by
  have := addRows_snoc f (xs.take a) xs[a] ys pre
  rwa [List.take_append_getElem ha, List.length_take, Nat.min_eq_left (by omega)] at this

theorem nats_get {ty : UScalarTy} (xs : List (UScalar ty)) (j : Nat) (h : j < (nats xs).length) :
    (nats xs)[j] = (xs[j]'(by simpa using h)).val := List.getElem_map _

theorem convolve_spec {K1 : Usize} (K2 : Usize) (hk : K1.val ≤ 4) (x y : Std.Array U64 K1) (out : Std.Array U64 7#usize) :
    FieldTower.word.Shape.convolve K2 x y out ⦃ r =>
      nats r.val = KernelTower.convolve (nats x.val) (nats y.val) (nats out.val) ⦄ := by
  have hx := x.property
  have hy := y.property
  let f := fun a b slot => KernelTower.wadd slot (KernelTower.wmul a b)
  refine range_spec (f := fun iter out => FieldTower.word.Shape.convolve_loop0 iter x y out) (done := Result.ok)
    (fun iter s => by rw [FieldTower.word.Shape.convolve_loop0]; rfl)
    (fun a s => nats s.val = TowerSpec.addRows f ((nats x.val).take a) (nats y.val) (nats out.val))
    K1 ?_ ?_ _ 0#usize out rfl (by simp) (by simp [TowerSpec.addRows])
  · intro s inv
    rw [spec_ok, inv, List.take_of_length_le (l := nats x.val) (by rw [nats_length]; omega)]
    rfl
  · intro a rest s ha inv next
    have hs := s.property
    have ha' : a.val < (nats x.val).length := by rw [nats_length]; omega
    refine spec_bind (Pₘ := fun r => nats r.val = (nats s.val).take a.val ++
      TowerSpec.addRow (f (nats x.val)[a.val]) (nats y.val) ((nats s.val).drop a.val)) ?_ fun r hr => next r ?_
    · refine range_spec (f := fun iter out => FieldTower.word.Shape.convolve_loop0_loop0 iter x y out a) (done := Result.ok)
        (fun iter s => by rw [FieldTower.word.Shape.convolve_loop0_loop0]; rfl)
        (fun b now => nats now.val = (nats s.val).take a.val ++
          TowerSpec.addRow (f (nats x.val)[a.val]) ((nats y.val).take b) ((nats s.val).drop a.val))
        K1 ?_ ?_ _ 0#usize s rfl (by simp) (by simp [TowerSpec.addRow])
      · intro now inv
        rw [spec_ok, inv, List.take_of_length_le (l := nats y.val) (by rw [nats_length]; omega)]
      · intro b rest now hb inv next
        have hn := now.property
        step as ⟨i, hi⟩
        step as ⟨i1, hi1⟩
        step as ⟨i2, hi2⟩
        step as ⟨i3, hi3⟩
        simp only [lift, bind_ok]
        step as ⟨a1, ha1⟩
        apply next
        rw [ha1, Array.set_val_eq, hi]
        refine row_update (by rw [nats_length]; omega) (by rw [nats_length]; omega) (by rw [nats_length]; scalar_tac) inv ?_
        rw [wrapping_add_val, wrapping_mul_val, hi1, hi2, hi3, nats_get, nats_get]
        simp only [hi, f]
    · rw [hr, rows_step ha', inv]

theorem wide_add_val (a : U128) (b : U64) :
    (core.num.U128.wrapping_add a (core.convert.num.FromU128U64.from b)).val = KernelTower.waddWide a.val b.val := by
  rw [core.num.U128.wrapping_add_val_eq, wide_val, KernelTower.waddWide, size128]

theorem convolve_wide_spec {K1 : Usize} (K2 : Usize) (hk : K1.val ≤ 4) (x y : Std.Array U64 K1) (out : Std.Array U128 7#usize) :
    FieldTower.word.Shape.convolve_wide K2 x y out ⦃ r =>
      nats r.val = KernelTower.convolveWide (nats x.val) (nats y.val) (nats out.val) ⦄ := by
  have hx := x.property
  have hy := y.property
  let f := fun a b slot => KernelTower.waddWide slot (KernelTower.wmul a b)
  refine range_spec (f := fun iter out => FieldTower.word.Shape.convolve_wide_loop0 iter x y out) (done := Result.ok)
    (fun iter s => by rw [FieldTower.word.Shape.convolve_wide_loop0]; rfl)
    (fun a s => nats s.val = TowerSpec.addRows f ((nats x.val).take a) (nats y.val) (nats out.val))
    K1 ?_ ?_ _ 0#usize out rfl (by simp) (by simp [TowerSpec.addRows])
  · intro s inv
    rw [spec_ok, inv, List.take_of_length_le (l := nats x.val) (by rw [nats_length]; omega)]
    rfl
  · intro a rest s ha inv next
    have hs := s.property
    have ha' : a.val < (nats x.val).length := by rw [nats_length]; omega
    refine spec_bind (Pₘ := fun r => nats r.val = (nats s.val).take a.val ++
      TowerSpec.addRow (f (nats x.val)[a.val]) (nats y.val) ((nats s.val).drop a.val)) ?_ fun r hr => next r ?_
    · refine range_spec (f := fun iter out => FieldTower.word.Shape.convolve_wide_loop0_loop0 iter x y out a) (done := Result.ok)
        (fun iter s => by rw [FieldTower.word.Shape.convolve_wide_loop0_loop0]; rfl)
        (fun b now => nats now.val = (nats s.val).take a.val ++
          TowerSpec.addRow (f (nats x.val)[a.val]) ((nats y.val).take b) ((nats s.val).drop a.val))
        K1 ?_ ?_ _ 0#usize s rfl (by simp) (by simp [TowerSpec.addRow])
      · intro now inv
        rw [spec_ok, inv, List.take_of_length_le (l := nats y.val) (by rw [nats_length]; omega)]
      · intro b rest now hb inv next
        have hn := now.property
        step as ⟨i, hi⟩
        step as ⟨i1, hi1⟩
        step as ⟨i2, hi2⟩
        step as ⟨i3, hi3⟩
        simp only [lift, bind_ok]
        step as ⟨a1, ha1⟩
        apply next
        rw [ha1, Array.set_val_eq, hi]
        refine row_update (by rw [nats_length]; omega) (by rw [nats_length]; omega) (by rw [nats_length]; scalar_tac) inv ?_
        rw [wide_add_val, wrapping_mul_val, hi1, hi2, hi3, nats_get, nats_get]
        simp only [hi, f]
    · rw [hr, rows_step ha', inv]

/-- The shape that a kernel of the Rust code has. -/
def shape {K1 K2 : Usize} (s : FieldTower.word.Shape K1 K2) : KernelTower.Shape :=
  ⟨K1.val, K2.val, s.r1.val, nats s.r2.val, s.plain⟩

theorem repeat_nats {ty : UScalarTy} (n : Usize) (v : UScalar ty) :
    nats (Array.repeat n v).val = List.replicate n.val v.val := by
  simp [nats, Array.repeat]

theorem nats_index {ty : UScalarTy} {xs : List (UScalar ty)} {j : Nat} (h : j < xs.length) :
    xs[j].val = (nats xs).getD j 0 := (nats_getD xs j h).symm

theorem fold_first_spec {K1 K2 : Usize} {s : FieldTower.word.Shape K1 K2} (hm : IsModulus s.modulus)
    (hk : 1 ≤ K1.val ∧ K1.val ≤ 4) (product : Std.Array U64 7#usize) :
    s.fold_first product ⦃ r =>
      nats r.val = KernelTower.foldFirst s.modulus.p.val K1.val s.r1.val (nats product.val) ⦄ := by
  have hp := product.property
  unfold FieldTower.word.Shape.fold_first
  let F := fun j =>
    let high := if j + K1.val < 2 * K1.val - 1 then
      KernelTower.wmul s.r1.val (WordKernel.reduce s.modulus.p.val ((nats product.val).getD (j + K1.val) 0)) else 0
    WordKernel.reduce s.modulus.p.val (KernelTower.wadd ((nats product.val).getD j 0) high)
  refine range_spec (f := fun iter out => FieldTower.word.Shape.fold_first_loop iter s.r1 product s.modulus out)
    (done := Result.ok) (fun iter s => by rw [FieldTower.word.Shape.fold_first_loop]; rfl)
    (fun j out => ∀ i < j, (nats out.val)[i]? = some (F i)) K1 ?_ ?_ _ 0#usize _ rfl (by simp) (by simp)
  · intro out inv
    rw [spec_ok]
    exact filled (by rw [nats_length]; exact out.property) inv
  · intro j rest out hj inv next
    have ho := out.property
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    refine spec_bind (Pₘ := fun high => high.val = if j.val + K1.val < 2 * K1.val - 1 then
      KernelTower.wmul s.r1.val (WordKernel.reduce s.modulus.p.val ((nats product.val).getD (j.val + K1.val) 0)) else 0)
      ?_ fun high h_high => ?_
    · split
      · next lt =>
        have lt' : i1.val < i3.val := lt
        step as ⟨i4, h4⟩
        apply spec_bind (reduce_spec hm i4); intro i5 h5
        rw [spec_ok, wrapping_mul_val, h5, h4, nats_index, ite_eq_left (by omega), h1]
      · next ge =>
        have ge' : ¬i1.val < i3.val := ge
        rw [spec_ok, ite_eq_right (by omega)]; rfl
    · step as ⟨i4, h4⟩
      simp only [lift, bind_ok]
      apply spec_bind (reduce_spec hm _); intro i6 h6
      step as ⟨a, ha⟩
      apply next
      rw [ha, Array.set_val_eq, set_nats]
      refine set_filled inv (by rw [nats_length]; omega) ?_
      rw [h6, wrapping_add_val, h_high, h4, nats_index]

theorem fold_second_spec {K1 K2 : Usize} {s : FieldTower.word.Shape K1 K2} (hm : IsModulus s.modulus)
    (hk : 1 ≤ K1.val ∧ K1.val ≤ 4) (high : Std.Array U64 K1) :
    s.fold_second high ⦃ r => nats r.val = (shape s).foldSecond s.modulus.p.val (nats high.val) ⦄ := by
  have hh := high.property
  have hr := s.r2.property
  unfold FieldTower.word.Shape.fold_second KernelTower.Shape.foldSecond
  split
  · next plain =>
    rw [ite_eq_left (show (shape s).plain = true from plain), range_map]
    let F := fun j => WordKernel.reduce s.modulus.p.val (KernelTower.wmul ((nats high.val).getD j 0) ((nats s.r2.val).getD 0 0))
    refine range_spec (f := fun iter out => FieldTower.word.Shape.fold_second_loop iter s.modulus s.r2 high out)
      (done := Result.ok) (fun iter s => by rw [FieldTower.word.Shape.fold_second_loop]; rfl)
      (fun j out => ∀ i < j, (nats out.val)[i]? = some (F i)) K1 ?_ ?_ _ 0#usize _ rfl (by simp) (by simp)
    · intro out inv
      rw [spec_ok, nats_length, hh]
      exact filled (by rw [nats_length]; exact out.property) inv
    · intro j rest out hj inv next
      have ho := out.property
      step as ⟨i, h0⟩
      step as ⟨i1, h1⟩
      simp only [lift, bind_ok]
      apply spec_bind (reduce_spec hm _); intro i3 h3
      step as ⟨a, ha⟩
      apply next
      rw [ha, Array.set_val_eq, set_nats]
      refine set_filled inv (by rw [nats_length]; omega) ?_
      rw [h3, wrapping_mul_val, h0, h1, nats_index, nats_index]
  · next plain =>
    rw [ite_eq_right (show ¬(shape s).plain = true from plain)]
    apply spec_bind (convolve_spec K2 hk.2 s.r2 high _); intro product h
    refine spec_mono (fold_first_spec hm hk product) fun r hr => ?_
    rw [hr, h, repeat_nats]
    rfl

theorem add_first_spec {K1 K2 : Usize} (s : FieldTower.word.Shape K1 K2) (x y : Std.Array U64 K1) :
    s.add_first x y ⦃ r => nats r.val = List.zipWith (KernelTower.madd s.modulus.p.val) (nats x.val) (nats y.val) ⦄ := by
  have hx := x.property
  have hy := y.property
  unfold FieldTower.word.Shape.add_first
  rw [range_zip _ (by rw [nats_length, nats_length]; omega)]
  let F := fun j => KernelTower.madd s.modulus.p.val ((nats x.val).getD j 0) ((nats y.val).getD j 0)
  refine range_spec (f := fun iter out => FieldTower.word.Shape.add_first_loop iter s x y out)
    (done := Result.ok) (fun iter s => by rw [FieldTower.word.Shape.add_first_loop]; rfl)
    (fun j out => ∀ i < j, (nats out.val)[i]? = some (F i)) K1 ?_ ?_ _ 0#usize _ rfl (by simp) (by simp)
  · intro out inv
    rw [spec_ok, nats_length, hx]
    exact filled (by rw [nats_length]; exact out.property) inv
  · intro j rest out hj inv next
    have ho := out.property
    step as ⟨i, h0⟩
    step as ⟨i1, h1⟩
    apply spec_bind (add_spec s.modulus i i1); intro i2 h2
    step as ⟨a, ha⟩
    apply next
    rw [ha, Array.set_val_eq, set_nats]
    refine set_filled inv (by rw [nats_length]; omega) ?_
    rw [h2, h0, h1, nats_index, nats_index]

theorem slots_seven : FieldTower.word.SLOTS.val = 7 := by simp [FieldTower.word.SLOTS]

theorem reduce_slots_spec {m : FieldTower.word.Modulus} (hm : IsModulus m) (sums : Std.Array U128 7#usize) :
    m.reduce_slots sums ⦃ r => nats r.val = (nats sums.val).map (WordKernel.reduceWide m.p.val) ⦄ := by
  have hs := sums.property
  have seven := slots_seven
  unfold FieldTower.word.Modulus.reduce_slots
  rw [range_map]
  let F := fun j => WordKernel.reduceWide m.p.val ((nats sums.val).getD j 0)
  refine range_spec (f := fun iter out => FieldTower.word.Modulus.reduce_slots_loop iter m sums out)
    (done := Result.ok) (fun iter s => by rw [FieldTower.word.Modulus.reduce_slots_loop]; rfl)
    (fun j out => ∀ i < j, (nats out.val)[i]? = some (F i)) _ ?_ ?_ _ 0#usize _ rfl (by simp) (by simp)
  · intro out inv
    rw [spec_ok, nats_length, hs]
    rw [seven] at inv
    exact filled (by rw [nats_length]; exact out.property) inv
  · intro j rest out hj inv next
    have ho := out.property
    step as ⟨i, h0⟩
    apply spec_bind (reduce_wide_spec hm i); intro i1 h1
    step as ⟨a, ha⟩
    apply next
    rw [ha, Array.set_val_eq, set_nats]
    refine set_filled inv (by rw [nats_length]; scalar_tac) ?_
    rw [h1, h0, nats_index]

theorem tighten_spec (m : FieldTower.word.Modulus) (slots : Std.Array U64 7#usize) :
    m.tighten slots ⦃ r => nats r.val = (nats slots.val).map (KernelTower.tight m.p.val) ⦄ := by
  have hs := slots.property
  have seven := slots_seven
  unfold FieldTower.word.Modulus.tighten
  simp only [lift, bind_ok]
  let F := fun j => KernelTower.tight m.p.val ((nats slots.val).getD j 0)
  refine range_spec (f := fun iter out => FieldTower.word.Modulus.tighten_loop iter out (core.num.U64.wrapping_mul m.p m.p))
    (done := Result.ok) (fun iter s => by rw [FieldTower.word.Modulus.tighten_loop]; rfl)
    (fun j out => (∀ i < j, (nats out.val)[i]? = some (F i)) ∧ ∀ i ≥ j, (nats out.val)[i]? = (nats slots.val)[i]?)
    _ ?_ ?_ _ 0#usize _ rfl (by simp) (by simp)
  · intro out inv
    rw [spec_ok, range_map, nats_length, hs]
    rw [seven] at inv
    exact filled (by rw [nats_length]; exact out.property) inv.1
  · intro j rest out hj inv next
    have ho := out.property
    have hj' : j.val < 7 := by omega
    step as ⟨value, h0⟩
    simp only [lift, bind_ok]
    step as ⟨a, ha⟩
    have same : value.val = (nats slots.val).getD j.val 0 := by
      have := inv.2 j.val (Nat.le_refl _)
      rw [nats_getElem? _ _ (by scalar_tac)] at this
      rw [List.getD_eq_getElem?_getD, ← this, h0]; rfl
    apply next
    rw [ha, Array.set_val_eq, set_nats]
    refine ⟨set_filled inv.1 (by rw [nats_length]; scalar_tac) ?_, fun i hi => ?_⟩
    · simp only [min_val, wrapping_sub_val, wrapping_mul_val, same, F]
      rfl
    · rw [List.getElem?_set_ne (by omega)]
      exact inv.2 i (by omega)

theorem part_spec {K1 : Usize} (K2 : Usize) (cell : Slice U64) (power : Usize)
    (positive : 0 < K1.val)
    (h : (power.val + 1) * K1.val ≤ cell.val.length) :
    FieldTower.word.Shape.part K1 K2 cell power ⦃ r => nats r.val = KernelTower.part K1.val (nats cell.val) power.val ⦄ := by
  have product : power.val * K1.val + K1.val = (power.val + 1) * K1.val := (Nat.succ_mul ..).symm
  have limit : cell.val.length ≤ Usize.max := cell.property
  unfold FieldTower.word.Shape.part
  simp only [lift, bind_ok, Array.to_slice_mut]
  have start : power.val * K1.val ≤ Usize.max := by omega
  step as ⟨i, h0⟩
  have next : power.val + 1 ≤ Usize.max := by
    have := Nat.le_mul_of_pos_right (power.val + 1) positive; omega
  step as ⟨i1, h1⟩
  have stop : i1.val * K1.val ≤ Usize.max := by rw [h1]; omega
  step as ⟨i2, h2⟩
  rw [h1] at h2
  apply spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec _ _ (by simp only [UScalar.le_equiv]; omega)
    (by simp only [Slice.length]; omega))
  rintro s1 ⟨h3, h4⟩
  simp only at h3 h4
  have size : i2.val - i.val = K1.val := by omega
  apply spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simp [h4, size]))
  rintro s2 rfl
  rw [spec_ok, KernelTower.part, nats, nats, ← List.map_drop, ← List.map_take, Array.from_slice_val _ _ (by simp [h4, size]), h3,
    List.slice, size, h0]

/-! ## Rows -/

theorem pairs_succ (a b power : Nat) : KernelTower.pairs (a + 1) b power =
    KernelTower.pairs a b power ++ if a ≤ power ∧ power - a < b then [(a, power - a)] else [] := by
  rw [KernelTower.pairs, KernelTower.pairs, List.range_succ, List.filterMap_append]
  congr 1
  simp only [List.filterMap_cons, List.filterMap_nil]
  split
  · next h => split at h <;> simp_all
  · next h => split at h <;> simp_all

variable {ty : UScalarTy} {N : Usize}

/-- Row `i` of a product, for its first `j` columns. Each cell of the grid changes one row. -/
def Grid (rows before : List (Std.Array (UScalar ty) N)) (g : Nat → List Nat → List Nat) (i j : Nat) : Prop :=
  rows.length = before.length ∧ ∀ q (h : q < rows.length) (h' : q < before.length),
    nats rows[q].val = if i ≤ q ∧ q - i < j then g (q - i) (nats before[q].val) else nats before[q].val

theorem Grid.start (rows : List (Std.Array (UScalar ty) N)) (g : Nat → List Nat → List Nat) (i : Nat) : Grid rows rows g i 0 :=
  ⟨rfl, fun q h h' => by simp⟩

theorem Grid.step {rows before : List (Std.Array (UScalar ty) N)} {g : Nat → List Nat → List Nat} {i j : Nat}
    (grid : Grid rows before g i j) (h : i + j < rows.length) {v : Std.Array (UScalar ty) N}
    (hv : nats v.val = g j (nats rows[i + j].val)) : Grid (rows.set (i + j) v) before g i (j + 1) := by
  refine ⟨by rw [List.length_set]; exact grid.1, fun q hq hq' => ?_⟩
  rw [List.length_set] at hq
  have here := grid.2 q hq hq'
  rw [List.getElem_set]
  split
  · next eq =>
    subst eq
    rw [hv, here, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · next ne =>
    rw [here]
    by_cases inside : i ≤ q ∧ q - i < j
    · rw [ite_eq_left inside, ite_eq_left (by omega)]
    · rw [ite_eq_right inside, ite_eq_right (by omega)]

theorem cell_product_inner_spec {K1 K2 B POWERS : Usize} (hk : 0 < K1.val ∧ K1.val ≤ 4) (a : Std.Array U64 K1) (y : Slice U64) (i : Usize)
    (hy : B.val * K1.val ≤ y.val.length) (fits : i.val + B.val ≤ POWERS.val)
    (slots : Std.Array (Std.Array U64 7#usize) POWERS) :
    FieldTower.word.Shape.cell_product_loop0_loop0 K2 { start := 0#usize, «end» := B } y slots i a ⦃ r =>
      Grid r.val slots.val (fun j slots => KernelTower.convolve (nats a.val)
        (KernelTower.part K1.val (nats y.val) j) slots) i.val B.val ⦄ := by
  refine range_spec (f := fun iter slots => FieldTower.word.Shape.cell_product_loop0_loop0 K2 iter y slots i a)
    (done := Result.ok) (fun iter s => by rw [FieldTower.word.Shape.cell_product_loop0_loop0]; rfl)
    (fun j r => Grid r.val slots.val (fun j slots => KernelTower.convolve (nats a.val)
      (KernelTower.part K1.val (nats y.val) j) slots) i.val j) B (fun r inv => (spec_ok _).mpr inv) ?_ _ 0#usize _ rfl (by simp)
    (Grid.start ..)
  intro j rest now hj inv next
  have hn := now.property
  apply spec_bind (part_spec K2 y j hk.1 (Nat.le_trans (Nat.mul_le_mul_right _ hj) hy)); intro a1 ha1
  step as ⟨i1, hi1⟩
  apply spec_bind (Array.index_mut_usize_spec now i1 (by simp only [Array.length]; omega))
  rintro ⟨a2, back⟩ ⟨ha2, rfl⟩
  apply spec_bind (convolve_spec K2 hk.2 a a1 a2); intro a3 ha3
  apply next
  simp only [Array.set_val_eq, hi1]
  refine inv.step (by omega) ?_
  rw [ha3, ha1, ha2]
  simp only [hi1]

theorem add_products_inner_spec {K1 K2 B POWERS : Usize} (hk : 0 < K1.val ∧ K1.val ≤ 4) (a : Std.Array U64 K1) (y : Slice U64) (i : Usize)
    (hy : B.val * K1.val ≤ y.val.length) (fits : i.val + B.val ≤ POWERS.val)
    (sums : Std.Array (Std.Array U128 7#usize) POWERS) :
    FieldTower.word.Shape.add_products_loop0_loop0 K2 { start := 0#usize, «end» := B } y sums i a ⦃ r =>
      Grid r.val sums.val (fun j slots => KernelTower.convolveWide (nats a.val)
        (KernelTower.part K1.val (nats y.val) j) slots) i.val B.val ⦄ := by
  refine range_spec (f := fun iter slots => FieldTower.word.Shape.add_products_loop0_loop0 K2 iter y slots i a)
    (done := Result.ok) (fun iter s => by rw [FieldTower.word.Shape.add_products_loop0_loop0]; rfl)
    (fun j r => Grid r.val sums.val (fun j slots => KernelTower.convolveWide (nats a.val)
      (KernelTower.part K1.val (nats y.val) j) slots) i.val j) B (fun r inv => (spec_ok _).mpr inv) ?_ _ 0#usize _ rfl (by simp)
    (Grid.start ..)
  intro j rest now hj inv next
  have hn := now.property
  apply spec_bind (part_spec K2 y j hk.1 (Nat.le_trans (Nat.mul_le_mul_right _ hj) hy)); intro a1 ha1
  step as ⟨i1, hi1⟩
  apply spec_bind (Array.index_mut_usize_spec now i1 (by simp only [Array.length]; omega))
  rintro ⟨a2, back⟩ ⟨ha2, rfl⟩
  apply spec_bind (convolve_wide_spec K2 hk.2 a a1 a2); intro a3 ha3
  apply next
  simp only [Array.set_val_eq, hi1]
  refine inv.step (by omega) ?_
  rw [ha3, ha1, ha2]
  simp only [hi1]

/-- The products of the parts of `x` and `y`, as in `KernelTower.Shape.row`. -/
def rowStep (k p : Nat) (x y : List Nat) (slots : List Nat) (ij : Nat × Nat) : List Nat :=
  KernelTower.convolve (KernelTower.part k x ij.1) (KernelTower.part k y ij.2)
    (if ij.2 = 0 ∧ 4 < (ij.1 + 1) * k then slots.map (KernelTower.tight p) else slots)

theorem cell_product_rows_spec {K1 K2 A B POWERS : Usize} (s : FieldTower.word.Shape K1 K2)
    (hk : 0 < K1.val ∧ K1.val ≤ 4) (hb : 0 < B.val) (x y : Slice U64) (hx : A.val * K1.val ≤ x.val.length)
    (hy : B.val * K1.val ≤ y.val.length) (fits : A.val + B.val ≤ POWERS.val + 1)
    (slots : Std.Array (Std.Array U64 7#usize) POWERS) :
    FieldTower.word.Shape.cell_product_loop0 B { start := 0#usize, «end» := A } s x y slots ⦃ r =>
      r.1 = s ∧ ∀ q (h : q < r.2.val.length) (h' : q < slots.val.length), nats r.2.val[q].val =
        (KernelTower.pairs A.val B.val q).foldl (rowStep K1.val s.modulus.p.val (nats x.val) (nats y.val)) (nats slots.val[q].val) ⦄ := by
  have hs := slots.property
  refine range_spec (f := fun iter slots => FieldTower.word.Shape.cell_product_loop0 B iter s x y slots)
    (done := fun slots => Result.ok (s, slots)) (fun iter s => by rw [FieldTower.word.Shape.cell_product_loop0]; rfl)
    (fun i r => ∀ q (h : q < r.val.length) (h' : q < slots.val.length), nats r.val[q].val =
        (KernelTower.pairs i B.val q).foldl (rowStep K1.val s.modulus.p.val (nats x.val) (nats y.val)) (nats slots.val[q].val))
    A (fun r inv => (spec_ok _).mpr ⟨rfl, inv⟩) ?_ _ 0#usize _ rfl (by simp) (fun q h h' => by simp [KernelTower.pairs])
  intro i rest now hi inv next
  have hn := now.property
  have few : (i.val + 1) * K1.val ≤ A.val * K1.val := Nat.mul_le_mul_right _ hi
  have limit : x.val.length ≤ Usize.max := x.property
  have : i.val + 1 ≤ (i.val + 1) * K1.val := Nat.le_mul_of_pos_right _ hk.1
  step as ⟨i1, hi1⟩
  have : i1.val * K1.val ≤ Usize.max := by rw [hi1]; omega
  step as ⟨i2, hi2⟩
  rw [hi1] at hi2
  refine spec_bind (Pₘ := fun r => r.1 = s ∧ ∀ q (h : q < r.2.val.length) (h' : q < now.val.length), nats r.2.val[q].val =
    if q = i.val ∧ 4 < (i.val + 1) * K1.val then (nats now.val[q].val).map (KernelTower.tight s.modulus.p.val)
    else nats now.val[q].val) ?_ ?_
  · split
    · next large =>
      have large' : 4 < i2.val := large
      apply spec_bind (Array.index_mut_usize_spec now i (by simp only [Array.length]; omega))
      rintro ⟨a, back⟩ ⟨ha, rfl⟩
      apply spec_bind (tighten_spec s.modulus a); intro a1 ha1
      rw [spec_ok]
      refine ⟨rfl, fun q h h' => ?_⟩
      simp only [Array.set_val_eq, List.getElem_set]
      split
      · next eq => subst eq; rw [ite_eq_left (by omega), ha1, ha]
      · next ne => rw [ite_eq_right (by omega)]
    · next small =>
      have small' : ¬4 < i2.val := small
      rw [spec_ok]
      exact ⟨rfl, fun q h h' => by rw [ite_eq_right (by omega)]⟩
  · rintro ⟨s1, slots1⟩ ⟨rfl, tightened⟩
    have hs1 := slots1.property
    apply spec_bind (part_spec K2 x i hk.1 (by omega)); intro a ha
    apply spec_bind (cell_product_inner_spec (K2 := K2) hk a y i hy (by omega) slots1); intro slots2 grid
    rw [ha] at grid
    apply next
    intro q h h'
    have hq : q < POWERS.val := by omega
    rw [grid.2 q h (by omega), tightened q (show q < slots1.val.length by omega) (by omega), inv q (by omega) h', pairs_succ]
    by_cases inside : i.val ≤ q ∧ q - i.val < B.val
    · rw [ite_eq_left inside, ite_eq_left inside, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, rowStep]
      congr 1
      by_cases top : q = i.val
      · subst top; simp
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right inside, ite_eq_right inside, List.append_nil, ite_eq_right (by omega)]

theorem add_products_spec {K1 A B POWERS : Usize} (K2 : Usize) (hk : 0 < K1.val ∧ K1.val ≤ 4) (x y : Slice U64)
    (hx : A.val * K1.val ≤ x.val.length) (hy : B.val * K1.val ≤ y.val.length) (fits : A.val + B.val ≤ POWERS.val + 1)
    (sums : Std.Array (Std.Array U128 7#usize) POWERS) :
    FieldTower.word.Shape.add_products K1 K2 A B x y sums ⦃ r =>
      ∀ q (h : q < r.val.length) (h' : q < sums.val.length), nats r.val[q].val =
        (KernelTower.pairs A.val B.val q).foldl (fun slots ij => KernelTower.convolveWide
          (KernelTower.part K1.val (nats x.val) ij.1) (KernelTower.part K1.val (nats y.val) ij.2) slots) (nats sums.val[q].val) ⦄ := by
  have hs := sums.property
  refine range_spec (f := fun iter sums => FieldTower.word.Shape.add_products_loop0 K1 K2 B iter x y sums)
    (done := Result.ok) (fun iter s => by rw [FieldTower.word.Shape.add_products_loop0]; rfl)
    (fun i r => ∀ q (h : q < r.val.length) (h' : q < sums.val.length), nats r.val[q].val =
      (KernelTower.pairs i B.val q).foldl (fun slots ij => KernelTower.convolveWide
          (KernelTower.part K1.val (nats x.val) ij.1) (KernelTower.part K1.val (nats y.val) ij.2) slots) (nats sums.val[q].val))
    A (fun r inv => (spec_ok _).mpr inv) ?_ _ 0#usize _ rfl (by simp) (fun q h h' => by simp [KernelTower.pairs])
  intro i rest now hi inv next
  have hn := now.property
  have few : (i.val + 1) * K1.val ≤ A.val * K1.val := Nat.mul_le_mul_right _ hi
  apply spec_bind (part_spec K2 x i hk.1 (by omega)); intro a ha
  apply spec_bind (add_products_inner_spec (K2 := K2) hk a y i hy (by omega) now); intro sums2 grid
  rw [ha] at grid
  apply next
  intro q h h'
  rw [grid.2 q h (by omega), inv q (by omega) h', pairs_succ]
  by_cases inside : i.val ≤ q ∧ q - i.val < B.val
  · rw [ite_eq_left inside, ite_eq_left inside, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
  · rw [ite_eq_right inside, ite_eq_right inside, List.append_nil]

/-! ## Writing elements -/

/-- The coefficients of the rows of an element. -/
def table {K N : Usize} (rows : Std.Array (Std.Array U64 K) N) : List (List Nat) := rows.val.map fun row => nats row.val

theorem table_length {K N : Usize} (rows : Std.Array (Std.Array U64 K) N) : (table rows).length = N.val := by
  rw [table, List.length_map, rows.property]

theorem table_getD {K N : Usize} (rows : Std.Array (Std.Array U64 K) N) (q : Nat) (h : q < rows.val.length) :
    (table rows).getD q [] = nats rows.val[q].val := by
  rw [table, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]; rfl

theorem setSlice_eq (xs ys : List U64) (i : Nat) (h : i + ys.length ≤ xs.length) :
    nats (xs.setSlice! i ys) = (nats xs).take i ++ nats ys ++ (nats xs).drop (i + ys.length) := by
  have all : min ys.length (xs.length - i) = ys.length := by omega
  simp only [List.setSlice!, all, List.take_length, nats, List.map_append, List.map_take, List.map_drop]

theorem join_loop0_spec {K1 K2 POWERS : Usize} {s : FieldTower.word.Shape K1 K2} (hm : IsModulus s.modulus)
    (hk : 1 ≤ K1.val ∧ K1.val ≤ 4) (rows : Std.Array (Std.Array U64 K1) POWERS) :
    FieldTower.word.Shape.join_loop0 { start := K2, «end» := POWERS } s rows ⦃ r =>
      ∀ q (h : q < r.val.length) (_ : q < rows.val.length), nats r.val[q].val = if q + K2.val < POWERS.val then
        List.zipWith (KernelTower.madd s.modulus.p.val) ((table rows).getD q [])
          ((shape s).foldSecond s.modulus.p.val ((table rows).getD (q + K2.val) [])) else (table rows).getD q [] ⦄ := by
  have hr := rows.property
  by_cases le : K2.val ≤ POWERS.val
  case neg =>
    refine range_empty (f := fun iter rows => FieldTower.word.Shape.join_loop0 iter s rows) (done := Result.ok)
      (fun iter s => by rw [FieldTower.word.Shape.join_loop0]; rfl) (by omega) ((spec_ok _).mpr fun q h h' => ?_)
    rw [ite_eq_right (by omega), table_getD rows q h']
  refine range_spec (f := fun iter rows => FieldTower.word.Shape.join_loop0 iter s rows)
    (done := Result.ok) (fun iter s => by rw [FieldTower.word.Shape.join_loop0]; rfl)
    (fun i r => K2.val ≤ i ∧ ∀ q (h : q < r.val.length) (h' : q < rows.val.length), nats r.val[q].val = if q + K2.val < i then
        List.zipWith (KernelTower.madd s.modulus.p.val) ((table rows).getD q [])
          ((shape s).foldSecond s.modulus.p.val ((table rows).getD (q + K2.val) [])) else (table rows).getD q [])
    POWERS (fun r inv => (spec_ok _).mpr inv.2) ?_ _ K2 _ rfl le
    ⟨Nat.le_refl _, fun q h h' => by rw [ite_eq_right (by omega), table_getD rows q h']⟩
  intro power rest now hp inv next
  have hn := now.property
  obtain ⟨low, inv⟩ := inv
  step as ⟨i, hi⟩
  step as ⟨a, ha⟩
  step as ⟨a1, ha1⟩
  apply spec_bind (fold_second_spec hm hk a1); intro a2 ha2
  apply spec_bind (add_first_spec s a a2); intro a3 ha3
  step as ⟨a4, ha4⟩
  apply next
  refine ⟨by omega, fun q h h' => ?_⟩
  have at_i := inv i.val (by omega) (by omega)
  have at_power := inv power.val (by omega) (by omega)
  rw [ite_eq_right (by omega)] at at_i at_power
  subst ha4
  simp only [Array.set_val_eq, List.getElem_set]
  split
  · next eq =>
    subst eq
    rw [ite_eq_left (by omega), ha3, ha2, ha, ha1, at_i, at_power, show i.val + K2.val = power.val by omega]
  · next ne =>
    rw [inv q (by omega) h']
    by_cases done : q + K2.val < power.val
    · rw [ite_eq_left done, ite_eq_left (by omega)]
    · rw [ite_eq_right done, ite_eq_right (by omega)]

theorem flatten_length {rows : List (List Nat)} {k : Nat} (h : ∀ row ∈ rows, row.length = k) :
    rows.flatten.length = rows.length * k := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    rw [List.flatten_cons, List.length_append, h row (by simp), ih fun r m => h r (by simp [m]), List.length_cons, Nat.succ_mul]
    omega

theorem table_row {K N : Usize} (rows : Std.Array (Std.Array U64 K) N) : ∀ row ∈ table rows, row.length = K.val := by
  intro row member
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp member
  rw [nats_length]
  exact a.property

theorem join_loop1_spec {K1 POWERS n : Usize} (hk : 0 < K1.val) (rows : Std.Array (Std.Array U64 K1) POWERS) (out : Slice U64)
    (few : n.val ≤ POWERS.val) (fits : n.val * K1.val ≤ out.val.length) :
    FieldTower.word.Shape.join_loop1 { start := 0#usize, «end» := n } rows out ⦃ r =>
      nats r.val = ((table rows).take n.val).flatten ++ (nats out.val).drop (n.val * K1.val) ⦄ := by
  have hr := rows.property
  have ht := table_length rows
  refine range_spec (f := fun iter out => FieldTower.word.Shape.join_loop1 iter rows out)
    (done := Result.ok) (fun iter s => by rw [FieldTower.word.Shape.join_loop1]; rfl)
    (fun j r => nats r.val = ((table rows).take j).flatten ++ (nats out.val).drop (j * K1.val))
    n (fun r inv => (spec_ok _).mpr inv) ?_ _ 0#usize _ rfl (by simp) (by simp)
  intro power rest now hp inv next
  have more : (power.val + 1) * K1.val ≤ n.val * K1.val := Nat.mul_le_mul_right _ hp
  have product : (power.val + 1) * K1.val = power.val * K1.val + K1.val := Nat.succ_mul ..
  have limit : out.val.length ≤ Usize.max := out.property
  have : power.val + 1 ≤ (power.val + 1) * K1.val := Nat.le_mul_of_pos_right _ hk
  have head : ((table rows).take power.val).flatten.length = power.val * K1.val := by
    rw [flatten_length fun row member => table_row rows row (List.mem_of_mem_take member), List.length_take,
      Nat.min_eq_left (by omega)]
  have size : now.val.length = out.val.length := by
    have := congrArg List.length inv
    rw [nats_length, List.length_append, head, List.length_drop, nats_length] at this
    omega
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have : i1.val * K1.val ≤ Usize.max := by rw [hi1]; omega
  step as ⟨i2, hi2⟩
  rw [hi1] at hi2
  apply spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec _ _ (by simp only [UScalar.le_equiv]; omega)
    (by simp only [Slice.length]; omega))
  rintro ⟨part, back⟩ ⟨_, length, write⟩
  step as ⟨a, ha⟩
  simp only [lift, bind_ok]
  have ha' := a.property
  apply spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simp only [length, Array.length_to_slice]; omega))
  rintro s2 rfl
  apply next
  rw [write, Slice.setSlice!_val, setSlice_eq _ _ _ (by rw [Array.val_to_slice]; simp only; omega), Array.val_to_slice, inv]
  simp only [hi, ha']
  rw [List.take_left' head, List.drop_append, head, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop]
  have grow : (table rows).take (power.val + 1) = (table rows).take power.val ++ [nats a.val] := by
    rw [← List.take_append_getElem (by omega)]
    congr 2
    have := table_getD rows power.val (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
    rw [ha]; exact this
  rw [grow, List.flatten_append, List.flatten_singleton, product]
  congr 2
  omega

theorem join_spec {K1 K2 POWERS : Usize} {s : FieldTower.word.Shape K1 K2} (hm : IsModulus s.modulus)
    (hk : 1 ≤ K1.val ∧ K1.val ≤ 4) (rows : Std.Array (Std.Array U64 K1) POWERS) (out : Slice U64)
    (size : out.val.length = min POWERS.val K2.val * K1.val) :
    s.join rows out ⦃ r => nats r.val = (shape s).join s.modulus.p.val (table rows) ⦄ := by
  have hr := rows.property
  have ht := table_length rows
  unfold FieldTower.word.Shape.join
  apply spec_bind (join_loop0_spec hm hk rows); intro rows1 h1
  have hr1 := rows1.property
  have ht1 := table_length rows1
  simp only [lift, bind_ok]
  have least : (core.cmp.impls.OrdUsize.min POWERS K2).val = min POWERS.val K2.val := by
    simp only [core.cmp.impls.OrdUsize.min]; split <;> scalar_tac
  refine spec_mono (join_loop1_spec hk.1 rows1 out (by omega) (by rw [least]; omega)) fun r hr' => ?_
  rw [hr', least, List.drop_eq_nil_of_le (by rw [nats_length]; omega), List.append_nil, KernelTower.Shape.join]
  congr 1
  apply List.ext_getElem?
  intro q
  have count : min (table rows).length (shape s).m = min POWERS.val K2.val := by rw [ht]; rfl
  rw [count]
  by_cases hq : q < min POWERS.val K2.val
  · have here := h1 q (by omega) (by omega)
    rw [List.getElem?_take_of_lt hq, List.getElem?_map, List.getElem?_range hq, table, List.getElem?_map,
      List.getElem?_eq_getElem (by omega)]
    simp only [Option.map_some, here, ht]
    rfl
  · rw [List.getElem?_eq_none (by rw [List.length_take]; omega), List.getElem?_eq_none (by simp; omega)]

theorem scale_spec {m : FieldTower.word.Modulus} (hm : IsModulus m) (factor : U64) (value out : Slice U64)
    (same : out.val.length = value.val.length) :
    m.scale factor value out ⦃ r =>
      nats r.val = (nats value.val).map fun v => WordKernel.reduce m.p.val (KernelTower.wmul factor.val v) ⦄ := by
  unfold FieldTower.word.Modulus.scale
  rw [range_map]
  let F := fun j => WordKernel.reduce m.p.val (KernelTower.wmul factor.val ((nats value.val).getD j 0))
  refine range_spec (f := fun iter out => FieldTower.word.Modulus.scale_loop iter m factor value out)
    (done := Result.ok) (fun iter s => by rw [FieldTower.word.Modulus.scale_loop]; rfl)
    (fun j r => r.val.length = value.val.length ∧ ∀ i < j, (nats r.val)[i]? = some (F i)) _ ?_ ?_ _ 0#usize _ rfl (by simp)
    ⟨same, by simp⟩
  · intro r inv
    rw [spec_ok, nats_length]
    exact filled (by rw [nats_length]; exact inv.1) fun i hi => inv.2 i (by simpa using hi)
  · intro j rest r hj inv next
    have hj' : j.val < value.val.length := by simpa using hj
    step as ⟨i, h0⟩
    simp only [lift, bind_ok]
    apply spec_bind (reduce_spec hm _); intro i2 h2
    apply spec_bind (Slice.update_spec r j i2 (by simp only [Slice.length]; omega)); intro a ha
    apply next
    rw [ha, Slice.set_val_eq, set_nats]
    refine ⟨by rw [List.length_set]; exact inv.1, set_filled inv.2 (by rw [nats_length]; omega) ?_⟩
    rw [h2, wrapping_mul_val, h0, nats_index]

end FieldTowerVerification.Kernel
