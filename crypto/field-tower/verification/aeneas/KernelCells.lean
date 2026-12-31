import KernelLoops

/-! The extracted code of `src/word.rs` for one cell, for all cells of an operand, and for deferred sums. -/

namespace FieldTowerVerification.Kernel

open Aeneas Aeneas.Std Aeneas.Std.WP
open WordKernel (word wrappingSub)

/-! ## One cell -/

theorem fill_rows_spec {K1 POWERS : Usize} {A : Type} {f : core.ops.range.Range Usize → Std.Array (Std.Array U64 K1) POWERS → Result A}
    {next : Usize → core.ops.range.Range Usize → Std.Array (Std.Array U64 K1) POWERS → Result A}
    {done : Std.Array (Std.Array U64 K1) POWERS → Result A} {value : Usize → Result (Std.Array U64 K1)} {F : Nat → List Nat} {Q : A → Prop}
    (unfold_f : ∀ iter s, f iter s = do
      let (o, rest) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
      match o with
      | none => done s
      | some j => next j rest s)
    (body : ∀ j rest s, next j rest s = do
      let row ← value j
      let s' ← Array.update s j row
      f rest s')
    (values : ∀ j : Usize, j.val < POWERS.val → value j ⦃ row => nats row.val = F j.val ⦄)
    (finish : ∀ rows, table rows = (List.range POWERS.val).map F → done rows ⦃ a => Q a ⦄) (rows) :
    f { start := 0#usize, «end» := POWERS } rows ⦃ a => Q a ⦄ := by
  have hr := rows.property
  refine range_spec unfold_f (fun j now => ∀ q < j, (table now)[q]? = some (F q)) POWERS ?_ ?_ _ 0#usize rows rfl (by simp) (by simp)
  · intro now inv
    apply finish
    apply List.ext_getElem?
    intro q
    by_cases hq : q < POWERS.val
    · rw [inv q hq, List.getElem?_map, List.getElem?_range hq]; rfl
    · rw [List.getElem?_eq_none (by rw [table_length]; omega), List.getElem?_eq_none (by simp; omega)]
  · intro j rest now hj inv next_spec
    have hn := now.property
    rw [body]
    apply spec_bind (values j hj); intro row h_row
    step as ⟨now', h⟩
    apply next_spec
    intro q hq
    rw [h, table, Array.set_val_eq, List.map_set, List.getElem?_set]
    split
    · next eq =>
      subst eq
      rw [ite_eq_left (by rw [List.length_map]; omega), h_row]
    · next ne => exact inv q (by omega)

theorem cell_product_spec {K1 K2 A B POWERS : Usize} {s : FieldTower.word.Shape K1 K2} (hm : IsModulus s.modulus)
    (hk : 1 ≤ K1.val ∧ K1.val ≤ 4) (ha : 0 < A.val) (hb : 0 < B.val) (powers : POWERS.val = A.val + B.val - 1) (x y out : Slice U64)
    (hx : A.val * K1.val ≤ x.val.length) (hy : B.val * K1.val ≤ y.val.length)
    (size : out.val.length = min POWERS.val K2.val * K1.val) :
    FieldTower.word.Shape.cell_product A B POWERS s x y out ⦃ r => nats r.val = (shape s).join s.modulus.p.val
      ((List.range (A.val + B.val - 1)).map fun power => KernelTower.foldFirst s.modulus.p.val K1.val s.r1.val
        ((shape s).row s.modulus.p.val A.val B.val (nats x.val) (nats y.val) power)) ⦄ := by
  unfold FieldTower.word.Shape.cell_product
  apply spec_bind (cell_product_rows_spec s hk hb x y hx hy (by omega) _)
  rintro ⟨s1, slots1⟩ ⟨same, h1⟩
  simp only at same h1
  subst s1
  have hs1 := slots1.property
  apply spec_bind (Pₘ := fun rows => table rows = (List.range POWERS.val).map fun power =>
    KernelTower.foldFirst s.modulus.p.val K1.val s.r1.val
      ((shape s).row s.modulus.p.val A.val B.val (nats x.val) (nats y.val) power))
  · refine fill_rows_spec (f := fun iter rows => FieldTower.word.Shape.cell_product_loop1 iter s slots1 rows) (done := Result.ok)
      (value := fun power => do let a ← Array.index_usize slots1 power; FieldTower.word.Shape.fold_first s a)
      (fun iter s => by rw [FieldTower.word.Shape.cell_product_loop1]; rfl) (fun j rest s => by simp) ?_
      (fun rows h => (spec_ok _).mpr h) _
    intro j hj
    step as ⟨a, ha⟩
    refine spec_mono (fold_first_spec hm hk a) fun r hr => ?_
    rw [hr, ha, h1 j.val (show j.val < slots1.val.length by omega) (by simp [hj])]
    congr 1
    have zero : nats ((Array.repeat POWERS (Array.repeat 7#usize 0#u64)).val[j.val]'(by simp [hj])).val = KernelTower.zeros := by
      simp only [Array.repeat_val, List.getElem_replicate]
      exact repeat_nats 7#usize 0#u64
    rw [zero]
    rfl
  · intro rows1 h2
    refine spec_mono (join_spec hm hk rows1 out size) fun r hr => ?_
    rw [hr, h2, powers]

/-- `Shape::cell_mul`. -/
theorem cell_mul_spec {K1 K2 : Usize} {s : FieldTower.word.Shape K1 K2} (hm : IsModulus s.modulus)
    (hk : 1 ≤ K1.val ∧ K1.val ≤ 4) (hk2 : 1 ≤ K2.val) {short wide : Usize} (order : short.val ≤ wide.val)
    (fits : (shape s).Fits wide.val) (x y out : Slice U64) (hx : x.val.length = (shape s).degree short.val)
    (hy : y.val.length = (shape s).degree wide.val) (size : out.val.length = (shape s).degree wide.val) :
    s.cell_mul short wide x y out ⦃ r =>
      nats r.val = (shape s).mul s.modulus.p.val short.val wide.val (nats x.val) (nats y.val) ⦄ := by
  have k : (shape s).k = K1.val := rfl
  have m : (shape s).m = K2.val := rfl
  unfold KernelTower.Shape.Fits at fits
  rw [k, m] at fits
  unfold FieldTower.word.Shape.cell_mul
  split
  · next zero =>
    subst zero
    have one : x.val.length = 1 := hx
    step as ⟨i, hi⟩
    refine spec_mono (scale_spec hm i y out (by omega)) fun r hr => ?_
    rw [hr, KernelTower.Shape.mul, ite_eq_left (by simp), hi, nats_index]
  · next positive =>
    have positive : short.val ≠ 0 := fun h => positive (UScalar.eq_of_val_eq h)
    have parts (level : Nat) (h : 1 ≤ level) : (shape s).degree level = (shape s).parts level * K1.val := by
      match level, h with
      | 1, _ => simp [KernelTower.Shape.degree, KernelTower.Shape.parts, k]
      | level + 2, _ => simp [KernelTower.Shape.degree, KernelTower.Shape.parts, k]
    rw [parts _ (by omega)] at hx hy size
    have model (A B POWERS : Usize) (ha : A.val = (shape s).parts short.val) (hb : B.val = (shape s).parts wide.val)
        (powers : POWERS.val = A.val + B.val - 1) (some_a : 0 < A.val) (some_b : 0 < B.val)
        (least : (shape s).parts wide.val = min POWERS.val K2.val) :
        FieldTower.word.Shape.cell_product A B POWERS s x y out ⦃ r =>
          nats r.val = (shape s).mul s.modulus.p.val short.val wide.val (nats x.val) (nats y.val) ⦄ := by
      refine spec_mono (cell_product_spec hm hk some_a some_b powers x y out (by rw [ha]; omega) (by rw [hb]; omega)
        (by rw [size, least])) fun r hr => ?_
      rw [hr, KernelTower.Shape.mul, ite_eq_right positive, ha, hb]
      rfl
    split
    · next eq =>
      subst eq
      have one : short.val = 1 := by have : (1#usize).val = 1 := rfl; omega
      refine model 1#usize 1#usize 1#usize ?_ ?_ rfl (by decide) (by decide) ?_ <;> simp [KernelTower.Shape.parts, one]
      omega
    · next ne =>
      have two : wide.val = 2 := by
        have : wide.val ≠ 1 := fun h => ne (UScalar.eq_of_val_eq h)
        omega
      have whole : (shape s).parts wide.val = K2.val := by simp [KernelTower.Shape.parts, two, m]
      split
      · next eq =>
        subst eq
        exact model 1#usize K2 K2 (by simp [KernelTower.Shape.parts]) whole.symm (by simp) (by decide) hk2 (by rw [whole]; omega)
      · next ne =>
        have : short.val ≠ 1 := fun h => ne (UScalar.eq_of_val_eq h)
        have two' : short.val = 2 := by omega
        have whole' : (shape s).parts short.val = K2.val := by simp [KernelTower.Shape.parts, two', m]
        split
        · next eq =>
          subst eq
          exact model 3#usize 3#usize 5#usize whole'.symm whole.symm rfl (by decide) (by decide) (by rw [whole]; rfl)
        · next ne =>
          have : K2.val ≠ 3 := fun h => ne (UScalar.eq_of_val_eq h)
          have two'' : K2.val = 2 := by omega
          exact model 2#usize 2#usize 3#usize (by rw [whole', two'']; rfl) (by rw [whole, two'']; rfl) rfl (by decide)
            (by decide) (by rw [whole, two'']; rfl)

/-! ## Cells -/

/-- The coefficients of an operand in one cell. -/
def cellOf (x : FieldTower.reduce.Operand U64) (i : Nat) : List Nat :=
  nats ((x.elements.val.drop (i * x.stride.val)).take x.degree.val)

/-- The operand has elements for the first `count` cells. -/
def Holds (x : FieldTower.reduce.Operand U64) (count : Nat) : Prop :=
  ∀ i < count, i * x.stride.val + x.degree.val ≤ x.elements.val.length

theorem cell_spec {x : FieldTower.reduce.Operand U64} {count : Nat} (holds : Holds x count) (i : Usize) (hi : i.val < count) :
    x.cell i ⦃ c => nats c.val = cellOf x i.val ∧ c.val.length = x.degree.val ⦄ := by
  have room := holds i.val hi
  have limit : x.elements.val.length ≤ Usize.max := x.elements.property
  unfold FieldTower.reduce.Operand.cell
  have : i.val * x.stride.val ≤ Usize.max := by omega
  step as ⟨i1, h1⟩
  apply spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec _ _ (by simp only [Slice.length]; omega))
  rintro s1 ⟨h2, h3⟩
  simp only [Slice.length] at h2 h3
  refine spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec _ _ (by simp only [Slice.length]; omega)) ?_
  rintro c ⟨h4, h5⟩
  simp only [Slice.length] at h4 h5
  refine ⟨?_, by simpa using h5⟩
  rw [h4, h2, h1, cellOf, List.slice, List.drop_zero, Nat.sub_zero]

theorem cells_flatten {F : Nat → List Nat} {d n : Nat} (hF : ∀ i < n, (F i).length = d) :
    ((List.range n).map F).flatten.length = n * d := by
  rw [flatten_length (k := d) (by
    intro row member; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member; exact hF i (List.mem_range.mp hi))]
  simp

/-- Writing the next cell extends the output. -/
theorem chunk_step {F : Nat → List Nat} {d j : Nat} (hF : ∀ i < j + 1, (F i).length = d) {now : List U64} {base : List Nat}
    (inv : nats now = ((List.range j).map F).flatten ++ base.drop (j * d)) (fits : (j + 1) * d ≤ base.length) {cell : List U64}
    (h : nats cell = F j) :
    nats (now.setSlice! (j * d) cell) = ((List.range (j + 1)).map F).flatten ++ base.drop ((j + 1) * d) := by
  have product : (j + 1) * d = j * d + d := Nat.succ_mul ..
  have head := cells_flatten (n := j) fun i hi => hF i (by omega)
  have size := congrArg List.length inv
  rw [nats_length, List.length_append, head, List.length_drop] at size
  have width := congrArg List.length h
  rw [nats_length, hF j (by omega)] at width
  rw [setSlice_eq _ _ _ (by omega), inv, List.take_left' head, List.drop_append, head, List.drop_eq_nil_of_le (by omega),
    List.nil_append, List.drop_drop, List.range_succ, List.map_append, List.flatten_append, h]
  simp only [List.map_cons, List.map_nil, List.flatten_singleton]
  congr 2
  omega

/-- A loop that writes one element for each cell. -/
theorem cells_loop {f : core.ops.range.Range Usize → Slice U64 → Result (Slice U64)}
    {next : Usize → core.ops.range.Range Usize → Slice U64 → Result (Slice U64)}
    (unfold_f : ∀ iter s, f iter s = do
      let (o, rest) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
      match o with
      | none => Result.ok s
      | some j => next j rest s)
    {F : Nat → List Nat} {d count : Usize} (positive : 0 < d.val) {out : Slice U64} (size : out.val.length = count.val * d.val)
    (hF : ∀ i < count.val, (F i).length = d.val)
    (body : ∀ (j : Usize) rest (now : Slice U64), j.val < count.val → now.val.length = out.val.length →
      ∀ Q : Slice U64 → Prop, (∀ now' : Slice U64, (∃ written : Slice U64, nats written.val = F j.val ∧
        now'.val = now.val.setSlice! (j.val * d.val) written.val) → f rest now' ⦃ t => Q t ⦄) →
      next j rest now ⦃ t => Q t ⦄) :
    f { start := 0#usize, «end» := count } out ⦃ r => nats r.val = ((List.range count.val).map F).flatten ⦄ := by
  refine range_spec unfold_f (fun j now => nats now.val = ((List.range j).map F).flatten ++ (nats out.val).drop (j * d.val))
    count ?_ ?_ _ 0#usize out rfl (by simp) (by simp)
  · intro now inv
    rw [spec_ok, inv, List.drop_eq_nil_of_le (by rw [nats_length]; omega), List.append_nil]
  · intro j rest now hj inv continue_spec
    have more : (j.val + 1) * d.val ≤ count.val * d.val := Nat.mul_le_mul_right _ hj
    have product : (j.val + 1) * d.val = j.val * d.val + d.val := Nat.succ_mul ..
    have length : now.val.length = out.val.length := by
      have := congrArg List.length inv
      rw [nats_length, List.length_append, cells_flatten fun i hi => hF i (by omega), List.length_drop, nats_length] at this
      omega
    refine body j rest now hj length _ fun now' h => continue_spec now' ?_
    obtain ⟨written, value, eq⟩ := h
    rw [eq]
    exact chunk_step (fun i hi => hF i (by omega)) inv (by rw [nats_length]; omega) value

/-- The part of the output for one cell, and how it is written back. -/
theorem output_spec {A : Type} {out : Slice U64} {j d : Usize} (positive : 0 < d.val) (fits : (j.val + 1) * d.val ≤ out.val.length)
    {k : Slice U64 × (Slice U64 → Slice U64) → Result A} {Q : A → Prop}
    (h : ∀ (part : Slice U64) (back : Slice U64 → Slice U64), part.val.length = d.val →
      (∀ s, (back s).val = out.val.setSlice! (j.val * d.val) s.val) → k (part, back) ⦃ a => Q a ⦄) :
    (do
      let i ← j * d
      let i1 ← j + 1#usize
      let i2 ← i1 * d
      let r ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U64) out { start := i, «end» := i2 }
      k r) ⦃ a => Q a ⦄ := by
  have product : (j.val + 1) * d.val = j.val * d.val + d.val := Nat.succ_mul ..
  have limit : out.val.length ≤ Usize.max := out.property
  have : j.val + 1 ≤ (j.val + 1) * d.val := Nat.le_mul_of_pos_right _ positive
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have : i1.val * d.val ≤ Usize.max := by rw [hi1]; omega
  step as ⟨i2, hi2⟩
  rw [hi1] at hi2
  apply spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec _ _ (by simp only [UScalar.le_equiv]; omega)
    (by simp only [Slice.length]; omega))
  rintro ⟨part, back⟩ ⟨_, length, write⟩
  simp only [Slice.length] at length
  refine h part back (by omega) fun s => ?_
  rw [write, Slice.setSlice!_val, hi]

theorem mul_ordered_spec {K1 K2 : Usize} {s : FieldTower.word.Shape K1 K2} (hm : IsModulus s.modulus)
    (hk : 1 ≤ K1.val ∧ K1.val ≤ 4) (hk2 : 1 ≤ K2.val) {count : Usize} {short wide : FieldTower.reduce.Operand U64} {out : Slice U64}
    (order : short.level.val ≤ wide.level.val) (fits : (shape s).Fits wide.level.val)
    (ds : short.degree.val = (shape s).degree short.level.val) (dw : wide.degree.val = (shape s).degree wide.level.val)
    (hs : Holds short count.val) (hw : Holds wide count.val) (size : out.val.length = count.val * wide.degree.val)
    (positive : 0 < wide.degree.val)
    (lengths : ∀ i < count.val, ((shape s).mul s.modulus.p.val short.level.val wide.level.val (cellOf short i) (cellOf wide i)).length =
      wide.degree.val) :
    s.mul_ordered count short wide out ⦃ r => nats r.val = ((List.range count.val).map fun i =>
      (shape s).mul s.modulus.p.val short.level.val wide.level.val (cellOf short i) (cellOf wide i)).flatten ⦄ := by
  unfold FieldTower.word.Shape.mul_ordered
  refine cells_loop (f := fun iter out => FieldTower.word.Shape.mul_ordered_loop iter s short.elements short.stride short.degree
    short.level wide.elements wide.stride wide.degree wide.level out)
    (fun iter s => by rw [FieldTower.word.Shape.mul_ordered_loop]; rfl) positive size lengths ?_
  intro j rest now hj length Q continue_spec
  have more : (j.val + 1) * wide.degree.val ≤ count.val * wide.degree.val := Nat.mul_le_mul_right _ hj
  refine output_spec positive (by omega) fun part back size write => ?_
  apply spec_bind (cell_spec (x := short) hs j hj); rintro x ⟨hx, lx⟩
  apply spec_bind (cell_spec (x := wide) hw j hj); rintro y ⟨hy, ly⟩
  apply spec_bind (cell_mul_spec hm hk hk2 order fits x y part (by omega) (by omega) (by omega)); intro cell h
  exact continue_spec _ ⟨cell, by rw [h, hx, hy], write cell⟩

theorem coefficient_spec (cell : Slice U64) (j : Usize) :
    FieldTower.word.coefficient cell j ⦃ r => r.val = (nats cell.val).getD j.val 0 ⦄ := by
  unfold FieldTower.word.coefficient
  dsimp only
  split
  · next lt =>
    have lt' : j.val < cell.val.length := by simpa using lt
    refine spec_mono (Slice.index_usize_spec cell j (by simpa using lt')) fun r hr => ?_
    rw [hr, nats_index]
  · next ge =>
    have ge' : cell.val.length ≤ j.val := by simpa using ge
    rw [spec_ok, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [nats_length]; exact ge')]; rfl

theorem fill_slice_spec {f : core.ops.range.Range Usize → Slice U64 → Result (Slice U64)}
    {next : Usize → core.ops.range.Range Usize → Slice U64 → Result (Slice U64)}
    (unfold_f : ∀ iter s, f iter s = do
      let (o, rest) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
      match o with
      | none => Result.ok s
      | some j => next j rest s)
    {value : Usize → Result U64} (body : ∀ j rest s, next j rest s = do
      let v ← value j
      let s' ← Slice.update s j v
      f rest s')
    {F : Nat → Nat} {n : Usize} (values : ∀ j : Usize, j.val < n.val → value j ⦃ v => v.val = F j.val ⦄) {out : Slice U64}
    (size : out.val.length = n.val) :
    f { start := 0#usize, «end» := n } out ⦃ r => nats r.val = (List.range n.val).map F ⦄ := by
  refine range_spec unfold_f (fun j r => r.val.length = n.val ∧ ∀ i < j, (nats r.val)[i]? = some (F i)) n ?_ ?_ _ 0#usize out rfl
    (by simp) ⟨size, by simp⟩
  · intro r inv
    rw [spec_ok]
    exact filled (by rw [nats_length]; exact inv.1) inv.2
  · intro j rest r hj inv continue_spec
    rw [body]
    apply spec_bind (values j hj); intro v hv
    apply spec_bind (Slice.update_spec r j v (by simp only [Slice.length]; omega)); intro a ha
    apply continue_spec
    rw [ha, Slice.set_val_eq, set_nats]
    exact ⟨by rw [List.length_set]; exact inv.1, set_filled inv.2 (by rw [nats_length]; omega) hv⟩

theorem add_cell_spec (m : FieldTower.word.Modulus) (x y out : Slice U64) :
    m.add_cell x y out ⦃ r => nats r.val = (List.range out.val.length).map fun j =>
      KernelTower.madd m.p.val ((nats x.val).getD j 0) ((nats y.val).getD j 0) ⦄ := by
  unfold FieldTower.word.Modulus.add_cell
  refine spec_mono (fill_slice_spec (f := fun iter out => FieldTower.word.Modulus.add_cell_loop iter m x y out)
    (fun iter s => by rw [FieldTower.word.Modulus.add_cell_loop]; rfl)
    (value := fun j => do
      let a ← FieldTower.word.coefficient x j
      let b ← FieldTower.word.coefficient y j
      m.add a b) (fun j rest s => by simp)
    (F := fun j => KernelTower.madd m.p.val ((nats x.val).getD j 0) ((nats y.val).getD j 0)) (n := Slice.len out) ?_ (by simp))
    fun r hr => by simpa using hr
  intro j _
  apply spec_bind (coefficient_spec x j); intro a ha
  apply spec_bind (coefficient_spec y j); intro b hb
  refine spec_mono (add_spec m a b) fun r hr => by rw [hr, ha, hb]

theorem sub_cell_spec (m : FieldTower.word.Modulus) (x y out : Slice U64) :
    m.sub_cell x y out ⦃ r => nats r.val = (List.range out.val.length).map fun j =>
      KernelTower.msub m.p.val ((nats x.val).getD j 0) ((nats y.val).getD j 0) ⦄ := by
  unfold FieldTower.word.Modulus.sub_cell
  refine spec_mono (fill_slice_spec (f := fun iter out => FieldTower.word.Modulus.sub_cell_loop iter m x y out)
    (fun iter s => by rw [FieldTower.word.Modulus.sub_cell_loop]; rfl)
    (value := fun j => do
      let a ← FieldTower.word.coefficient x j
      let b ← FieldTower.word.coefficient y j
      m.sub a b) (fun j rest s => by simp)
    (F := fun j => KernelTower.msub m.p.val ((nats x.val).getD j 0) ((nats y.val).getD j 0)) (n := Slice.len out) ?_ (by simp))
    fun r hr => by simpa using hr
  intro j _
  apply spec_bind (coefficient_spec x j); intro a ha
  apply spec_bind (coefficient_spec y j); intro b hb
  refine spec_mono (sub_spec m a b) fun r hr => by rw [hr, ha, hb]

theorem max_val (a b : Usize) : (core.cmp.impls.OrdUsize.max a b).val = max a.val b.val := by
  simp only [core.cmp.impls.OrdUsize.max]; split <;> scalar_tac

/-- Consecutive cells of two dense operands are one long cell. -/
theorem flat_cells {x y : FieldTower.reduce.Operand U64} {degree : Nat} (f : Nat → Nat → Nat) (count : Nat)
    (dx : x.degree.val = degree) (dy : y.degree.val = degree) (sx : x.stride.val = degree) (sy : y.stride.val = degree) :
    ((List.range count).map fun i => (List.range degree).map fun j => f ((cellOf x i).getD j 0) ((cellOf y i).getD j 0)).flatten =
      (List.range (count * degree)).map fun j => f ((nats x.elements.val).getD j 0) ((nats y.elements.val).getD j 0) := by
  induction count with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, ih, Nat.succ_mul, List.range_add, List.map_append, List.map_map]
    simp only [List.map_cons, List.map_nil, List.flatten_singleton]
    congr 1
    apply List.map_congr_left
    intro j member
    have hj := List.mem_range.mp member
    have read {z : FieldTower.reduce.Operand U64} (dz : z.degree.val = degree) (sz : z.stride.val = degree) :
        (cellOf z n).getD j 0 = (nats z.elements.val).getD (n * degree + j) 0 := by
      rw [cellOf, dz, sz, nats, nats, List.map_take, List.map_drop, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj,
        List.getElem?_drop, ← List.getD_eq_getElem?_getD]
    simp only [Function.comp, read dx sx, read dy sy]

/-- Dense operands are added as one cell. -/
theorem dense_spec {count degree : Usize} {x y : FieldTower.reduce.Operand U64} {out : Slice U64} (hx : Holds x count.val)
    (hy : Holds y count.val) (size : out.val.length = count.val * degree.val) (dx : x.degree.val = degree.val)
    (dy : y.degree.val = degree.val) (sx : x.stride.val = degree.val) (sy : y.stride.val = degree.val) (f : Nat → Nat → Nat)
    {op : Slice U64 → Slice U64 → Slice U64 → Result (Slice U64)} (each : ∀ a b part, op a b part ⦃ r => nats r.val =
      (List.range part.val.length).map fun j => f ((nats a.val).getD j 0) ((nats b.val).getD j 0) ⦄) :
    (do
      let len ← count * degree
      let a ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U64) x.elements { «end» := len }
      let b ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U64) y.elements { «end» := len }
      let (part, back) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U64) out { «end» := len }
      let r ← op a b part
      Result.ok (back r)) ⦃ r => nats r.val = ((List.range count.val).map fun i =>
        (List.range degree.val).map fun j => f ((cellOf x i).getD j 0) ((cellOf y i).getD j 0)).flatten ⦄ := by
  have limit : out.val.length ≤ Usize.max := out.property
  have fits {z : FieldTower.reduce.Operand U64} (hz : Holds z count.val) (dz : z.degree.val = degree.val)
      (sz : z.stride.val = degree.val) : count.val * degree.val ≤ z.elements.val.length := by
    by_cases none : count.val = 0
    · rw [none]; omega
    · have last := hz (count.val - 1) (by omega)
      have : (count.val - 1 + 1) * degree.val = (count.val - 1) * degree.val + degree.val := Nat.succ_mul ..
      rw [Nat.sub_add_cancel (by omega)] at this
      rw [dz, sz] at last
      omega
  have lx := fits hx dx sx
  have ly := fits hy dy sy
  step as ⟨len, h_len⟩
  apply spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec _ _ (by simp only [Slice.length]; omega))
  rintro a ⟨ha, _⟩
  apply spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec _ _ (by simp only [Slice.length]; omega))
  rintro b ⟨hb, _⟩
  apply spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec _ _ (by simp only [Slice.length]; omega))
  rintro ⟨part, back⟩ ⟨_, length, write⟩
  simp only [Slice.length] at length
  apply spec_bind (each a b part); intro r hr
  refine (spec_ok _).mpr ?_
  have whole : r.val.length = len.val := by
    have := congrArg List.length hr
    simpa [length] using this
  rw [write, setSlice_eq _ _ _ (by omega), List.drop_eq_nil_of_le (by rw [nats_length]; omega), List.append_nil, List.take_zero,
    List.nil_append, hr, length, flat_cells f count.val dx dy sx sy, h_len]
  apply List.map_congr_left
  intro j member
  have hj := List.mem_range.mp member
  have read {z : List U64} {c : Slice U64} (h : c.val = z.slice 0 len.val) : (nats c.val).getD j 0 = (nats z).getD j 0 := by
    rw [h, List.slice, List.drop_zero, Nat.sub_zero, nats, nats, List.map_take, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD]
  rw [read ha, read hb]

theorem add_each_spec (m : FieldTower.word.Modulus) {count degree : Usize} {x y : FieldTower.reduce.Operand U64} {out : Slice U64}
    (hx : Holds x count.val) (hy : Holds y count.val) (positive : 0 < degree.val) (size : out.val.length = count.val * degree.val) :
    m.add_each degree count x y out ⦃ r => nats r.val = ((List.range count.val).map fun i =>
      (List.range degree.val).map fun j => KernelTower.madd m.p.val ((cellOf x i).getD j 0) ((cellOf y i).getD j 0)).flatten ⦄ := by
  unfold FieldTower.word.Modulus.add_each
  refine cells_loop (f := fun iter out => FieldTower.word.Modulus.add_each_loop iter m degree x.elements x.stride x.degree
    x.level y.elements y.stride y.degree y.level out)
    (fun iter s => by rw [FieldTower.word.Modulus.add_each_loop]; rfl) positive size (fun i _ => by simp) ?_
  intro j rest now hj length Q continue_spec
  have more : (j.val + 1) * degree.val ≤ count.val * degree.val := Nat.mul_le_mul_right _ hj
  apply spec_bind (cell_spec (x := x) hx j hj); rintro a ⟨ha, _⟩
  apply spec_bind (cell_spec (x := y) hy j hj); rintro b ⟨hb, _⟩
  refine output_spec positive (by omega) fun part back size write => ?_
  apply spec_bind (add_cell_spec m a b part); intro cell h
  exact continue_spec _ ⟨cell, by rw [h, ha, hb, size], write cell⟩

theorem add_cells_spec (m : FieldTower.word.Modulus) {count : Usize} {x y : FieldTower.reduce.Operand U64} {out : Slice U64}
    (hx : Holds x count.val) (hy : Holds y count.val) (positive : 0 < x.degree.val)
    (size : out.val.length = count.val * max x.degree.val y.degree.val) :
    m.add_cells count x y out ⦃ r => nats r.val = ((List.range count.val).map fun i =>
      (List.range (max x.degree.val y.degree.val)).map fun j =>
        KernelTower.madd m.p.val ((cellOf x i).getD j 0) ((cellOf y i).getD j 0)).flatten ⦄ := by
  unfold FieldTower.word.Modulus.add_cells
  simp only [lift, bind_ok]
  rw [← max_val] at size ⊢
  have positive : 0 < (core.cmp.impls.OrdUsize.max x.degree y.degree).val := by rw [max_val]; omega
  have largest := max_val x.degree y.degree
  generalize core.cmp.impls.OrdUsize.max x.degree y.degree = degree at size positive largest ⊢
  have each := add_each_spec m hx hy positive size
  split
  · next sx =>
    split
    · next sy =>
      split
      · next same =>
        have dx : x.degree.val = degree.val := by rw [largest, same]; simp
        have dy : y.degree.val = degree.val := by rw [largest, same]; simp
        have sx' : x.stride.val = degree.val := congrArg UScalar.val sx
        have sy' : y.stride.val = degree.val := congrArg UScalar.val sy
        exact dense_spec hx hy size dx dy sx' sy' _ (add_cell_spec m)
      · exact each
    · exact each
  · exact each

theorem sub_each_spec (m : FieldTower.word.Modulus) {count degree : Usize} {x y : FieldTower.reduce.Operand U64} {out : Slice U64}
    (hx : Holds x count.val) (hy : Holds y count.val) (positive : 0 < degree.val) (size : out.val.length = count.val * degree.val) :
    m.sub_each degree count x y out ⦃ r => nats r.val = ((List.range count.val).map fun i =>
      (List.range degree.val).map fun j => KernelTower.msub m.p.val ((cellOf x i).getD j 0) ((cellOf y i).getD j 0)).flatten ⦄ := by
  unfold FieldTower.word.Modulus.sub_each
  refine cells_loop (f := fun iter out => FieldTower.word.Modulus.sub_each_loop iter m degree x.elements x.stride x.degree
    x.level y.elements y.stride y.degree y.level out)
    (fun iter s => by rw [FieldTower.word.Modulus.sub_each_loop]; rfl) positive size (fun i _ => by simp) ?_
  intro j rest now hj length Q continue_spec
  have more : (j.val + 1) * degree.val ≤ count.val * degree.val := Nat.mul_le_mul_right _ hj
  apply spec_bind (cell_spec (x := x) hx j hj); rintro a ⟨ha, _⟩
  apply spec_bind (cell_spec (x := y) hy j hj); rintro b ⟨hb, _⟩
  refine output_spec positive (by omega) fun part back size write => ?_
  apply spec_bind (sub_cell_spec m a b part); intro cell h
  exact continue_spec _ ⟨cell, by rw [h, ha, hb, size], write cell⟩

theorem sub_cells_spec (m : FieldTower.word.Modulus) {count : Usize} {x y : FieldTower.reduce.Operand U64} {out : Slice U64}
    (hx : Holds x count.val) (hy : Holds y count.val) (positive : 0 < x.degree.val)
    (size : out.val.length = count.val * max x.degree.val y.degree.val) :
    m.sub_cells count x y out ⦃ r => nats r.val = ((List.range count.val).map fun i =>
      (List.range (max x.degree.val y.degree.val)).map fun j =>
        KernelTower.msub m.p.val ((cellOf x i).getD j 0) ((cellOf y i).getD j 0)).flatten ⦄ := by
  unfold FieldTower.word.Modulus.sub_cells
  simp only [lift, bind_ok]
  rw [← max_val] at size ⊢
  have positive : 0 < (core.cmp.impls.OrdUsize.max x.degree y.degree).val := by rw [max_val]; omega
  have largest := max_val x.degree y.degree
  generalize core.cmp.impls.OrdUsize.max x.degree y.degree = degree at size positive largest ⊢
  have each := sub_each_spec m hx hy positive size
  split
  · next sx =>
    split
    · next sy =>
      split
      · next same =>
        have dx : x.degree.val = degree.val := by rw [largest, same]; simp
        have dy : y.degree.val = degree.val := by rw [largest, same]; simp
        have sx' : x.stride.val = degree.val := congrArg UScalar.val sx
        have sy' : y.stride.val = degree.val := congrArg UScalar.val sy
        exact dense_spec hx hy size dx dy sx' sy' _ (sub_cell_spec m)
      · exact each
    · exact each
  · exact each

/-! ## Sums over the cells -/

/-- The operands of the first `n` cells. -/
def cellsOf (x y : FieldTower.reduce.Operand U64) (n : Nat) : List (List Nat × List Nat) :=
  (List.range n).map fun i => (cellOf x i, cellOf y i)

theorem cellsOf_succ (x y : FieldTower.reduce.Operand U64) (n : Nat) :
    cellsOf x y (n + 1) = cellsOf x y n ++ [(cellOf x n, cellOf y n)] := by
  simp [cellsOf, List.range_succ]

theorem cell_sums_spec {K1 K2 A B POWERS : Usize} {s : FieldTower.word.Shape K1 K2} (hm : IsModulus s.modulus)
    (hk : 1 ≤ K1.val ∧ K1.val ≤ 4) (ha : 0 < A.val) (hb : 0 < B.val) (powers : POWERS.val = A.val + B.val - 1) {count : Usize}
    {x y : FieldTower.reduce.Operand U64} {out : Slice U64} (hx : Holds x count.val) (hy : Holds y count.val)
    (dx : A.val * K1.val ≤ x.degree.val) (dy : B.val * K1.val ≤ y.degree.val)
    (size : out.val.length = min POWERS.val K2.val * K1.val) :
    s.cell_sums A B POWERS count x y out ⦃ r => nats r.val = (shape s).join s.modulus.p.val
      ((List.range (A.val + B.val - 1)).map fun power => KernelTower.foldFirst s.modulus.p.val K1.val s.r1.val
        (((shape s).wideRow A.val B.val (cellsOf x y count.val) power).map (WordKernel.reduceWide s.modulus.p.val))) ⦄ := by
  unfold FieldTower.word.Shape.cell_sums
  apply spec_bind (Pₘ := fun sums => ∀ q (h : q < sums.val.length),
    nats sums.val[q].val = (shape s).wideRow A.val B.val (cellsOf x y count.val) q)
  · refine range_spec (f := fun iter sums => FieldTower.word.Shape.cell_sums_loop0 K1 K2 A B iter x.elements x.stride x.degree x.level
      y.elements y.stride y.degree y.level sums)
      (done := Result.ok) (fun iter s => by rw [FieldTower.word.Shape.cell_sums_loop0]; rfl)
      (fun n (sums : Std.Array (Std.Array U128 7#usize) POWERS) => ∀ q (h : q < sums.val.length),
        nats sums.val[q].val = (shape s).wideRow A.val B.val (cellsOf x y n) q)
      count (fun r inv => (spec_ok _).mpr inv) ?_ _ 0#usize _ rfl (by simp) ?_
    · intro i rest now hi inv next
      have hn := now.property
      apply spec_bind (cell_spec (x := x) hx i hi); rintro a ⟨h1, l1⟩
      apply spec_bind (cell_spec (x := y) hy i hi); rintro b ⟨h2, l2⟩
      apply spec_bind (add_products_spec K2 hk a b (by omega) (by omega) (by omega) now); intro now' h
      have hn' := now'.property
      apply next
      intro q hq
      rw [h q hq (by omega), inv q (by omega), h1, h2, cellsOf_succ, KernelTower.Shape.wideRow, KernelTower.Shape.wideRow,
        List.foldl_append]
      rfl
    · intro q h
      simp only [Array.repeat_val, List.getElem_replicate]
      exact repeat_nats 7#usize 0#u128
  intro sums h1
  have hs := sums.property
  apply spec_bind (Pₘ := fun r => r.1 = s ∧ table r.2 = (List.range POWERS.val).map fun power =>
    KernelTower.foldFirst s.modulus.p.val K1.val s.r1.val
      (((shape s).wideRow A.val B.val (cellsOf x y count.val) power).map (WordKernel.reduceWide s.modulus.p.val)))
  · refine fill_rows_spec (f := fun iter rows => FieldTower.word.Shape.cell_sums_loop1 iter s sums rows)
      (done := fun rows => Result.ok (s, rows))
      (value := fun power => do
        let a ← Array.index_usize sums power
        let slots ← s.modulus.reduce_slots a
        FieldTower.word.Shape.fold_first s slots)
      (fun iter s => by rw [FieldTower.word.Shape.cell_sums_loop1]; rfl) (fun j rest s => by simp) ?_
      (fun rows h => (spec_ok _).mpr ⟨rfl, h⟩) _
    intro j hj
    step as ⟨a, ha⟩
    apply spec_bind (reduce_slots_spec hm a); intro slots h
    refine spec_mono (fold_first_spec hm hk slots) fun r hr => ?_
    rw [hr, h, ha, h1 j.val (by omega)]
  · rintro ⟨s1, rows1⟩ ⟨same, h2⟩
    simp only at same h2
    subst s1
    refine spec_mono (join_spec hm hk rows1 out size) fun r hr => ?_
    rw [hr, h2, powers]

theorem add_scaled_spec {D : Usize} (K1 K2 : Usize) (x y : Slice U64) (sums : Std.Array U128 D) (hx : 0 < x.val.length)
    (hy : y.val.length = D.val) :
    FieldTower.word.Shape.add_scaled K1 K2 x y sums ⦃ r => nats r.val = List.zipWith (fun sum v =>
      KernelTower.waddWide sum (KernelTower.wmul ((nats x.val).getD 0 0) v)) (nats sums.val) (nats y.val) ⦄ := by
  have hs := sums.property
  unfold FieldTower.word.Shape.add_scaled
  apply spec_bind (Slice.index_usize_spec x 0#usize (by simpa using hx)); intro factor hf
  rw [range_zip _ (by rw [nats_length, nats_length]; omega), nats_length, hs]
  let F := fun j => KernelTower.waddWide ((nats sums.val).getD j 0) (KernelTower.wmul ((nats x.val).getD 0 0) ((nats y.val).getD j 0))
  refine range_spec (f := fun iter sums => FieldTower.word.Shape.add_scaled_loop iter y sums factor)
    (done := Result.ok) (fun iter s => by rw [FieldTower.word.Shape.add_scaled_loop]; rfl)
    (fun j r => (∀ i < j, (nats r.val)[i]? = some (F i)) ∧ ∀ i ≥ j, (nats r.val)[i]? = (nats sums.val)[i]?) D ?_ ?_ _ 0#usize _ rfl
    (by simp) (by simp)
  · intro r inv
    rw [spec_ok]
    exact filled (by rw [nats_length]; exact r.property) inv.1
  · intro j rest now hj inv next
    have hn := now.property
    step as ⟨i, hi⟩
    apply spec_bind (Slice.index_usize_spec y j (by simp only [Slice.length]; omega)); intro i1 hi1
    simp only [lift, bind_ok]
    step as ⟨a, ha⟩
    have same : i.val = (nats sums.val).getD j.val 0 := by
      have := inv.2 j.val (Nat.le_refl _)
      rw [nats_getElem? _ _ (by omega)] at this
      rw [List.getD_eq_getElem?_getD, ← this, hi]; rfl
    apply next
    rw [ha, Array.set_val_eq, set_nats]
    refine ⟨set_filled inv.1 (by rw [nats_length]; omega) ?_, fun i hi => ?_⟩
    · rw [wide_add_val, wrapping_mul_val, same, hf, hi1, nats_index, nats_index]
      rfl
    · rw [List.getElem?_set_ne (by omega)]
      exact inv.2 i (by omega)

theorem scaled_sums_spec {K1 K2 D : Usize} {s : FieldTower.word.Shape K1 K2} (hm : IsModulus s.modulus) {count : Usize}
    {x y : FieldTower.reduce.Operand U64} {out : Slice U64} (hx : Holds x count.val) (hy : Holds y count.val)
    (dx : 0 < x.degree.val) (dy : y.degree.val = D.val) (size : out.val.length = D.val) :
    s.scaled_sums D count x y out ⦃ r => nats r.val = ((cellsOf x y count.val).foldl (fun sums c =>
      List.zipWith (fun sum v => KernelTower.waddWide sum (KernelTower.wmul (c.1.getD 0 0) v)) sums c.2)
      (List.replicate D.val 0)).map (WordKernel.reduceWide s.modulus.p.val) ⦄ := by
  unfold FieldTower.word.Shape.scaled_sums
  apply spec_bind (Pₘ := fun sums => nats sums.val = (cellsOf x y count.val).foldl (fun sums c =>
      List.zipWith (fun sum v => KernelTower.waddWide sum (KernelTower.wmul (c.1.getD 0 0) v)) sums c.2) (List.replicate D.val 0))
  · refine range_spec (f := fun iter sums => FieldTower.word.Shape.scaled_sums_loop0 K1 K2 iter x.elements x.stride x.degree x.level
      y.elements y.stride y.degree y.level sums)
      (done := Result.ok) (fun iter s => by rw [FieldTower.word.Shape.scaled_sums_loop0]; rfl)
      (fun n (sums : Std.Array U128 D) => nats sums.val = (cellsOf x y n).foldl (fun sums c =>
        List.zipWith (fun sum v => KernelTower.waddWide sum (KernelTower.wmul (c.1.getD 0 0) v)) sums c.2) (List.replicate D.val 0))
      count (fun r inv => (spec_ok _).mpr inv) ?_ _ 0#usize _ rfl (by simp) (repeat_nats D 0#u128)
    intro i rest now hi inv next
    apply spec_bind (cell_spec (x := x) hx i hi); rintro a ⟨h1, l1⟩
    apply spec_bind (cell_spec (x := y) hy i hi); rintro b ⟨h2, l2⟩
    apply spec_bind (add_scaled_spec K1 K2 a b now (by omega) (by omega)); intro now' h
    apply next
    rw [h, inv, h1, h2, cellsOf_succ, List.foldl_append]
    rfl
  · intro sums h1
    have hs := sums.property
    rw [← h1, range_map, nats_length, hs]
    refine fill_slice_spec (f := fun iter out => FieldTower.word.Shape.scaled_sums_loop1 iter s out sums)
      (fun iter s => by rw [FieldTower.word.Shape.scaled_sums_loop1]; rfl)
      (value := fun j => do
        let i ← Array.index_usize sums j
        s.modulus.reduce_wide i) (fun j rest s => by simp) ?_ size
    intro j hj
    step as ⟨i, hi⟩
    refine spec_mono (reduce_wide_spec hm i) fun r hr => ?_
    rw [hr, hi, nats_index]

end FieldTowerVerification.Kernel
