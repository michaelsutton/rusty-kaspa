import KernelLoops
import Encodings

/-! The extracted `Reduction::result_level` computes `Encodings.resultLevel` and does not panic. -/

namespace FieldTowerVerification.Levels

open Aeneas Aeneas.Std Aeneas.Std.WP
open Encodings (resultLevel writeLevel)

def opOf : FieldTower.FieldOp → LinearReduction.Op
  | .Add => .add
  | .Sub => .sub
  | .Mul => .mul

def gateOf (g : FieldTower.reduce.Gate) : LinearReduction.Gate := ⟨opOf g.op, g.lhs.val, g.rhs.val⟩

/-- 256 marks a register that is not available. -/
def known (level : U16) : Option Nat := if level.val = 256 then none else some level.val

/-- The registers after `i` gates. -/
structure After (gates : List LinearReduction.Gate) (start : List (Option Nat)) (i : Nat) (levels : Std.Array U16 19#usize)
    (list : List (Option Nat)) : Prop where
  run : (gates.take i).foldlM writeLevel start = some list
  length : list.length = 3 + i
  same : ∀ j (h : j < levels.val.length), j < 3 + i → known levels.val[j] = list.getD j none
  small : ∀ j (h : j < levels.val.length), j < 3 + i → levels.val[j].val ≤ 256
  written : ∀ j (h : j < levels.val.length), 3 ≤ j → j < 3 + i → levels.val[j].val < 256

theorem fails {gates : List LinearReduction.Gate} {start list : List (Option Nat)} {i : Nat} (h : i < gates.length)
    (run : (gates.take i).foldlM writeLevel start = some list) (stops : writeLevel list gates[i] = none) :
    resultLevel gates start = none := by
  have split : gates = gates.take i ++ gates[i] :: gates.drop (i + 1) := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  unfold resultLevel
  rw [split, List.foldlM_append, run]
  simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, stops, Option.bind_none]

theorem byte_val (x : U8) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by scalar_tac)

theorem last_level_spec (gates : Slice FieldTower.reduce.Gate) (some_gates : 0 < gates.val.length) (few : gates.val.length ≤ 16)
    (start : List (Option Nat)) (levels : Std.Array U16 19#usize) (ready : After (gates.val.map gateOf) start 0 levels start) :
    FieldTower.reduce.last_level gates levels ⦃ r => r.map (·.val) = resultLevel (gates.val.map gateOf) start ⦄ := by
  have count : (gates.val.map gateOf).length = gates.val.length := List.length_map _
  have inputs : FieldTower.reduce.INPUT_REGISTERS.val = 3 := by simp [FieldTower.reduce.INPUT_REGISTERS]
  have marker : FieldTower.reduce.UNAVAILABLE.val = 256 := by simp [FieldTower.reduce.UNAVAILABLE]
  unfold FieldTower.reduce.last_level
  refine Kernel.range_spec (f := fun iter levels => FieldTower.reduce.last_level_loop iter gates levels)
    (fun iter s => by rw [FieldTower.reduce.last_level_loop]; rfl)
    (fun i levels => ∃ list, After (gates.val.map gateOf) start i levels list) _ ?_ ?_ _ 0#usize levels rfl (by simp) ⟨start, ready⟩
  · rintro now ⟨list, after⟩
    have hn : now.val.length = 19 := now.property
    have length : (Slice.len gates).val = gates.val.length := by simp
    rw [length] at after
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    simp only [lift, bind_ok]
    rw [spec_ok]
    unfold resultLevel
    have all : (gates.val.map gateOf).take gates.val.length = gates.val.map gateOf := List.take_of_length_le (by omega)
    have run := after.run
    rw [all] at run
    have small := after.written i2.val (by omega) (by omega) (by omega)
    have value := after.same i2.val (by omega) (by omega)
    rw [run, Option.bind_some, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, after.length,
      show 3 + gates.val.length - 1 = i2.val by omega, ← List.getD_eq_getElem?_getD, ← value, known, ite_eq_right (by omega),
      Option.map_some, UScalar.cast_val_eq, h3]
    exact congrArg some (Nat.mod_eq_of_lt (by simpa using small))
  · rintro i rest now hi ⟨list, after⟩ next
    have hn : now.val.length = 19 := now.property
    have hi' : i.val < gates.val.length := by simpa using hi
    have inside : i.val < (gates.val.map gateOf).length := by omega
    apply spec_bind (Slice.index_usize_spec gates i (by simpa using hi')); intro g hg
    simp only [lift, bind_ok]
    have gate : (gates.val.map gateOf)[i.val] = gateOf g := by rw [List.getElem_map, hg]
    have lhs := byte_val g.lhs
    have rhs := byte_val g.rhs
    generalize UScalar.cast .Usize g.lhs = l at lhs ⊢
    generalize UScalar.cast .Usize g.rhs = r at rhs ⊢
    step as ⟨i1, h1⟩
    have stop (h : list.getD l.val none = none ∨ list.getD r.val none = none) :
        (Result.ok none : Result (Option U8)) ⦃ t => t.map (·.val) = resultLevel (gates.val.map gateOf) start ⦄ := by
      rw [spec_ok, fails inside after.run]
      · rfl
      · rw [gate, writeLevel]
        simp only [gateOf, ← lhs, ← rhs]
        rcases h with h | h
        · rw [h]
        · rw [h]; cases list.getD l.val none <;> rfl
    have outside (j : Nat) (h : 3 + i.val ≤ j) : list.getD j none = none := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [after.length]; exact h)]; rfl
    split
    · next ge => exact stop (.inl (outside _ (by have : i1.val ≤ l.val := ge; omega)))
    next left =>
    have left : ¬i1.val ≤ l.val := left
    split
    · next ge => exact stop (.inr (outside _ (by have : i1.val ≤ r.val := ge; omega)))
    next right =>
    have right : ¬i1.val ≤ r.val := right
    step as ⟨i2, h2⟩
    have value_l := after.same l.val (by omega) (by omega)
    have value_r := after.same r.val (by omega) (by omega)
    rw [← h2, known] at value_l
    split
    · next eq => exact stop (.inl (by rw [← value_l, ite_eq_left (by rw [eq]; exact marker)]))
    next some_l =>
    have some_l : i2.val ≠ 256 := fun h => some_l (UScalar.eq_of_val_eq (h.trans marker.symm))
    step as ⟨i4, h4⟩
    rw [← h4, known] at value_r
    split
    · next eq => exact stop (.inr (by rw [← value_r, ite_eq_left (by rw [eq]; exact marker)]))
    next some_r =>
    have some_r : i4.val ≠ 256 := fun h => some_r (UScalar.eq_of_val_eq (h.trans marker.symm))
    have large : (core.cmp.impls.OrdU16.max i2 i4).val = max i2.val i4.val := by
      simp only [core.cmp.impls.OrdU16.max]; split <;> scalar_tac
    step as ⟨now', h'⟩
    rw [ite_eq_right some_l] at value_l
    rw [ite_eq_right some_r] at value_r
    have small_l := after.small l.val (by omega) (by omega)
    have small_r := after.small r.val (by omega) (by omega)
    rw [← h2] at small_l
    rw [← h4] at small_r
    have at_i : i1.val = 3 + i.val := by omega
    apply next
    refine ⟨list ++ [some (max i2.val i4.val)], ?_, ?_, ?_, ?_, ?_⟩
    · rw [← List.take_append_getElem inside, List.foldlM_append, after.run]
      simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil, gate, writeLevel, gateOf, ← lhs,
        ← rhs, ← value_l, ← value_r, Option.pure_def]
    · rw [List.length_append, after.length]; rfl
    · intro j hj inside
      subst h'
      simp only [Array.set_val_eq, List.getElem_set, at_i]
      split
      · next eq =>
        subst eq
        rw [known, large, ite_eq_right (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [after.length]),
          after.length, Nat.sub_self]
        rfl
      · next ne =>
        rw [after.same j (by omega) (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [after.length]; omega)]
    · intro j hj inside
      subst h'
      simp only [Array.set_val_eq, List.getElem_set, at_i]
      split
      · rw [large]; omega
      · exact after.small j (by omega) (by omega)
    · intro j hj above inside
      subst h'
      simp only [Array.set_val_eq, List.getElem_set, at_i]
      split
      · rw [large]; omega
      · exact after.written j (by omega) above (by omega)

/-- The level of an input. An absent one has none. -/
def inputLevel (mode : FieldTower.reduce.InputMode) (level : U8) : Option Nat :=
  match mode with
  | .Absent => none
  | _ => some level.val

/-- The inputs of a plan. -/
def inputs (plan : FieldTower.reduce.Reduction) : List (Option Nat) :=
  have levels : plan.levels.val.length = 3 := plan.levels.property
  have modes : plan.modes.val.length = 2 := plan.modes.property
  [some plan.levels.val[0].val, inputLevel plan.modes.val[0] plan.levels.val[1], inputLevel plan.modes.val[1] plan.levels.val[2]]

private theorem widen_val (x : U8) : (core.convert.num.FromU16U8.from x).val = x.val :=
  core.convert.num.FromU16U8.from_val_eq x

/-- **`Reduction::result_level` returns the level of the last register, or none if a gate reads an unavailable one.** -/
theorem result_level_spec (plan : FieldTower.reduce.Reduction) : plan.result_level ⦃ r => r.map (·.val) =
    if 0 < plan.gates.val.length ∧ plan.gates.val.length ≤ 16 then resultLevel (plan.gates.val.map gateOf) (inputs plan)
    else none ⦄ := by
  have h_levels : plan.levels.val.length = 3 := plan.levels.property
  have h_modes : plan.modes.val.length = 2 := plan.modes.property
  have most : FieldTower.reduce.MAX_GATES.val = 16 := by simp [FieldTower.reduce.MAX_GATES]
  have marker : FieldTower.reduce.UNAVAILABLE.val = 256 := by simp [FieldTower.reduce.UNAVAILABLE]
  unfold FieldTower.reduce.Reduction.result_level
  simp only [core.slice.Slice.is_empty, bind_ok]
  split
  · next empty =>
    have empty : plan.gates.val.length = 0 := by simpa using empty
    rw [spec_ok, ite_eq_right (by omega)]; rfl
  next some_gates =>
  have some_gates : 0 < plan.gates.val.length := by
    have : ¬plan.gates.val.length = 0 := by simpa using some_gates
    omega
  split
  · next many =>
    have many : 16 < plan.gates.val.length := by
      have : FieldTower.reduce.MAX_GATES.val < (Slice.len plan.gates).val := many
      simpa [most] using this
    rw [spec_ok, ite_eq_right (by omega)]; rfl
  next few =>
  have few : plan.gates.val.length ≤ 16 := by
    have : ¬FieldTower.reduce.MAX_GATES.val < (Slice.len plan.gates).val := few
    simpa [most] using this
  rw [ite_eq_left ⟨some_gates, few⟩]
  apply spec_bind (Array.index_usize_spec plan.levels 0#usize (by simp)); intro seeds h0
  apply spec_bind (Array.index_usize_spec plan.levels 1#usize (by simp)); intro a h1
  apply spec_bind (Array.index_usize_spec plan.levels 2#usize (by simp)); intro b h2
  have start (x y : U16) (l r : Option Nat) (hx : known x = l) (hy : known y = r) (sx : x.val ≤ 256) (sy : y.val ≤ 256)
      (levels : Std.Array U16 19#usize) (h : levels.val = core.convert.num.FromU16U8.from seeds :: x :: y ::
        List.replicate 16 FieldTower.reduce.UNAVAILABLE) :
      After (plan.gates.val.map gateOf) [some seeds.val, l, r] 0 levels [some seeds.val, l, r] := by
    have byte : seeds.val < 256 := by scalar_tac
    have first : known (core.convert.num.FromU16U8.from seeds) = some seeds.val := by
      rw [known, widen_val, ite_eq_right (by omega)]
    refine ⟨rfl, rfl, fun j hj inside => ?_, fun j hj inside => ?_, fun j hj above inside => by omega⟩
    · have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [h, first, hx, hy]
    · have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl
      · simp only [h, List.getElem_cons_zero, widen_val]; omega
      · simpa [h] using sx
      · simpa [h] using sy
  have level_a : known (core.convert.num.FromU16U8.from a) = some a.val ∧ (core.convert.num.FromU16U8.from a).val ≤ 256 := by
    have : a.val < 256 := by scalar_tac
    rw [known, widen_val, ite_eq_right (by omega)]; exact ⟨rfl, by omega⟩
  have level_b : known (core.convert.num.FromU16U8.from b) = some b.val ∧ (core.convert.num.FromU16U8.from b).val ≤ 256 := by
    have : b.val < 256 := by scalar_tac
    rw [known, widen_val, ite_eq_right (by omega)]; exact ⟨rfl, by omega⟩
  have missing : known FieldTower.reduce.UNAVAILABLE = none ∧ FieldTower.reduce.UNAVAILABLE.val ≤ 256 := by
    rw [known, marker]; exact ⟨rfl, Nat.le_refl _⟩
  have call (x y : U16) (l r : Option Nat) (hx : known x = l ∧ x.val ≤ 256) (hy : known y = r ∧ y.val ≤ 256)
      (same : inputs plan = [some seeds.val, l, r]) (levels : Std.Array U16 19#usize)
      (h : levels.val = core.convert.num.FromU16U8.from seeds :: x :: y :: List.replicate 16 FieldTower.reduce.UNAVAILABLE) :
      FieldTower.reduce.last_level plan.gates levels ⦃ r =>
        r.map (·.val) = resultLevel (plan.gates.val.map gateOf) (inputs plan) ⦄ := by
    rw [same]
    exact last_level_spec plan.gates some_gates few _ levels (start x y l r hx.1 hy.1 hx.2 hy.2 levels h)
  simp only [lift, bind_ok]
  apply spec_bind (Array.index_mut_usize_spec (Array.repeat 19#usize FieldTower.reduce.UNAVAILABLE) 0#usize (by simp))
  rintro ⟨_, back⟩ ⟨_, rfl⟩
  apply spec_bind (Array.index_usize_spec plan.modes 0#usize (by simp)); intro mode_a ha
  have given : ∀ mode_b, mode_b = plan.modes.val[1] →
      inputs plan = [some seeds.val, inputLevel mode_a a, inputLevel mode_b b] := by
    intro mode_b hb
    rw [hb, ha, h0, h1, h2]; rfl
  cases mode_a
  case Absent =>
    apply spec_bind (Array.index_usize_spec plan.modes 1#usize (by simp)); intro mode_b hb
    have given := given mode_b hb
    cases mode_b
    case Absent => refine call _ _ none none missing missing given _ ?_; simp [Array.repeat, List.replicate]
    all_goals
      refine spec_bind (Array.update_spec _ 2#usize _ ?_) ?_
      · simp
      rintro levels rfl
      refine call _ _ none (some b.val) missing level_b given _ ?_; simp [Array.repeat, List.replicate]
  all_goals
    refine spec_bind (Array.index_mut_usize_spec _ 1#usize ?_) ?_
    · simp
    rintro ⟨_, back⟩ ⟨_, rfl⟩
    apply spec_bind (Array.index_usize_spec plan.modes 1#usize (by simp)); intro mode_b hb
    have given := given mode_b hb
    cases mode_b
    case Absent => refine call _ _ (some a.val) none level_a missing given _ ?_; simp [Array.repeat, List.replicate]
    all_goals
      refine spec_bind (Array.update_spec _ 2#usize _ ?_) ?_
      · simp
      rintro levels rfl
      refine call _ _ (some a.val) (some b.val) level_a level_b given _ ?_; simp [Array.repeat, List.replicate]

end FieldTowerVerification.Levels

#print axioms FieldTowerVerification.Levels.result_level_spec
