import DeferredSums
import ReductionPrice

/-!
A script accepts exactly the same data with deferred reductions. The soundness of a proof system and of the script that
checks it are outside these theorems.
-/

namespace ScriptVerdict

universe u

variable {State Call Value : Type u}

/-- One step of a script. A reduction reads its operands from the state and stores its result. Any other opcode is an
arbitrary function with an arbitrary cost. -/
inductive Step (State Call Value : Type u) where
  | other (cost : State → Nat) (run : State → Option State)
  | reduce (load : State → Option Call) (store : State → Value → Option State)

/-- Run a script within a budget. The cost of a step is charged before its work, and None means that the script fails. -/
def run (reduce : Call → Value) (price : Call → Nat) : List (Step State Call Value) → Nat → State → Option State
  | [], _, state => some state
  | .other cost next :: steps, budget, state =>
    if cost state ≤ budget then (next state).bind (run reduce price steps (budget - cost state)) else none
  | .reduce load store :: steps, budget, state =>
    (load state).bind fun call =>
      if price call ≤ budget then (store state (reduce call)).bind (run reduce price steps (budget - price call)) else none

/-- **The verdict does not depend on the schedule.** Equal results and prices give the same final state for every
script, budget and witness. -/
theorem same_verdict {first second : Call → Value} (same : ∀ call, first call = second call) (price : Call → Nat)
    (steps : List (Step State Call Value)) (budget : Nat) (state : State) :
    run first price steps budget state = run second price steps budget state := by
  rw [funext same]

/-- **What was accepted stays accepted.** A lower price cannot make a script fail that fitted its budget. -/
theorem still_accepted {first second : Call → Value} (same : ∀ call, first call = second call)
    {earlier price : Call → Nat} (cheaper : ∀ call, price call ≤ earlier call)
    (steps : List (Step State Call Value)) {smaller budget : Nat} (h : smaller ≤ budget) (state result : State)
    (accepted : run first earlier steps smaller state = some result) :
    run second price steps budget state = some result := by
  induction steps generalizing smaller budget state with
  | nil => exact accepted
  | cons step steps ih =>
    cases step with
    | other cost next =>
      simp only [run] at accepted ⊢
      split at accepted
      · next fits =>
        simp only [Nat.le_trans fits h, ite_true]
        cases found : next state with
        | none => simp [found] at accepted
        | some state' =>
          simp only [found, Option.bind_some] at accepted ⊢
          exact ih (by omega) state' accepted
      · contradiction
    | reduce load store =>
      simp only [run] at accepted ⊢
      cases found : load state with
      | none => simp [found] at accepted
      | some call =>
        have less := cheaper call
        simp only [found, Option.bind_some] at accepted ⊢
        split at accepted
        · next fits =>
          have enough : price call ≤ budget := by omega
          simp only [enough, ite_true, ← same call]
          cases stored : store state (first call) with
          | none => simp [stored] at accepted
          | some state' =>
            simp only [stored, Option.bind_some] at accepted ⊢
            exact ih (by omega) state' accepted
        · contradiction

/-- **No new data is accepted.** If a script accepts with the deferred reductions in any budget, it accepts with the
reference in a budget that covers its prices, with the same result. -/
theorem nothing_new {first second : Call → Value} (same : ∀ call, first call = second call)
    (price earlier : Call → Nat) (steps : List (Step State Call Value)) (budget : Nat) (state result : State)
    (accepted : run second price steps budget state = some result) :
    ∃ larger, run first earlier steps larger state = some result := by
  induction steps generalizing budget state with
  | nil => exact ⟨0, accepted⟩
  | cons step steps ih =>
    cases step with
    | other cost next =>
      simp only [run] at accepted
      split at accepted
      · cases found : next state with
        | none => simp [found] at accepted
        | some state' =>
          simp only [found, Option.bind_some] at accepted
          obtain ⟨larger, ok⟩ := ih _ state' accepted
          refine ⟨cost state + larger, ?_⟩
          simp only [run, found, Option.bind_some, Nat.le_add_right, ite_true, Nat.add_sub_cancel_left, ok]
      · contradiction
    | reduce load store =>
      simp only [run] at accepted
      cases found : load state with
      | none => simp [found] at accepted
      | some call =>
        simp only [found, Option.bind_some] at accepted
        split at accepted
        · cases stored : store state (second call) with
          | none => simp [stored] at accepted
          | some state' =>
            simp only [stored, Option.bind_some] at accepted
            obtain ⟨larger, ok⟩ := ih _ state' accepted
            refine ⟨earlier call + larger, ?_⟩
            simp only [run, found, Option.bind_some, Nat.le_add_right, ite_true, Nat.add_sub_cancel_left, same call,
              stored, ok]
        · contradiction

/-! ## Reductions over a tower -/

section Tower

open TowerSpec LinearReduction

variable {R : Type u} [Lean.Grind.CommRing R]

/-- A reduction that the engine accepted: valid gates over a valid tower, and columns that share their scalars.
`step`, `first` and `fuel` are how the implementation cuts the columns. -/
structure Reduction (t : Tower R) where
  gates : Gates
  wellFormed : WellFormed gates
  scalarA : Bool
  scalarB : Bool
  seeds : List t.Element
  /-- The active columns of each row, in the order of the traversal. -/
  rows : List (List (t.Element × t.Element))
  shared : ∀ columns ∈ rows, SharesScalars scalarA scalarB columns
  step : Nat
  first : Nat
  fuel : Nat

def reference (t : Tower R) (h : t.Valid) (r : Reduction t) : List t.Element :=
  letI := t.elementRing h
  List.zipWith (byGates r.gates) r.seeds r.rows

/-- The engine defers the reductions if `defer` is set and the plan is linear in the state. -/
def engine (t : Tower R) (h : t.Valid) (defer : Bool) (r : Reduction t) : List t.Element :=
  letI := t.elementRing h
  match if defer then expand r.gates r.scalarA r.scalarB else none with
  | some e => List.zipWith (deferred r.gates e r.step r.first r.fuel) r.seeds r.rows
  | none => reference t h r

private theorem zipWith_congr {A B C : Type u} {f g : A → B → C} (as : List A) (bs : List B)
    (h : ∀ a, ∀ b ∈ bs, f a b = g a b) : List.zipWith f as bs = List.zipWith g as bs := by
  induction as generalizing bs with
  | nil => rfl
  | cons a as ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      rw [List.zipWith_cons_cons, List.zipWith_cons_cons, h a b (List.mem_cons_self ..),
        ih bs fun a b member => h a b (List.mem_cons_of_mem _ member)]

/-- The engine returns the coefficients of one gate at a time for every reduction. -/
theorem engine_eq_reference (t : Tower R) (h : t.Valid) (defer : Bool) (r : Reduction t) :
    engine t h defer r = reference t h r := by
  unfold engine
  split
  · next e found =>
    have expanded : expand r.gates r.scalarA r.scalarB = some e := by
      cases defer <;> simp_all
    exact zipWith_congr _ _ fun s columns member =>
      t.reduce_correct h r.gates r.wellFormed _ _ e expanded _ _ _ s columns (r.shared columns member)
  · rfl

/-- **A script with the engine's reductions has the verdict of the reference**, whatever the witness contains. -/
theorem engine_verdict (t : Tower R) (h : t.Valid) (defer : Reduction t → Bool) (price : Reduction t → Nat)
    (steps : List (Step State (Reduction t) (List t.Element))) (budget : Nat) (state : State) :
    run (fun r => engine t h (defer r) r) price steps budget state = run (reference t h) price steps budget state :=
  same_verdict (fun r => engine_eq_reference t h (defer r) r) price steps budget state

end Tower

/-! ## Zero seeds -/

/-- The length check of `decode_plan` and `reduction_units` for the seeds. -/
def seedsAccepted (zeroFlag : Bool) (length rows width : Nat) : Bool :=
  zeroFlag == (length == 0) && (length == 0 || length == rows * width)

/-- **Data cannot turn seeds into zeros.** Without the flag in the plan, the seeds must be present and complete. -/
theorem seeds_present {length rows width : Nat} (h : seedsAccepted false length rows width = true) :
    0 < length ∧ length = rows * width := by
  simp [seedsAccepted] at h
  omega

#print axioms same_verdict
#print axioms still_accepted
#print axioms nothing_new
#print axioms engine_eq_reference
#print axioms engine_verdict
#print axioms seeds_present

end ScriptVerdict
