/-!
A plan that is linear in its state has the same result when its reductions are deferred, in every commutative ring and
for every plan, input, mask, direction and number of powers. `src/linear.rs` implements this schedule.
-/

namespace LinearReduction

universe u

inductive Op where
  | add | sub | mul
  deriving DecidableEq, Repr

structure Gate where
  op : Op
  lhs : Nat
  rhs : Nat
  deriving DecidableEq, Repr

/-- Gate `i` writes register `3 + i`. -/
abbrev Gates := List Gate

def WellFormed (gates : Gates) : Prop :=
  ∀ i (h : i < gates.length), gates[i].lhs < 3 + i ∧ gates[i].rhs < 3 + i

instance (gates : Gates) : Decidable (WellFormed gates) :=
  inferInstanceAs (Decidable (∀ i (_ : i < gates.length), _))

section Values

variable {S : Type u} [Lean.Grind.CommRing S]

def Op.apply : Op → S → S → S
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y

/-- The specification: run the gates in order and keep every register. -/
def run (gates : Gates) (registers : List S) : List S :=
  gates.foldl (fun rs g => rs ++ [g.op.apply (rs.getD g.lhs 0) (rs.getD g.rhs 0)]) registers

/-- One cell of a reduction: the last register after all gates. -/
def cell (gates : Gates) (s a b : S) : S :=
  (run gates [s, a, b]).getLastD 0

/-- The value of one register, computed from the gate that writes it. -/
def value (gates : Gates) (s a b : S) : Nat → Nat → S
  | _, 0 => s
  | _, 1 => a
  | _, 2 => b
  | 0, _ => 0
  | fuel + 1, r + 3 =>
    match gates[r]? with
    | none => 0
    | some g => g.op.apply (value gates s a b fuel g.lhs) (value gates s a b fuel g.rhs)

theorem value_fuel (gates : Gates) (wf : WellFormed gates) (s a b : S) (r f g : Nat)
    (hf : r < f + 3) (hg : r < g + 3) : value gates s a b f r = value gates s a b g r := by
  induction r using Nat.strongRecOn generalizing f g with
  | ind r ih =>
    match r, f, g with
    | 0, _, _ => simp [value]
    | 1, _, _ => simp [value]
    | 2, _, _ => simp [value]
    | r + 3, 0, _ => omega
    | r + 3, _, 0 => omega
    | r + 3, f + 1, g + 1 =>
      simp only [value]
      cases h : gates[r]? with
      | none => rfl
      | some gate =>
        obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp h
        have early := wf r inside
        simp only
        rw [ih _ (by omega) f g (by omega) (by omega), ih _ (by omega) f g (by omega) (by omega)]

def reg (gates : Gates) (s a b : S) (r : Nat) : S := value gates s a b r r

theorem reg_gate (gates : Gates) (wf : WellFormed gates) (s a b : S) (r : Nat) (g : Gate)
    (h : gates[r]? = some g) :
    reg gates s a b (r + 3) = g.op.apply (reg gates s a b g.lhs) (reg gates s a b g.rhs) := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp h
  have early := wf r inside
  simp only [reg]
  rw [show value gates s a b (r + 3) (r + 3) =
      gates[r].op.apply (value gates s a b (r + 2) gates[r].lhs) (value gates s a b (r + 2) gates[r].rhs) by
    simp only [value, h]]
  rw [value_fuel gates wf s a b gates[r].lhs (r + 2) gates[r].lhs (by omega) (by omega),
    value_fuel gates wf s a b gates[r].rhs (r + 2) gates[r].rhs (by omega) (by omega)]

private theorem run_append (gates : Gates) (g : Gate) (rs : List S) :
    run (gates ++ [g]) rs =
      run gates rs ++ [g.op.apply ((run gates rs).getD g.lhs 0) ((run gates rs).getD g.rhs 0)] := by
  simp [run, List.foldl_append]

theorem run_eq (gates : Gates) (wf : WellFormed gates) (s a b : S) (n : Nat) (hn : n ≤ gates.length) :
    run (gates.take n) [s, a, b] = (List.range (3 + n)).map (reg gates s a b) := by
  induction n with
  | zero => simp [run, List.range_succ, reg, value]
  | succ n ih =>
    have inside : n < gates.length := by omega
    have early := wf n inside
    have read (r : Nat) (h : r < 3 + n) :
        ((List.range (3 + n)).map (reg gates s a b)).getD r 0 = reg gates s a b r := by
      simp [List.getD_eq_getElem?_getD, h]
    rw [List.take_succ_eq_append_getElem inside, run_append, ih (by omega), read _ early.1, read _ early.2,
      show 3 + (n + 1) = (3 + n) + 1 by omega, List.range_succ, List.map_append]
    simp only [List.map_cons, List.map_nil]
    rw [show 3 + n = n + 3 by omega,
      reg_gate gates wf s a b n gates[n] (List.getElem?_eq_getElem inside)]

theorem cell_eq (gates : Gates) (wf : WellFormed gates) (s a b : S) :
    cell gates s a b = reg gates s a b (gates.length + 2) := by
  have all := run_eq gates wf s a b gates.length (Nat.le_refl _)
  rw [List.take_length] at all
  rw [cell, all, show 3 + gates.length = (gates.length + 2) + 1 by omega, List.range_succ, List.map_append]
  simp

end Values

/-! ## The expansion -/

/-- Whether a register depends on the state. -/
def usesState (gates : Gates) : Nat → Nat → Bool
  | _, 0 => true
  | _, 1 => false
  | _, 2 => false
  | 0, _ => false
  | fuel + 1, r + 3 =>
    match gates[r]? with
    | none => false
    | some g => usesState gates fuel g.lhs || usesState gates fuel g.rhs

/-- Whether a register comes from scalars alone, given which of A and B are scalars. -/
def isScalar (gates : Gates) (a b : Bool) : Nat → Nat → Bool
  | _, 0 => false
  | _, 1 => a
  | _, 2 => b
  | 0, _ => false
  | fuel + 1, r + 3 =>
    match gates[r]? with
    | none => false
    | some g => isScalar gates a b fuel g.lhs && isScalar gates a b fuel g.rhs

/-- `s * x + terms`, where the terms are registers with a sign and x is one if there is no factor. -/
structure Expansion where
  factor : Option Nat
  terms : List (Bool × Nat)
  deriving DecidableEq, Repr

/-- `Expansion::follow` in `linear.rs`. -/
def follow (gates : Gates) (a b : Bool) : Nat → Nat → Bool → Option Expansion
  | _, 0, negative => if negative then none else some ⟨none, []⟩
  | 0, _ + 1, _ => none
  | fuel + 1, r + 1, negative =>
    if r < 2 then none else
    match gates[r - 2]? with
    | none => none
    | some g =>
      let onLeft := usesState gates g.lhs g.lhs
      let onRight := usesState gates g.rhs g.rhs
      if onLeft == onRight then none else
      let state := if onLeft then g.lhs else g.rhs
      let other := if onLeft then g.rhs else g.lhs
      match g.op with
      | .mul =>
        if state = 0 ∧ isScalar gates a b other other = true ∧ negative = false then some ⟨some other, []⟩ else none
      | .add => (follow gates a b fuel state negative).map fun e => ⟨e.factor, e.terms ++ [(negative, other)]⟩
      | .sub =>
        (follow gates a b fuel state (negative ^^ !onLeft)).map fun e =>
          ⟨e.factor, e.terms ++ [(negative ^^ onLeft, other)]⟩

section Expansion

variable {S : Type u} [Lean.Grind.CommRing S]

def signed (negative : Bool) (x : S) : S := if negative then -x else x

def sum : List S → S
  | [] => 0
  | x :: xs => x + sum xs

theorem sum_append (xs ys : List S) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => simp only [List.nil_append, sum]; grind
  | cons x xs ih => simp only [List.cons_append, sum, ih]; grind

theorem sum_reverse (xs : List S) : sum xs.reverse = sum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.reverse_cons, sum_append, ih]; simp only [sum]; grind

def Expansion.x (e : Expansion) (gates : Gates) (s a b : S) : S :=
  match e.factor with
  | none => 1
  | some r => reg gates s a b r

def Expansion.tail (e : Expansion) (gates : Gates) (s a b : S) : S :=
  sum (e.terms.map fun t => signed t.1 (reg gates s a b t.2))

theorem usesState_fuel (gates : Gates) (wf : WellFormed gates) (r f g : Nat)
    (hf : r < f + 3) (hg : r < g + 3) : usesState gates f r = usesState gates g r := by
  induction r using Nat.strongRecOn generalizing f g with
  | ind r ih =>
    match r, f, g with
    | 0, _, _ => simp [usesState]
    | 1, _, _ => simp [usesState]
    | 2, _, _ => simp [usesState]
    | r + 3, 0, _ => omega
    | r + 3, _, 0 => omega
    | r + 3, f + 1, g + 1 =>
      simp only [usesState]
      cases h : gates[r]? with
      | none => rfl
      | some gate =>
        obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp h
        have early := wf r inside
        simp only
        rw [ih _ (by omega) f g (by omega) (by omega), ih _ (by omega) f g (by omega) (by omega)]

theorem isScalar_fuel (gates : Gates) (wf : WellFormed gates) (a b : Bool) (r f g : Nat)
    (hf : r < f + 3) (hg : r < g + 3) : isScalar gates a b f r = isScalar gates a b g r := by
  induction r using Nat.strongRecOn generalizing f g with
  | ind r ih =>
    match r, f, g with
    | 0, _, _ => simp [isScalar]
    | 1, _, _ => simp [isScalar]
    | 2, _, _ => simp [isScalar]
    | r + 3, 0, _ => omega
    | r + 3, _, 0 => omega
    | r + 3, f + 1, g + 1 =>
      simp only [isScalar]
      cases h : gates[r]? with
      | none => rfl
      | some gate =>
        obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp h
        have early := wf r inside
        simp only
        rw [ih _ (by omega) f g (by omega) (by omega), ih _ (by omega) f g (by omega) (by omega)]

/-- A register that does not use the state has the same value for every state. -/
theorem reg_of_not_usesState (gates : Gates) (wf : WellFormed gates) (s t a b : S) (r : Nat)
    (h : usesState gates r r = false) : reg gates s a b r = reg gates t a b r := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    match r with
    | 0 => simp [usesState] at h
    | 1 => simp [reg, value]
    | 2 => simp [reg, value]
    | r + 3 =>
      cases found : gates[r]? with
      | none => simp [reg, value, found]
      | some g =>
        obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp found
        have early := wf r inside
        simp only [usesState, found, Bool.or_eq_false_iff] at h
        rw [usesState_fuel gates wf _ (r + 2) gates[r].lhs (by omega) (by omega),
          usesState_fuel gates wf _ (r + 2) gates[r].rhs (by omega) (by omega)] at h
        rw [reg_gate gates wf s a b r _ found, reg_gate gates wf t a b r _ found,
          ih _ (by omega) h.1, ih _ (by omega) h.2]

/-- A register that comes from scalars alone has the same value in two columns with the same scalars. -/
theorem reg_of_isScalar (gates : Gates) (wf : WellFormed gates) (s t a b a' b' : S) (sa sb : Bool)
    (ha : sa = true → a = a') (hb : sb = true → b = b') (r : Nat)
    (h : isScalar gates sa sb r r = true) : reg gates s a b r = reg gates t a' b' r := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    match r with
    | 0 => simp [isScalar] at h
    | 1 => simp only [isScalar] at h; simp only [reg, value]; exact ha h
    | 2 => simp only [isScalar] at h; simp only [reg, value]; exact hb h
    | r + 3 =>
      cases found : gates[r]? with
      | none => simp [isScalar, found] at h
      | some g =>
        obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp found
        have early := wf r inside
        simp only [isScalar, found, Bool.and_eq_true] at h
        rw [isScalar_fuel gates wf _ _ _ (r + 2) gates[r].lhs (by omega) (by omega),
          isScalar_fuel gates wf _ _ _ (r + 2) gates[r].rhs (by omega) (by omega)] at h
        rw [reg_gate gates wf s a b r _ found, reg_gate gates wf t a' b' r _ found,
          ih _ (by omega) h.1, ih _ (by omega) h.2]

private theorem extend_correct (gates : Gates) (s a b v w : S) (m n k : Bool) (o : Nat) (e : Expansion)
    (val : signed m v = s * e.x gates s a b + e.tail gates s a b)
    (combine : signed n w = signed m v + signed k (reg gates s a b o)) :
    signed n w = s * Expansion.x ⟨e.factor, e.terms ++ [(k, o)]⟩ gates s a b +
      Expansion.tail ⟨e.factor, e.terms ++ [(k, o)]⟩ gates s a b := by
  have same : Expansion.x ⟨e.factor, e.terms ++ [(k, o)]⟩ gates s a b = e.x gates s a b := rfl
  have more : Expansion.tail ⟨e.factor, e.terms ++ [(k, o)]⟩ gates s a b =
      e.tail gates s a b + signed k (reg gates s a b o) := by
    simp only [Expansion.tail, List.map_append, sum_append, List.map_cons, List.map_nil, sum]
    grind
  rw [same, more, combine, val]
  grind

def Follows (gates : Gates) (sa sb : Bool) (s a b : S) (r : Nat) (negative : Bool) (e : Expansion) : Prop :=
  signed negative (reg gates s a b r) = s * e.x gates s a b + e.tail gates s a b ∧
    (∀ t ∈ e.terms, usesState gates t.2 t.2 = false) ∧
    ∀ f, e.factor = some f → isScalar gates sa sb f f = true ∧ usesState gates f f = false

private theorem follows_state (gates : Gates) (sa sb : Bool) (s a b : S) :
    Follows gates sa sb s a b 0 false ⟨none, []⟩ := by
  refine ⟨?_, by simp, by simp⟩
  simp only [signed, reg, value, Expansion.x, Expansion.tail, List.map_nil, sum, Bool.false_eq_true, ite_false]
  grind

private theorem follows_term (gates : Gates) (sa sb : Bool) (s a b w : S) (r r' o : Nat) (m n k : Bool) (e : Expansion)
    (inner : Follows gates sa sb s a b r m e) (free : usesState gates o o = false)
    (is : reg gates s a b r' = w)
    (combine : signed n w = signed m (reg gates s a b r) + signed k (reg gates s a b o)) :
    Follows gates sa sb s a b r' n ⟨e.factor, e.terms ++ [(k, o)]⟩ := by
  obtain ⟨val, others, factor⟩ := inner
  refine ⟨?_, ?_, factor⟩
  · rw [is]; exact extend_correct gates s a b _ w m n k o e val combine
  · intro t member
    rcases List.mem_append.mp member with member | member
    · exact others t member
    · simp only [List.mem_singleton] at member; subst member; exact free

private theorem follows_factor (gates : Gates) (sa sb : Bool) (s a b : S) (r x : Nat)
    (is : reg gates s a b r = s * reg gates s a b x)
    (scalar : isScalar gates sa sb x x = true) (free : usesState gates x x = false) :
    Follows gates sa sb s a b r false ⟨some x, []⟩ := by
  refine ⟨?_, by simp, ?_⟩
  · simp only [signed, is, Expansion.x, Expansion.tail, List.map_nil, sum, Bool.false_eq_true, ite_false]
    grind
  · intro f hf; cases hf; exact ⟨scalar, free⟩

/-- The expansion of a register has its value, no term uses the state, and x comes from scalars alone. -/
theorem follow_correct (gates : Gates) (wf : WellFormed gates) (sa sb : Bool) (s a b : S)
    (fuel r : Nat) (negative : Bool) (e : Expansion) (h : follow gates sa sb fuel r negative = some e) :
    Follows gates sa sb s a b r negative e := by
  induction fuel generalizing r negative e with
  | zero =>
    cases r with
    | zero => cases negative <;> simp [follow] at h; subst h; exact follows_state gates sa sb s a b
    | succ r => simp [follow] at h
  | succ fuel ih =>
    cases r with
    | zero => cases negative <;> simp [follow] at h; subst h; exact follows_state gates sa sb s a b
    | succ r =>
      simp only [follow] at h
      split at h
      · contradiction
      next big =>
      obtain ⟨i, rfl⟩ : ∃ i, r = i + 2 := ⟨r - 2, by omega⟩
      simp only [Nat.add_sub_cancel] at h
      cases found : gates[i]? with
      | none => simp [found] at h
      | some g =>
        simp only [found] at h
        have step := reg_gate gates wf s a b i g found
        split at h
        · contradiction
        next differ =>
        cases left : usesState gates g.lhs g.lhs <;> cases right : usesState gates g.rhs g.rhs <;>
          simp only [left, right, beq_self_eq_true, not_true_eq_false] at differ
        · simp only [left, Bool.false_eq_true, ite_false] at h
          cases op : g.op <;> simp only [op] at h step
          · obtain ⟨inner, eq, rfl⟩ := Option.map_eq_some_iff.mp h
            refine follows_term gates sa sb s a b _ _ _ _ _ _ _ inner (ih _ _ _ eq) left step ?_
            cases negative <;> simp only [signed, Op.apply, Bool.false_eq_true, ite_false, ite_true] <;> grind
          · obtain ⟨inner, eq, rfl⟩ := Option.map_eq_some_iff.mp h
            refine follows_term gates sa sb s a b _ _ _ _ _ _ _ inner (ih _ _ _ eq) left step ?_
            cases negative <;> simp [signed, Op.apply] <;> grind
          · split at h
            · next cond =>
              cases h
              rw [cond.2.2]
              refine follows_factor gates sa sb s a b _ _ ?_ cond.2.1 left
              rw [step, cond.1]
              simp only [Op.apply, reg, value]
              grind
            · contradiction
        · simp only [left, ite_true] at h
          cases op : g.op <;> simp only [op] at h step
          · obtain ⟨inner, eq, rfl⟩ := Option.map_eq_some_iff.mp h
            refine follows_term gates sa sb s a b _ _ _ _ _ _ _ inner (ih _ _ _ eq) right step ?_
            cases negative <;> simp only [signed, Op.apply, Bool.false_eq_true, ite_false, ite_true] <;> grind
          · obtain ⟨inner, eq, rfl⟩ := Option.map_eq_some_iff.mp h
            refine follows_term gates sa sb s a b _ _ _ _ _ _ _ inner (ih _ _ _ eq) right step ?_
            cases negative <;> simp [signed, Op.apply] <;> grind
          · split at h
            · next cond =>
              cases h
              rw [cond.2.2]
              refine follows_factor gates sa sb s a b _ _ ?_ cond.2.1 right
              rw [step, cond.1]
              simp only [Op.apply, reg, value]
            · contradiction

end Expansion

/-! ## The schedule over many columns -/

section Schedule

variable {S : Type u} [Lean.Grind.CommRing S]

abbrev Column (S : Type u) := S × S

/-- The specification: every active column in order, one gate at a time. -/
def byGates (gates : Gates) (s : S) (columns : List (Column S)) : S :=
  columns.foldl (fun s c => cell gates s c.1 c.2) s

/-- The sum of `t * x ^ j`, where j falls to zero at the last term. -/
def weighted (x : S) : List S → S
  | [] => 0
  | t :: ts => t * x ^ ts.length + weighted x ts

def powers (x : S) : Nat → List S
  | 0 => []
  | n + 1 => x ^ n :: powers x n

/-- The weighted sum is a sum of products of two registers, like the one without a factor. -/
theorem weighted_eq_sum (x : S) (terms : List S) :
    weighted x terms = sum (List.zipWith (· * ·) (powers x terms.length) terms) := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    simp only [weighted, List.length_cons, powers, List.zipWith_cons_cons, sum, ih]
    rw [Lean.Grind.CommSemiring.mul_comm t]

/-- One block with a factor: a power of x moves the state, then the weighted terms are added. -/
def block (x : S) (s : S) (terms : List S) : S :=
  s * x ^ terms.length + weighted x terms

def cut {A : Type u} (step : Nat) : Nat → Nat → List A → List (List A)
  | 0, _, xs => [xs]
  | fuel + 1, first, xs => xs.take first :: cut step fuel step (xs.drop first)

theorem cut_flatten {A : Type u} (step fuel first : Nat) (xs : List A) :
    (cut step fuel first xs).flatten = xs := by
  induction fuel generalizing first xs with
  | zero => simp [cut]
  | succ fuel ih => simp [cut, ih]

/-- Horner's rule: a block gives the same result as its columns one by one. -/
theorem block_eq_foldl (x s : S) (terms : List S) :
    block x s terms = terms.foldl (fun s t => s * x + t) s := by
  induction terms generalizing s with
  | nil => simp only [block, weighted, List.length_nil, List.foldl_nil, Lean.Grind.Semiring.pow_zero]; grind
  | cons t ts ih =>
    rw [List.foldl_cons, ← ih]
    simp only [block, weighted, List.length_cons, Lean.Grind.Semiring.pow_succ]
    grind

/-- Any way to cut the columns into blocks gives the same result. -/
theorem blocks_eq_foldl (x s : S) (parts : List (List S)) :
    parts.foldl (block x) s = parts.flatten.foldl (fun s t => s * x + t) s := by
  induction parts generalizing s with
  | nil => rfl
  | cons part parts ih => rw [List.foldl_cons, ih, block_eq_foldl, List.flatten_cons, List.foldl_append]

theorem foldl_add (s : S) (terms : List S) : terms.foldl (fun s t => s + t) s = s + sum terms := by
  induction terms generalizing s with
  | nil => simp only [List.foldl_nil, sum]; grind
  | cons t ts ih => rw [List.foldl_cons, ih]; simp only [sum]; grind

/-- The deferred evaluation of the active columns. The terms are read with the state zero, which they do not use.
Without a factor all terms are added at once. With a factor the columns are cut into blocks of `step`. -/
def deferred (gates : Gates) (e : Expansion) (step first fuel : Nat) (s : S) (columns : List (Column S)) : S :=
  let terms := columns.map fun c => e.tail gates 0 c.1 c.2
  match columns, e.factor with
  | [], _ => s
  | _, none => s + sum terms
  | c :: _, some f => (cut step fuel first terms).foldl (block (reg gates 0 c.1 c.2 f)) s

/-- The columns agree on the inputs that are scalars. -/
def SharesScalars (sa sb : Bool) (columns : List (Column S)) : Prop :=
  ∀ c ∈ columns, ∀ d ∈ columns, (sa = true → c.1 = d.1) ∧ (sb = true → c.2 = d.2)

/-- `Tower::linear` accepts the plan with this expansion. -/
def expand (gates : Gates) (sa sb : Bool) : Option Expansion :=
  follow gates sa sb gates.length (gates.length + 2) false

/-- **The deferred evaluation has the result of one gate at a time.** The ring, the plan, the inputs and the
way the columns are cut are arbitrary. -/
theorem deferred_eq_byGates (gates : Gates) (wf : WellFormed gates) (sa sb : Bool) (e : Expansion)
    (h : expand gates sa sb = some e) (step first fuel : Nat) (s : S) (columns : List (Column S))
    (shared : SharesScalars sa sb columns) :
    deferred gates e step first fuel s columns = byGates gates s columns := by
  have free : ∀ (s a b : S), (∀ t ∈ e.terms, usesState gates t.2 t.2 = false) ∧
      ∀ f, e.factor = some f → isScalar gates sa sb f f = true ∧ usesState gates f f = false :=
    fun s a b => (follow_correct gates wf sa sb s a b _ _ _ e h).2
  have tail (s a b : S) : e.tail gates s a b = e.tail gates 0 a b := by
    unfold Expansion.tail
    congr 1
    apply List.map_congr_left
    intro t member
    rw [reg_of_not_usesState gates wf s 0 a b t.2 ((free s a b).1 t member)]
  have one (s a b : S) : cell gates s a b = s * e.x gates s a b + e.tail gates 0 a b := by
    have val := (follow_correct gates wf sa sb s a b _ _ _ e h).1
    simp only [signed, Bool.false_eq_true, ite_false] at val
    rw [cell_eq gates wf, val, tail]
  cases columns with
  | nil => simp [deferred, byGates]
  | cons c cs =>
    cases factor : e.factor with
    | none =>
      have plain (s : S) (d : Column S) : cell gates s d.1 d.2 = s + e.tail gates 0 d.1 d.2 := by
        rw [one]; simp only [Expansion.x, factor]; grind
      simp only [deferred, factor, byGates, plain]
      rw [← foldl_add, List.foldl_map]
    | some f =>
      obtain ⟨scalar, noState⟩ := (free s c.1 c.2).2 f factor
      have same (s : S) (d : Column S) (member : d ∈ c :: cs) :
          cell gates s d.1 d.2 = s * reg gates 0 c.1 c.2 f + e.tail gates 0 d.1 d.2 := by
        have agree := shared d member c (List.mem_cons_self ..)
        rw [one]
        simp only [Expansion.x, factor]
        rw [reg_of_isScalar gates wf s 0 d.1 d.2 c.1 c.2 sa sb agree.1 agree.2 f scalar]
      simp only [deferred, factor, byGates]
      rw [blocks_eq_foldl, cut_flatten, List.foldl_map]
      have fold : ∀ (ds : List (Column S)) (s : S), (∀ d ∈ ds, d ∈ c :: cs) →
          ds.foldl (fun s d => s * reg gates 0 c.1 c.2 f + e.tail gates 0 d.1 d.2) s =
            ds.foldl (fun s d => cell gates s d.1 d.2) s := by
        intro ds
        induction ds with
        | nil => intros; rfl
        | cons d ds ih =>
          intro s inside
          rw [List.foldl_cons, List.foldl_cons, same s d (inside d (List.mem_cons_self ..)),
            ih _ fun d member => inside d (List.mem_cons_of_mem _ member)]
      exact fold _ s fun _ member => member

/-- Two ways to cut the columns, for example in two implementations, cannot give different results. -/
theorem deferred_unique (gates : Gates) (wf : WellFormed gates) (sa sb : Bool) (e : Expansion)
    (h : expand gates sa sb = some e) (step first fuel step' first' fuel' : Nat) (s : S) (columns : List (Column S))
    (shared : SharesScalars sa sb columns) :
    deferred gates e step first fuel s columns = deferred gates e step' first' fuel' s columns := by
  rw [deferred_eq_byGates gates wf sa sb e h step first fuel s columns shared,
    deferred_eq_byGates gates wf sa sb e h step' first' fuel' s columns shared]

/-- Without a factor the implementation leaves out the reversal of the columns. The result is the same. -/
theorem deferred_reverse (gates : Gates) (e : Expansion) (none : e.factor = none)
    (step first fuel : Nat) (s : S) (columns : List (Column S)) :
    deferred gates e step first fuel s columns.reverse = deferred gates e step first fuel s columns := by
  have total (columns : List (Column S)) : deferred gates e step first fuel s columns =
      s + sum (columns.map fun c => e.tail gates 0 c.1 c.2) := by
    cases columns with
    | nil => simp only [deferred, List.map_nil, sum]; grind
    | cons c cs => simp only [deferred, none]
  rw [total, total, List.map_reverse, sum_reverse]

end Schedule

#print axioms run_eq
#print axioms follow_correct
#print axioms weighted_eq_sum
#print axioms deferred_eq_byGates
#print axioms deferred_unique
#print axioms deferred_reverse

end LinearReduction
