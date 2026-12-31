/-!
The arithmetic of `src/word.rs` for moduli between `2^24` and `2^31`: reductions return remainders, and sums of products
stay below `2^64`. Wrapping operations are modelled modulo `2^64`.
-/

namespace WordKernel

def word : Nat := 2 ^ 64

/-- `wrapping_sub` on 64-bit words. -/
def wrappingSub (a b : Nat) : Nat := (a + word - b) % word

/-- `x.min(x.wrapping_sub(p))` subtracts `p` once if it fits. -/
theorem min_sub {x p : Nat} (hx : x < word) (hp : 0 < p) (small : p ≤ word) :
    min x (wrappingSub x p) = if p ≤ x then x - p else x := by
  unfold wrappingSub word at *
  split <;> omega

/-- `Modulus::reduce`: the quotient is estimated with `2^64 / p`. -/
def reduce (p x : Nat) : Nat :=
  let rest := wrappingSub x ((x * (word / p) / word * p) % word)
  min rest (wrappingSub rest p)

theorem reduce_eq {p x : Nat} (hp : 0 < p) (small : p < 2 ^ 31) (hx : x < word) : reduce p x = x % p := by
  let q := x * (word / p) / word
  have scaled : word / p * p ≤ word := Nat.div_mul_le_self ..
  have rest : word < word / p * p + p := by
    have := Nat.lt_div_mul_add (a := word) hp
    exact this
  -- The estimate is not too large and at most one too small.
  have upper : q * p ≤ x := by
    apply Nat.le_of_mul_le_mul_right (c := word) _ (by decide)
    calc
      q * p * word = q * word * p := by rw [Nat.mul_right_comm]
      _ ≤ x * (word / p) * p := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
      _ = x * (word / p * p) := Nat.mul_assoc ..
      _ ≤ x * word := Nat.mul_le_mul_left _ scaled
  have lower : x < q * p + 2 * p := by
    apply Nat.lt_of_mul_lt_mul_right (a := word)
    have next : x * (word / p) < q * word + word := Nat.lt_div_mul_add (by decide)
    calc
      x * word ≤ x * (word / p * p + p) := Nat.mul_le_mul_left _ (Nat.le_of_lt rest)
      _ = x * (word / p) * p + x * p := by rw [Nat.mul_add, Nat.mul_assoc]
      _ < (q * word + word) * p + word * p := by
        have first := (Nat.mul_lt_mul_right hp).mpr next
        have second := (Nat.mul_lt_mul_right hp).mpr hx
        omega
      _ = (q * p + 2 * p) * word := by
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_right_comm q word p, Nat.mul_comm word p, Nat.mul_assoc 2 p word]
        omega
  have inside : q * p < word := Nat.lt_of_le_of_lt upper hx
  have sub : wrappingSub x (q * p % word) = x - q * p := by
    rw [Nat.mod_eq_of_lt inside]
    unfold wrappingSub
    rw [show x + word - q * p = (x - q * p) + word by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) hx)
  have value : x % p = (x - q * p) % p := by
    conv => lhs; rw [show x = (x - q * p) + q * p by omega]
    rw [Nat.add_mul_mod_self_right]
  unfold reduce
  change min (wrappingSub x (q * p % word)) (wrappingSub (wrappingSub x (q * p % word)) p) = _
  rw [sub, min_sub (Nat.lt_of_le_of_lt (Nat.sub_le ..) hx) hp (by unfold word; omega), value]
  split
  · next large =>
    rw [Nat.mod_eq_sub_mod large, Nat.mod_eq_of_lt (by omega)]
  · next fits => exact (Nat.mod_eq_of_lt (by omega)).symm

theorem reduce_lt {p x : Nat} (hp : 0 < p) (small : p < 2 ^ 31) (hx : x < word) : reduce p x < p :=
  reduce_eq hp small hx ▸ Nat.mod_lt _ hp

/-- `Modulus::reduce_wide` on 128-bit sums. -/
def reduceWide (p x : Nat) : Nat :=
  reduce p (reduce p (x / word) * (word % p) + reduce p (x % word))

theorem reduceWide_eq {p x : Nat} (hp : 0 < p) (small : p < 2 ^ 31) (hx : x < word * word) : reduceWide p x = x % p := by
  have high : x / word < word := Nat.div_lt_of_lt_mul hx
  have low : x % word < word := Nat.mod_lt _ (by decide)
  have fits : x / word % p * (word % p) + x % word % p < word := by
    have a := Nat.mod_lt (x / word) hp
    have b := Nat.mod_lt word hp
    have c := Nat.mod_lt (x % word) hp
    have product : x / word % p * (word % p) ≤ 2 ^ 31 * 2 ^ 31 := Nat.mul_le_mul (by omega) (by omega)
    unfold word at *
    omega
  unfold reduceWide
  rw [reduce_eq hp small high, reduce_eq hp small low, reduce_eq hp small fits]
  conv => rhs; rw [← Nat.div_add_mod x word, Nat.mul_comm]
  simp [Nat.add_mod, Nat.mul_mod]

/-- `Modulus::add`. -/
theorem add_eq {p a b : Nat} (small : p < 2 ^ 31) (ha : a < p) (hb : b < p) :
    min (a + b) (wrappingSub (a + b) p) = (a + b) % p := by
  rw [min_sub (by unfold word; omega) (by omega) (by unfold word; omega)]
  split
  · next large => rw [Nat.mod_eq_sub_mod large, Nat.mod_eq_of_lt (by omega)]
  · next fits => exact (Nat.mod_eq_of_lt (by omega)).symm

/-- `Modulus::sub`. -/
theorem sub_eq {p a b : Nat} (small : p < 2 ^ 31) (ha : a < p) (hb : b < p) :
    min (wrappingSub a b) ((wrappingSub a b + p) % word) = (a + p - b) % p := by
  unfold wrappingSub word
  by_cases h : b ≤ a
  · rw [show a + p - b = (a - b) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a - b < p)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : a + p - b < p)]
    omega

/-! ## Slots -/

/-- A product of two canonical coefficients. -/
theorem product_le {p a b : Nat} (ha : a < p) (hb : b < p) : a * b ≤ (p - 1) * (p - 1) :=
  Nat.mul_le_mul (by omega) (by omega)

/-- Four squares fit in a word, so four products may meet in a slot. -/
theorem four_squares {p : Nat} (small : p < 2 ^ 31) : 4 * (p * p) < word := by
  have : p * p ≤ (2 ^ 31 - 1) * (2 ^ 31 - 1) := Nat.mul_le_mul (by omega) (by omega)
  unfold word
  omega

/-- `Modulus::tighten`: a slot with up to four products becomes less than one square with the same remainder. -/
theorem tighten {p v : Nat} (hp : 0 < p) (small : p < 2 ^ 31) (h : v < 4 * (p * p)) :
    let first := min v (wrappingSub v (2 * (p * p)))
    let second := min first (wrappingSub first (p * p))
    second < p * p ∧ second % p = v % p := by
  have square := four_squares small
  have positive : 0 < p * p := Nat.mul_pos hp hp
  intro first second
  have one : first = if 2 * (p * p) ≤ v then v - 2 * (p * p) else v := min_sub (by omega) (by omega) (by omega)
  have two : second = if p * p ≤ first then first - p * p else first := by
    apply min_sub _ positive (by omega)
    rw [one]; split <;> omega
  have drop (x k : Nat) (hk : k * p ≤ x) : (x - k * p) % p = x % p := by
    conv => rhs; rw [show x = (x - k * p) + k * p by omega]
    rw [Nat.add_mul_mod_self_right]
  have twice : 2 * (p * p) = (2 * p) * p := (Nat.mul_assoc ..).symm
  refine ⟨by rw [two, one]; split <;> split <;> omega, ?_⟩
  have modOne : first % p = v % p := by
    rw [one]
    split
    · next big => rw [twice] at big ⊢; exact drop v _ big
    · rfl
  rw [two]
  split
  · next big => rw [drop first p big, modOne]
  · exact modOne

/-- A slot with three squares and a reduced high power times a constant. -/
theorem fold_fits {p slot r high : Nat} (small : p < 2 ^ 31) (hs : slot ≤ 3 * (p * p)) (hr : r < p) (hh : high < p) :
    slot + r * high < word := by
  have square := four_squares small
  have : r * high ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
  omega

end WordKernel

#print axioms WordKernel.reduce_eq
#print axioms WordKernel.reduceWide_eq
#print axioms WordKernel.tighten
#print axioms WordKernel.fold_fits
