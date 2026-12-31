/-!
The charge of a reduction is lower than its gates at the prices of the separate opcodes, apart from the call price, and
a mask cannot raise the work above it. The counts are those of `src/linear.rs`, the prices those of `txscript/src/field.rs`.
-/

namespace ReductionPrice

/-! ## The tower -/

structure Layer where
  k : Nat
  terms : Nat

/-- The layers of a level, from the highest to the lowest. Level zero has none. -/
abbrev Level := List Layer

def degree : Level → Nat
  | [] => 1
  | l :: lower => l.k * degree lower

/-- Base products of a multiplication, as in `LevelIndex::products`. -/
def products : Level → Nat
  | [] => 1
  | l :: lower => (l.k * l.k + (l.k - 1) * l.terms) * products lower

/-- Coefficients of an unreduced product, as in `Tower::unreduced`. -/
def span : Level → Nat
  | [] => 1
  | l :: lower => (2 * l.k - 1) * span lower

/-- Base products that reduce it. -/
def reductions : Level → Nat
  | [] => 0
  | l :: lower => (2 * l.k - 1) * reductions lower + (l.k - 1) * l.terms * products lower

theorem degree_pos {t : Level} (h : ∀ l ∈ t, 2 ≤ l.k) : 0 < degree t := by
  induction t with
  | nil => decide
  | cons l t ih =>
    have := h l (List.mem_cons_self ..)
    exact Nat.mul_pos (by omega) (ih fun l member => h l (List.mem_cons_of_mem _ member))

theorem products_pos {t : Level} (h : ∀ l ∈ t, 2 ≤ l.k) : 0 < products t := by
  induction t with
  | nil => decide
  | cons l t ih =>
    have big := h l (List.mem_cons_self ..)
    have : 0 < l.k * l.k := Nat.mul_pos (by omega) (by omega)
    exact Nat.mul_pos (by omega) (ih fun l member => h l (List.mem_cons_of_mem _ member))

theorem square_le_products (t : Level) : degree t * degree t ≤ products t := by
  induction t with
  | nil => decide
  | cons l t ih =>
    calc
      l.k * degree t * (l.k * degree t) = l.k * l.k * (degree t * degree t) := by
        rw [Nat.mul_mul_mul_comm]
      _ ≤ (l.k * l.k + (l.k - 1) * l.terms) * products t := Nat.mul_le_mul (by omega) ih

/-- Reducing a sum once takes no more steps than one multiplication. -/
theorem span_add_reductions_le {t : Level} (h : ∀ l ∈ t, 2 ≤ l.k) : span t + reductions t ≤ products t := by
  induction t with
  | nil => decide
  | cons l t ih =>
    have big := h l (List.mem_cons_self ..)
    have lower := ih fun l member => h l (List.mem_cons_of_mem _ member)
    obtain ⟨j, hj⟩ : ∃ j, l.k = j + 2 := ⟨l.k - 2, by omega⟩
    have odd : 2 * l.k - 1 ≤ l.k * l.k := by
      rw [hj, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    calc
      (2 * l.k - 1) * span t + ((2 * l.k - 1) * reductions t + (l.k - 1) * l.terms * products t)
          = (2 * l.k - 1) * (span t + reductions t) + (l.k - 1) * l.terms * products t := by
        rw [Nat.mul_add, Nat.add_assoc]
      _ ≤ l.k * l.k * products t + (l.k - 1) * l.terms * products t :=
        Nat.add_le_add_right (Nat.mul_le_mul odd lower) _
      _ = _ := by rw [products, Nat.add_mul]

/-! ## The prices -/

structure Prices where
  coefficient : Nat
  product : Nat
  sum : Nat
  reduced : Nat
  added : Nat

structure Separate where
  addNumber : Nat
  mulNumber : Nat
  mulProduct : Nat

/-- The backends that have their own prices: kernels, one limb with up to 4 or 8 bytes, and more limbs. -/
inductive Backend where
  | kernel | bytes4 | bytes8 | limbs2 | limbs4 | limbs8 | limbs16 | limbs32 | limbs64
  deriving DecidableEq, Repr

/-- `filled` tells whether the modulus has the full width of its backend, and `quadratic` whether the first level has
degree two or there is no level. Both hold for all but some prices of the same backend. -/
structure Size where
  backend : Backend
  filled : Bool := true
  quadratic : Bool := true
  deriving DecidableEq, Repr

def Size.kernel : Size := ⟨.kernel, true, true⟩

def limbs (size : Size) : Nat :=
  match size.backend with
  | .kernel | .bytes4 | .bytes8 => 1
  | .limbs2 => 2
  | .limbs4 => 4
  | .limbs8 => 8
  | .limbs16 => 16
  | .limbs32 => 32
  | .limbs64 => 64

/-- `REDUCE_KERNEL_UNITS`, `REDUCE_SHORT_UNITS`, `REDUCE_WORD_UNITS`, `REDUCE_LIMB_UNITS` and the two surcharges. -/
def prices (size : Size) : Prices :=
  let l := limbs size
  let p : Prices := match size.backend with
    | .kernel => ⟨6, 6, 60, 6, 5⟩
    | .bytes4 => ⟨24, 9, 200, 29, 10⟩
    | .bytes8 => ⟨24, 10, 300, 45, 10⟩
    | _ => ⟨30 + 4 * l + 2 * l * l, 30 + 8 * l + 6 * l * l, 30 + 120 * l + 6 * l * l, 51 + 81 * l + 15 * l * l, 20 + 10 * l⟩
  let single := size.backend = .bytes4 ∨ size.backend = .bytes8
  { p with
    coefficient := p.coefficient + if size.filled then 0 else 31
    reduced := p.reduced * if single ∧ !size.quadratic then 2 else 1 }

/-- `ADD_NUMBER_UNITS`, `MUL_NUMBER_UNITS` and `MUL_PRODUCT_UNITS`, with 25% more on two and four limbs. -/
def separate (size : Size) : Separate :=
  let l := limbs size
  let product := 72 + 23 * l + 25 * l * l
  ⟨435 + 58 * l + 59 * l * l, 540 + 92 * l + 55 * l * l,
    if l = 2 ∨ l = 4 then (product * 5 + 3) / 4 else product⟩

def addCall := 1060
def mulCall := 1020
/-- `REDUCE_FIXED_UNITS`, with the 100 units that are charged before the plan is decoded. -/
def callPrice (size : Size) : Nat := if size.backend = .kernel then 2000 else 4500
def start (size : Size) : Nat := if size.backend = .kernel then 200 else 150
def visit (size : Size) : Nat := if size.backend = .kernel then 15 else 30
def earlierCallPrice := 100
def setupStarts := 16
def chunk := 256

/-! ## One gate at a time -/

inductive Kind where
  | add | mul
  deriving DecidableEq, Repr

/-- What the price of a gate depends on: the coefficients of its result and the base products at that level.
A reduction pays for the `mixed` base products of the operands' own levels, which are no more. -/
structure GateSize where
  kind : Kind
  degree : Nat
  products : Nat
  mixed : Nat
  covers : mixed ≤ products

def separateGate (size : Size) (g : GateSize) : Nat :=
  match g.kind with
  | .add => addCall + g.degree * (separate size).addNumber
  | .mul => mulCall + g.degree * (separate size).mulNumber + g.products * (separate size).mulProduct

/-- The price of a gate in each cell of a reduction. A block of cells has one start, and has at least one cell. -/
def cellGate (size : Size) (g : GateSize) : Nat :=
  start size + visit size + match g.kind with
    | .add => g.degree * (prices size).added
    | .mul => g.mixed * (prices size).reduced

private theorem gate_prices (size : Size) :
    (prices size).added + 4 * (prices size).coefficient ≤ (separate size).addNumber ∧
    4 * (prices size).coefficient ≤ (separate size).mulNumber ∧
    (prices size).reduced ≤ (separate size).mulProduct ∧
    start size + visit size ≤ 215 := by
  obtain ⟨backend, filled, quadratic⟩ := size
  cases backend <;> cases filled <;> cases quadratic <;> decide

/-- A gate leaves room for 805 units and for four coefficients of each coefficient of its result. -/
theorem cellGate_le (size : Size) (g : GateSize) :
    cellGate size g + 805 + 4 * (g.degree * (prices size).coefficient) ≤ separateGate size g := by
  obtain ⟨kind, d, p, mixed, covers⟩ := g
  obtain ⟨add, mul, product, fixed⟩ := gate_prices size
  cases kind with
  | add =>
    have := Nat.mul_le_mul_left d add
    rw [Nat.mul_add, Nat.mul_left_comm] at this
    simp only [cellGate, separateGate, addCall]
    omega
  | mul =>
    have number := Nat.mul_le_mul_left d mul
    have base := Nat.mul_le_mul covers product
    rw [Nat.mul_left_comm] at number
    simp only [cellGate, separateGate, mulCall]
    omega

/-- The shape of a plan: cells, coefficients of the seed, A and B, and its gates. -/
structure Shape where
  rows : Nat
  columns : Nat
  seed : Nat
  a : Nat
  b : Nat
  gates : List GateSize

def Shape.coefficients (s : Shape) : Nat :=
  2 * (s.rows * s.seed) + s.rows * s.columns * (s.a + s.b)

/-- Each cell pays for every gate. Blocks of rows make the starts at most one for each cell. -/
def Shape.byGates (s : Shape) (size : Size) : Nat :=
  s.coefficients * (prices size).coefficient + s.rows * s.columns * (s.gates.map (cellGate size)).sum

def Shape.separately (s : Shape) (size : Size) : Nat :=
  s.rows * s.columns * (s.gates.map (separateGate size)).sum

/-- The inputs are read. Some gate has a result at least as wide as each of them, and the last gate has the level of
the state. -/
structure Shape.Used (s : Shape) : Prop where
  rows : 0 < s.rows
  columns : 0 < s.columns
  a : ∃ g ∈ s.gates, s.a ≤ g.degree
  b : ∃ g ∈ s.gates, s.b ≤ g.degree
  last : ∃ g ∈ s.gates, s.seed ≤ g.degree

private theorem le_sum {A : Type} (f : A → Nat) {x : A} {xs : List A} (h : x ∈ xs) : f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

private theorem sums_le {A : Type} (f g c : A → Nat) (one : ∀ x, f x + 805 + 4 * c x ≤ g x) (xs : List A) :
    (xs.map f).sum + 805 * xs.length + 4 * (xs.map c).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := one x
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]
    generalize 805 = room at *
    omega

private theorem gates_le (size : Size) (gates : List GateSize) :
    (gates.map (cellGate size)).sum + 805 * gates.length +
      4 * (gates.map fun g => g.degree * (prices size).coefficient).sum ≤ (gates.map (separateGate size)).sum :=
  sums_le _ _ _ (cellGate_le size) gates

/-- **One gate at a time costs less than the separate opcodes**, by at least 805 units for each gate and cell. -/
theorem byGates_le_separately (s : Shape) (used : s.Used) (size : Size) :
    s.byGates size + 805 * (s.rows * s.columns * s.gates.length) ≤ s.separately size := by
  obtain ⟨rows, columns, ⟨ga, ina, wa⟩, ⟨gb, inb, wb⟩, ⟨gl, inl, wl⟩⟩ := used
  have total := gates_le size s.gates
  let c := (prices size).coefficient
  let wide := (s.gates.map fun g => g.degree * c).sum
  have ha : s.a * c ≤ wide := Nat.le_trans (Nat.mul_le_mul_right c wa) (le_sum (fun g => g.degree * c) ina)
  have hb : s.b * c ≤ wide := Nat.le_trans (Nat.mul_le_mul_right c wb) (le_sum (fun g => g.degree * c) inb)
  have hl : s.seed * c ≤ wide := Nat.le_trans (Nat.mul_le_mul_right c wl) (le_sum (fun g => g.degree * c) inl)
  have cells : s.rows ≤ s.rows * s.columns := Nat.le_mul_of_pos_right _ columns
  have coefficients : s.coefficients * c ≤ s.rows * s.columns * (4 * wide) := by
    unfold Shape.coefficients
    calc
      (2 * (s.rows * s.seed) + s.rows * s.columns * (s.a + s.b)) * c
          = 2 * (s.rows * (s.seed * c)) + s.rows * s.columns * (s.a * c + s.b * c) := by
        simp only [Nat.add_mul, Nat.mul_assoc]
      _ ≤ 2 * (s.rows * s.columns * wide) + s.rows * s.columns * (wide + wide) :=
        Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul cells hl))
          (Nat.mul_le_mul_left _ (Nat.add_le_add ha hb))
      _ = s.rows * s.columns * (4 * wide) := by
        rw [← Nat.mul_two, Nat.mul_comm 2, Nat.mul_assoc _ wide 2, ← Nat.mul_add]
        congr 1; omega
  have scaled := Nat.mul_le_mul_left (s.rows * s.columns) total
  simp only [Nat.mul_add] at scaled
  have gates : 805 * (s.rows * s.columns * s.gates.length) = s.rows * s.columns * (805 * s.gates.length) := by
    rw [Nat.mul_left_comm]
  unfold Shape.byGates Shape.separately
  rw [gates]
  change s.coefficients * c + _ + _ ≤ _
  change _ + _ + s.rows * s.columns * (4 * wide) ≤ _ at scaled
  omega

/-! ## The charge -/

/-- The engine takes the lower price. `deferred` is any price of the other schedule, if the plan has one. -/
def charge (size : Size) (byGates : Nat) (deferred : Option Nat) (planBytes : Nat) : Nat :=
  callPrice size + planBytes + min byGates (deferred.getD byGates)

private theorem call_le (size : Size) : earlierCallPrice ≤ callPrice size ∧ callPrice size ≤ 4500 := by
  obtain ⟨backend, filled, quadratic⟩ := size
  cases backend <;> cases filled <;> cases quadratic <;> decide

/-- **The charge is at most the earlier charge plus the higher call price**, for every plan, tower and modulus. -/
theorem charge_le_separate (s : Shape) (used : s.Used) (size : Size) (deferred : Option Nat) (bytes : Nat) :
    charge size (s.byGates size) deferred bytes ≤
      earlierCallPrice + bytes + s.separately size + (callPrice size - earlierCallPrice) := by
  have := byGates_le_separately s used size
  have call := call_le size
  unfold charge earlierCallPrice at *
  omega

/-- **The charge is lower as soon as six gates are evaluated.** -/
theorem charge_lt_separate (s : Shape) (used : s.Used) (size : Size) (deferred : Option Nat) (bytes : Nat)
    (enough : 6 ≤ s.rows * s.columns * s.gates.length) :
    charge size (s.byGates size) deferred bytes < earlierCallPrice + bytes + s.separately size := by
  have := byGates_le_separately s used size
  have call := call_le size
  unfold charge earlierCallPrice at *
  omega

/-! ## Deferred reductions -/

def ceilDiv (n k : Nat) : Nat := (n + k - 1) / k

/-- The counts of `reduce_counts` that depend on the columns, for a factor with `powers` kept powers. A plan without a
factor has one block for each `chunk` columns and reduces its sums once for each row, or for each block with a kernel.
Selecting the columns of a mask has its own count, which covers all columns. -/
structure Work where
  blocks : Nat
  cells : Nat
  sumsPerRow : Nat
  deriving DecidableEq, Repr

def plainWork (rows columns : Nat) : Work :=
  ⟨rows * ceilDiv columns chunk, rows * columns, rows⟩

def factorWork (rows powers columns : Nat) : Work :=
  ⟨rows * ceilDiv columns powers, rows * columns, rows * ceilDiv columns powers⟩

theorem ceilDiv_le {active columns : Nat} (k : Nat) (h : active ≤ columns) : ceilDiv active k ≤ ceilDiv columns k :=
  Nat.div_le_div_right (by omega)

/-- **A mask cannot raise these counts.** The number of powers comes from the plan, so fewer active columns never need
more blocks, cells or sums than the charged ones. -/
theorem deferred_work_le {active columns : Nat} (rows powers : Nat) (h : active ≤ columns) :
    (plainWork rows active).blocks ≤ (plainWork rows columns).blocks ∧
    (plainWork rows active).cells ≤ (plainWork rows columns).cells ∧
    (factorWork rows powers active).blocks ≤ (factorWork rows powers columns).blocks ∧
    (factorWork rows powers active).cells ≤ (factorWork rows powers columns).cells ∧
    (factorWork rows powers active).sumsPerRow ≤ (factorWork rows powers columns).sumsPerRow :=
  ⟨Nat.mul_le_mul_left _ (ceilDiv_le _ h), Nat.mul_le_mul_left _ h, Nat.mul_le_mul_left _ (ceilDiv_le _ h),
    Nat.mul_le_mul_left _ h, Nat.mul_le_mul_left _ (ceilDiv_le _ h)⟩

/-- Choosing the powers from the active columns would not be safe: 15 of 16 columns would take five blocks,
and the charge covers four. -/
example : ceilDiv 15 3 = 5 ∧ ceilDiv 16 4 = 4 := by decide

private theorem ceilDiv_sixteenth {n : Nat} (h : 16 ≤ n) : 16 * (setupStarts + ceilDiv n chunk) ≤ 18 * n := by
  unfold ceilDiv setupStarts chunk
  omega

/-- Kernels reduce the sum of every block. Otherwise the sums of a row are reduced once. -/
def folds (size : Size) (n : Nat) : Nat := if size.backend = .kernel then ceilDiv n chunk else 1

private theorem folds_le {n : Nat} (size : Size) (h : 16 ≤ n) : 16 * folds size n ≤ n := by
  unfold folds ceilDiv chunk
  split <;> omega

def sumPrice (size : Size) (low : Level) (parts n : Nat) : Nat :=
  let p := prices size
  let wide := parts * degree low
  (n * (degree low + wide) + 2 * wide) * p.coefficient + (setupStarts + ceilDiv n chunk) * start size +
    n * (degree low * wide) * p.product + folds size n * (parts * (span low * p.sum + reductions low * p.reduced))

/-- A multiplication and an addition for each column. The separate multiplication has the `full` number of base
products of the wide level. -/
def pairSeparately (size : Size) (wide full n : Nat) : Nat :=
  n * (separateGate size ⟨.mul, wide, full, full, Nat.le_refl _⟩ + separateGate size ⟨.add, wide, 0, 0, Nat.le_refl _⟩)

private theorem sum_prices (size : Size) :
    48 * (prices size).product + 3 * max (prices size).sum (prices size).reduced ≤ 16 * (separate size).mulProduct ∧
    7 * (prices size).coefficient ≤ (separate size).mulNumber := by
  obtain ⟨backend, filled, quadratic⟩ := size
  cases backend <;> cases filled <;> cases quadratic <;> decide

/-- **A sum of 16 or more products costs at most a third of the separate opcodes**, over every tower and modulus. -/
theorem sum_cheaper (size : Size) (low : Level) (valid : ∀ l ∈ low, 2 ≤ l.k) (parts full n : Nat)
    (one : 1 ≤ parts) (covers : parts * products low ≤ full) (long : 16 ≤ n) :
    3 * sumPrice size low parts n ≤ pairSeparately size (parts * degree low) full n := by
  obtain ⟨product, coefficient⟩ := sum_prices size
  obtain ⟨c, hc⟩ : ∃ c, c = (prices size).coefficient := ⟨_, rfl⟩
  obtain ⟨most, hm⟩ : ∃ m, m = max (prices size).sum (prices size).reduced := ⟨_, rfl⟩
  have sumLe : (prices size).sum ≤ most := hm ▸ Nat.le_max_left ..
  have reducedLe : (prices size).reduced ≤ most := hm ▸ Nat.le_max_right ..
  have pairs : degree low * (parts * degree low) ≤ full := by
    calc
      degree low * (parts * degree low) = parts * (degree low * degree low) := by rw [Nat.mul_left_comm]
      _ ≤ parts * products low := Nat.mul_le_mul_left _ (square_le_products low)
      _ ≤ full := covers
  unfold sumPrice pairSeparately
  simp only [separateGate]
  rw [← hc] at coefficient ⊢
  rw [← hm] at product
  obtain ⟨wide, hw⟩ : ∃ w, w = parts * degree low := ⟨_, rfl⟩
  rw [← hw] at pairs ⊢
  have narrow : degree low ≤ wide := hw ▸ Nat.le_mul_of_pos_left _ one
  -- Coefficients.
  have coefficients : 3 * ((n * (degree low + wide) + 2 * wide) * c) ≤ n * (wide * (separate size).mulNumber) := by
    have small : 3 * (n * (degree low + wide) + 2 * wide) ≤ 7 * (n * wide) := by
      have first : n * (degree low + wide) ≤ 2 * (n * wide) := by
        rw [Nat.mul_add]
        have := Nat.mul_le_mul_left n narrow
        omega
      have rest : 16 * wide ≤ n * wide := Nat.mul_le_mul_right _ long
      omega
    calc
      _ = 3 * (n * (degree low + wide) + 2 * wide) * c := by rw [Nat.mul_assoc]
      _ ≤ 7 * (n * wide) * c := Nat.mul_le_mul_right c small
      _ = n * (wide * (7 * c)) := by
        rw [Nat.mul_comm 7, Nat.mul_assoc, Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left n (Nat.mul_le_mul_left wide coefficient)
  -- Starts.
  have starts : 3 * ((setupStarts + ceilDiv n chunk) * start size) ≤ n * (mulCall + addCall) := by
    have few := ceilDiv_sixteenth long
    have price : start size ≤ 200 := by unfold start; split <;> decide
    have := Nat.mul_le_mul_left (setupStarts + ceilDiv n chunk) price
    unfold mulCall addCall
    omega
  -- Products and the reduction of their sums.
  have once : parts * (span low * (prices size).sum + reductions low * (prices size).reduced) ≤ full * most := by
    calc
      _ ≤ parts * (span low * most + reductions low * most) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ sumLe) (Nat.mul_le_mul_left _ reducedLe))
      _ = parts * (span low + reductions low) * most := by rw [← Nat.add_mul, Nat.mul_assoc]
      _ ≤ full * most := Nat.mul_le_mul_right _
        (Nat.le_trans (Nat.mul_le_mul_left _ (span_add_reductions_le valid)) covers)
  have arithmetic : 3 * (n * (degree low * wide) * (prices size).product +
      folds size n * (parts * (span low * (prices size).sum + reductions low * (prices size).reduced))) ≤
        n * (full * (separate size).mulProduct) := by
    have first : n * (degree low * wide) * (prices size).product ≤ n * full * (prices size).product :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n pairs)
    have second : 16 * (folds size n * (parts * (span low * (prices size).sum + reductions low * (prices size).reduced))) ≤
        n * full * most := by
      rw [← Nat.mul_assoc, Nat.mul_assoc n]
      exact Nat.mul_le_mul (folds_le size long) once
    have third := Nat.mul_le_mul_left (n * full) product
    rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_left_comm (n * full) 3, Nat.mul_left_comm (n * full) 16] at third
    rw [← Nat.mul_assoc n full]
    omega
  have expand : n * (mulCall + wide * (separate size).mulNumber + full * (separate size).mulProduct +
      (addCall + wide * (separate size).addNumber)) = n * (mulCall + addCall) + n * (wide * (separate size).mulNumber) +
        n * (full * (separate size).mulProduct) + n * (wide * (separate size).addNumber) := by
    simp only [Nat.mul_add]
    omega
  rw [expand]
  omega

/-- The price of `s * x + B` over `rows` rows. The state and x have the level of `degree` and `products`, and an
element of B has `value` coefficients. A block moves the state by a power of x and reduces `steps` sums. -/
def hornerPrice (size : Size) (degree products value sums reductions rows powers n : Nat) : Nat :=
  let p := prices size
  let blocks := rows * ceilDiv n powers
  (degree + rows * n * value + 2 * (rows * degree)) * p.coefficient + (setupStarts + 2 * blocks) * start size +
    ((powers - 1) * products + blocks * products) * p.reduced + rows * n * (degree * value) * p.product +
    blocks * (sums * p.sum + reductions * p.reduced)

private theorem horner_prices (size : Size) :
    17 * (prices size).reduced + 64 * (prices size).product + 9 * max (prices size).sum (prices size).reduced ≤
      64 * (separate size).mulProduct ∧
    4 * (prices size).coefficient ≤ (separate size).mulNumber := by
  obtain ⟨backend, filled, quadratic⟩ := size
  cases backend <;> cases filled <;> cases quadratic <;> decide

/-- **A Horner fold of 64 or more columns costs less than the separate opcodes**, over every tower and modulus.
The number of powers is the root of the cells, so its square is at most the cells. -/
theorem horner_cheaper (size : Size) (degree products value sums reductions rows powers n : Nat)
    (row : 1 ≤ rows) (long : 64 ≤ n) (root : 8 ≤ powers) (square : powers * powers ≤ rows * n)
    (narrow : value ≤ degree) (pairs : degree * value ≤ products) (once : sums + reductions ≤ products) :
    hornerPrice size degree products value sums reductions rows powers n ≤
      rows * pairSeparately size degree products n := by
  obtain ⟨product, coefficient⟩ := horner_prices size
  obtain ⟨c, hc⟩ : ∃ c, c = (prices size).coefficient := ⟨_, rfl⟩
  obtain ⟨most, hm⟩ : ∃ m, m = max (prices size).sum (prices size).reduced := ⟨_, rfl⟩
  have sumLe : (prices size).sum ≤ most := hm ▸ Nat.le_max_left ..
  have reducedLe : (prices size).reduced ≤ most := hm ▸ Nat.le_max_right ..
  obtain ⟨cells, hcells⟩ : ∃ k, k = rows * n := ⟨_, rfl⟩
  obtain ⟨blocks, hblocks⟩ : ∃ k, k = rows * ceilDiv n powers := ⟨_, rfl⟩
  unfold hornerPrice pairSeparately
  simp only [separateGate]
  rw [← Nat.mul_assoc rows n]
  rw [← hc] at coefficient ⊢
  rw [← hm] at product
  rw [← hcells] at square ⊢
  rw [← hblocks]
  have eight : 8 * powers ≤ cells := Nat.le_trans (Nat.mul_le_mul_right _ root) square
  have cut : 64 * ceilDiv n powers ≤ 9 * n := by
    have : ceilDiv n powers ≤ (n - 1) / 8 + 1 := by
      unfold ceilDiv
      rw [show n + powers - 1 = (n - 1) + powers by omega, Nat.add_div_right _ (by omega)]
      exact Nat.succ_le_succ (Nat.div_le_div_left root (by decide))
    omega
  have few : 64 * blocks ≤ 9 * cells := by
    rw [hblocks, hcells]
    calc
      64 * (rows * ceilDiv n powers) = rows * (64 * ceilDiv n powers) := Nat.mul_left_comm ..
      _ ≤ rows * (9 * n) := Nat.mul_le_mul_left _ cut
      _ = 9 * (rows * n) := Nat.mul_left_comm ..
  have sixtyfour : 64 ≤ cells := hcells ▸ Nat.le_trans long (Nat.le_mul_of_pos_left _ row)
  have rowsLe : 64 * rows ≤ cells := by
    rw [hcells, Nat.mul_comm]; exact Nat.mul_le_mul_left _ long
  -- Coefficients.
  have coefficients : (degree + cells * value + 2 * (rows * degree)) * c ≤
      cells * (degree * (separate size).mulNumber) := by
    have first : 64 * degree ≤ cells * degree := Nat.mul_le_mul_right _ sixtyfour
    have second : cells * value ≤ cells * degree := Nat.mul_le_mul_left _ narrow
    have third : 64 * (rows * degree) ≤ cells * degree := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ rowsLe
    calc
      _ ≤ 4 * (cells * degree) * c := Nat.mul_le_mul_right c (by omega)
      _ = cells * (degree * (4 * c)) := by rw [Nat.mul_comm 4, Nat.mul_assoc, Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ coefficient)
  -- Starts.
  have starts : (setupStarts + 2 * blocks) * start size ≤ cells * (mulCall + addCall) := by
    have price : start size ≤ 200 := by unfold start; split <;> decide
    have := Nat.mul_le_mul_left (setupStarts + 2 * blocks) price
    unfold setupStarts mulCall addCall at *
    omega
  -- Powers, steps, products and sums.
  have moves : 64 * ((powers - 1) * products + blocks * products) ≤ 17 * (cells * products) := by
    have : 64 * ((powers - 1) + blocks) ≤ 17 * cells := by omega
    calc
      _ = 64 * ((powers - 1) + blocks) * products := by rw [← Nat.add_mul, Nat.mul_assoc]
      _ ≤ 17 * cells * products := Nat.mul_le_mul_right _ this
      _ = _ := Nat.mul_assoc ..
  have final : 64 * (blocks * (sums * (prices size).sum + reductions * (prices size).reduced)) ≤
      9 * (cells * products * most) := by
    have inner : sums * (prices size).sum + reductions * (prices size).reduced ≤ products * most := by
      calc
        _ ≤ sums * most + reductions * most :=
          Nat.add_le_add (Nat.mul_le_mul_left _ sumLe) (Nat.mul_le_mul_left _ reducedLe)
        _ = (sums + reductions) * most := by rw [Nat.add_mul]
        _ ≤ products * most := Nat.mul_le_mul_right _ once
    calc
      _ = 64 * blocks * (sums * (prices size).sum + reductions * (prices size).reduced) := by rw [Nat.mul_assoc]
      _ ≤ 9 * cells * (products * most) := Nat.mul_le_mul few inner
      _ = _ := by rw [Nat.mul_assoc, Nat.mul_assoc]
  have arithmetic : ((powers - 1) * products + blocks * products) * (prices size).reduced +
      cells * (degree * value) * (prices size).product +
      blocks * (sums * (prices size).sum + reductions * (prices size).reduced) ≤
        cells * (products * (separate size).mulProduct) := by
    have first := Nat.mul_le_mul_right (prices size).reduced moves
    have second : cells * (degree * value) * (prices size).product ≤ cells * products * (prices size).product :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ pairs)
    have third := Nat.mul_le_mul_left (cells * products) product
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm (cells * products) 17, Nat.mul_left_comm (cells * products) 64,
      Nat.mul_left_comm (cells * products) 9, Nat.mul_left_comm (cells * products) 64] at third
    rw [Nat.mul_assoc, Nat.mul_assoc 17] at first
    rw [← Nat.mul_assoc cells products]
    omega
  have expand : cells * (mulCall + degree * (separate size).mulNumber + products * (separate size).mulProduct +
      (addCall + degree * (separate size).addNumber)) =
        cells * (mulCall + addCall) + cells * (degree * (separate size).mulNumber) +
          cells * (products * (separate size).mulProduct) + cells * (degree * (separate size).addNumber) := by
    simp only [Nat.mul_add]
    omega
  rw [expand]
  omega

/-! ## Numbers for M31 and its degree-four extension

`QM31` is quadratic over a quadratic extension with one term in each relation. -/

def qm31 : Level := [⟨2, 1⟩, ⟨2, 1⟩]

example : degree qm31 = 4 ∧ products qm31 = 25 ∧ span qm31 = 9 ∧ reductions qm31 = 8 := by decide

/-- 1,024 products of QM31 elements cost 153,856 units in place of 10,276,864. -/
example : sumPrice .kernel qm31 1 1024 = 153856 ∧ pairSeparately .kernel 4 25 1024 = 10276864 := by decide

/-- A Horner fold of 1,024 M31 values at a QM31 point costs 63,922 units with 32 powers. -/
example : hornerPrice .kernel 4 25 1 4 0 1 32 1024 = 63922 := by decide

#print axioms span_add_reductions_le
#print axioms byGates_le_separately
#print axioms charge_le_separate
#print axioms charge_lt_separate
#print axioms deferred_work_le
#print axioms sum_cheaper
#print axioms horner_cheaper

end ReductionPrice
