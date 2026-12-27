import StanleyConj.HookRibbonPrefixSignature

/-!
# Sweeping a square of multiplicities

The two boundary chains of §2 in `prefix_count.md` at `6ea539c` determine
the original array. Forward recursion computes a row in every northwest
rectangle. Reverse recursion recovers the predecessor in each cell from
the two chains, and the recovered carries supply the multiplicities.
-/

namespace SymFun.HookRibbon.Circular.PrefixSignature

open Finset

/-- An array of multiplicities, with rows and columns indexed from zero. -/
abbrev Square (n : ℕ) := Fin n → Fin n → ℕ

/-- One partition at each rectangle size. -/
abbrev Grid := ℕ → ℕ → Row

variable {n i j : ℕ} {T : Grid}

/-- Extend the multiplicities by zero outside the square. -/
def entry (A : Square n) (i j : ℕ) : ℕ :=
  if hi : i < n then if hj : j < n then A ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

/-- The partition at rectangle size (i,j) in the forward sweep. -/
def tab (A : Square n) : Grid
  | 0, _ => 0
  | _+1, 0 => 0
  | i+1, j+1 => forward n (tab A i (j+1)) (tab A (i+1) j) (tab A i j) (entry A i j)
termination_by i j => i+j

/-- Every horizontal or vertical edge in the square interlaces. -/
structure Edges (n : ℕ) (T : Grid) : Prop where
  /-- The first rectangle dimension increases by one. -/
  first : ∀ i j, i < n → j ≤ n → Inter (T (i+1) j) (T i j)
  /-- The second rectangle dimension increases by one. -/
  second : ∀ i j, i ≤ n → j < n → Inter (T i (j+1)) (T i j)

/-- The zero row interlaces itself. -/
theorem inter_zero : Inter 0 0 := fun _ => ⟨le_rfl,le_rfl⟩

/-- Both input edges at every rectangle in the forward sweep interlace. -/
theorem tab_inter (A : Square n) (i j : ℕ) :
    (∀ k, i = k+1 → Inter (tab A i j) (tab A k j)) ∧
    (∀ l, j = l+1 → Inter (tab A i j) (tab A i l)) := by
  match i,j with
  | 0, j =>
    refine ⟨by simp,fun l _ => ?_⟩
    simp only [tab]
    exact inter_zero
  | i+1, 0 =>
    refine ⟨fun k h => ?_,by simp⟩
    cases k <;> simp only [tab] <;> exact inter_zero
  | i+1, j+1 =>
    have h := forward_inter ((tab_inter A i (j+1)).2 j rfl)
      ((tab_inter A (i+1) j).1 i rfl) n (entry A i j)
    rw [tab.eq_3]
    constructor
    · rintro k e
      obtain rfl := Nat.succ.inj e
      exact h.1
    · rintro k e
      obtain rfl := Nat.succ.inj e
      exact h.2
termination_by i+j

/-- Interlacing on the whole forward array. -/
theorem tab_edges (A : Square n) : Edges n (tab A) where
  first i j _ _ := (tab_inter A (i+1) j).1 i rfl
  second i j _ _ := (tab_inter A i (j+1)).2 j rfl

/-- The zeroth column consists entirely of zero rows. -/
theorem tab_zero (A : Square n) (i : ℕ) : tab A i 0 = 0 := by
  cases i <;> rw [tab]

/-- The number of parts is bounded by each side length of the rectangle. -/
theorem tab_fits (A : Square n) (i j : ℕ) : Fits i (tab A i j) ∧ Fits j (tab A i j) := by
  constructor
  · induction i with
    | zero => rw [tab]; exact fun _ _ => rfl
    | succ i ih => exact ((tab_inter A (i+1) j).1 i rfl).fits ih
  · induction j with
    | zero => rw [tab_zero]; exact fun _ _ => rfl
    | succ j ih => exact ((tab_inter A i (j+1)).2 j rfl).fits ih

/-- Multiplicity in a rectangle, counted with repetition. -/
def mass (A : Square n) (i j : ℕ) :=
  ∑ u ∈ range i, ∑ v ∈ range j, entry A u v

/-- The mass satisfies the rectangle inclusion-exclusion identity. -/
theorem mass_step (A : Square n) (i j : ℕ) :
    mass A (i+1) (j+1) + mass A i j =
    mass A i (j+1) + mass A (i+1) j + entry A i j := by
  unfold mass
  rw [sum_range_succ _ i,sum_range_succ _ i,sum_range_succ (entry A i)]
  omega

/-- The weight of the row at a rectangle is its total multiplicity. -/
theorem tab_weight (A : Square n) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    weight n (tab A i j) = mass A i j := by
  match i,j with
  | 0, _ => simp [tab,weight,mass]
  | _+1, 0 => simp [tab_zero,weight,mass]
  | i+1,j+1 =>
    have l : i ≤ n := by omega
    have r : j ≤ n := by omega
    have e := forward_weight ((tab_edges A).second i j l hj)
      ((tab_edges A).first i j hi r) ((tab_fits A i (j+1)).1.mono l)
      ((tab_fits A (i+1) j).2.mono r) (entry A i j)
    rw [← tab.eq_3,((tab_fits A (i+1) (j+1)).1.mono hi).weight_succ,
      tab_weight A l r,tab_weight A l hj,tab_weight A hi r] at e
    have := mass_step A i j
    omega
termination_by i+j

/-- A boundary chain starts at the empty partition and stops at n. -/
structure Chain (n : ℕ) (u : ℕ → Row) : Prop where
  /-- The empty rectangle. -/
  zero : u 0 = 0
  /-- Consecutive partitions interlace. -/
  step : ∀ i, i < n → Inter (u (i+1)) (u i)
  /-- Padding the chain past its last index leaves the partition unchanged. -/
  stop : ∀ i, n ≤ i → u i = u n

/-- The pair of interlacing chains meeting at the full square. -/
structure Boundary (n : ℕ) where
  /-- Partitions for prefixes of the rows. -/
  rows : ℕ → Row
  /-- Partitions for prefixes of the columns. -/
  cols : ℕ → Row
  /-- The first chain is interlacing. -/
  rowChain : Chain n rows
  /-- The second chain is interlacing. -/
  colChain : Chain n cols
  /-- Both chains end at the same partition. -/
  top : rows n = cols n

/-- Two boundaries agree if their two lists of rows agree. -/
@[ext] theorem Boundary.ext {x y : Boundary n}
    (h : x.rows = y.rows) (g : x.cols = y.cols) : x = y := by
  cases x; cases y
  congr

/-- At every step a chain has at most as many parts as its index. -/
theorem Chain.fits {u : ℕ → Row} (h : Chain n u) (hi : i ≤ n) : Fits i (u i) := by
  induction i with
  | zero => rw [h.zero]; exact fun _ _ => rfl
  | succ i ih => exact (h.step i hi).fits (ih (by omega))

/-- The two outer chains in the forward sweep. -/
def boundary (A : Square n) : Boundary n where
  rows i := tab A (min i n) n
  cols j := tab A n (min j n)
  rowChain := by
    constructor
    · simp [tab]
    · intro i hi
      rw [min_eq_left hi,min_eq_left hi.le]
      exact (tab_edges A).first _ _ hi le_rfl
    · intro i hi
      simp [min_eq_right hi]
  colChain := by
    constructor
    · simp [tab_zero]
    · intro j hj
      rw [min_eq_left hj,min_eq_left hj.le]
      exact (tab_edges A).second _ _ le_rfl hj
    · intro j hj
      simp [min_eq_right hj]
  top := by simp


/-- Reconstruct the rectangular partitions from the two outer chains,
working from the full square back towards the axes. -/
def restore (b : Boundary n) (i j : ℕ) : Row :=
  if i < n then
    if j < n then prior (restore b i (j+1)) (restore b (i+1) j) (restore b (i+1) (j+1))
    else b.rows i
  else b.cols j
termination_by (n-i)+(n-j)

/-- Bottom edge of the reverse recursion. -/
theorem restore_cols (b : Boundary n) (j : ℕ) : restore b n j = b.cols j := by
  rw [restore,ite_eq_right (by omega)]

/-- Right edge of the reverse recursion, including the common corner. -/
theorem restore_rows (b : Boundary n) (hi : i ≤ n) : restore b i n = b.rows i := by
  rcases hi.eq_or_lt with rfl|l
  · rw [restore_cols,b.top]
  rw [restore,ite_eq_left l,ite_eq_right (by omega)]

/-- The reverse recursion at an interior index. -/
theorem restore_step (b : Boundary n) (hi : i < n) (hj : j < n) :
    restore b i j = prior (restore b i (j+1)) (restore b (i+1) j)
      (restore b (i+1) (j+1)) := by
  rw [restore,ite_eq_left hi,ite_eq_left hj]

/-- The forward rule can be undone at each interior index. -/
theorem prior_tab (A : Square n) (hi : i < n) (hj : j < n) :
    backward n (tab A i (j+1)) (tab A (i+1) j) (tab A (i+1) (j+1)) =
      (tab A i j,entry A i j) := by
  rw [tab.eq_3]
  exact backward_forward ((tab_edges A).second i j hi.le hj)
    ((tab_edges A).first i j hi hj.le) ((tab_fits A i (j+1)).1.mono hi.le) _

/-- Reversing both outer chains of an array recovers every partition. -/
theorem restore_boundary (A : Square n) (hi : i ≤ n) (hj : j ≤ n) :
    restore (boundary A) i j = tab A i j := by
  induction hi using Nat.decreasingInduction generalizing j with
  | self =>
    rw [restore_cols]
    simp [boundary,min_eq_left hj]
  | of_succ i hi ih =>
    induction hj using Nat.decreasingInduction with
    | self =>
      rw [restore_rows _ hi.le]
      simp [boundary,min_eq_left hi.le]
    | of_succ j hj jh =>
      rw [restore_step _ hi hj,jh,ih hj.le,ih hj]
      exact congrArg Prod.fst (prior_tab A hi hj)

/-- The original entries are the last carries of the reverse sweep. -/
def read (b : Boundary n) : Square n := fun i j =>
  up (restore b i (j.val+1)) (restore b (i.val+1) j) (restore b (i.val+1) (j.val+1)) n

/-- The inverse map recovers all multiplicities. -/
theorem read_boundary (A : Square n) : read (boundary A) = A := by
  funext i j
  have hi := i.isLt
  have hj := j.isLt
  rw [read,restore_boundary _ hi.le hj,restore_boundary _ hi hj.le,restore_boundary _ hi hj]
  have e := congrArg Prod.snd (prior_tab A hi hj)
  simpa [backward,entry,hi,hj] using e

/-- Outgoing interlacing edges are recovered at each corner of a
rectangle by descending induction in both indices. -/
theorem restore_inter (b : Boundary n) (hi : i ≤ n) (hj : j ≤ n) :
    (i < n → Inter (restore b (i+1) j) (restore b i j)) ∧
    (j < n → Inter (restore b i (j+1)) (restore b i j)) := by
  induction hi using Nat.decreasingInduction generalizing j with
  | self =>
    rw [restore_cols,restore_cols b (j+1)]
    exact ⟨fun h => (Nat.lt_irrefl _ h).elim, b.colChain.step j⟩
  | of_succ i hi ih =>
    induction hj using Nat.decreasingInduction with
    | self =>
      rw [restore_rows b hi,restore_rows b hi.le]
      exact ⟨b.rowChain.step i,fun h => (Nat.lt_irrefl _ h).elim⟩
    | of_succ j hj jh =>
      have e := prior_inter (jh.1 hi) ((ih hj.le).2 hj)
      rw [restore_step b hi hj]
      exact ⟨fun _ => e.2,fun _ => e.1⟩

/-- Every reconstructed partition fits its two rectangle dimensions.
The length bounds propagate backwards from the boundary chains. -/
theorem restore_fits (b : Boundary n) (hi : i ≤ n) (hj : j ≤ n) :
    Fits i (restore b i j) ∧ Fits j (restore b i j) := by
  constructor
  · induction hj using Nat.decreasingInduction with
    | self => rw [restore_rows b hi]; exact b.rowChain.fits hi
    | of_succ j hj ih => exact ((restore_inter b hi hj.le).2 hj).fits_right ih
  · induction hi using Nat.decreasingInduction with
    | self => rw [restore_cols]; exact b.colChain.fits hj
    | of_succ i hi ih => exact ((restore_inter b hi.le hj).1 hi).fits_right ih

/-- A row with no parts is zero. -/
theorem Fits.empty {r : Row} (h : Fits 0 r) : r = 0 :=
  funext fun i => h i (Nat.zero_le i)

/-- Reapplying the forward rule recovers every reconstructed partition. -/
theorem tab_read (b : Boundary n) (hi : i ≤ n) (hj : j ≤ n) :
    tab (read b) i j = restore b i j := by
  induction i generalizing j with
  | zero => rw [tab, (restore_fits b hi hj).1.empty]
  | succ i ih =>
    induction j with
    | zero => rw [tab_zero, (restore_fits b hi hj).2.empty]
    | succ j jh =>
      have li : i < n := hi
      have lj : j < n := hj
      rw [tab.eq_3,ih li.le hj,jh lj.le,ih li.le lj.le,restore_step b li lj,
        entry,dite_eq_left li,dite_eq_left lj,read]
      exact forward_backward ((restore_inter b li.le hj).1 li)
        ((restore_inter b hi lj.le).2 lj) ((restore_fits b li.le hj).1.mono li.le)

/-- Every pair of interlacing chains with common terminal row occurs. -/
theorem boundary_read (b : Boundary n) : boundary (read b) = b := by
  apply Boundary.ext
  · funext i
    change tab _ (min i n) n = _
    rw [tab_read b (min_le_right _ _) le_rfl,restore_rows b (min_le_right _ _)]
    rcases le_total i n with h|h
    · rw [min_eq_left h]
    rw [min_eq_right h,b.rowChain.stop i h]
  · funext j
    change tab _ n (min j n) = _
    rw [tab_read b le_rfl (min_le_right _ _),restore_cols]
    rcases le_total j n with h|h
    · rw [min_eq_left h]
    rw [min_eq_right h,b.colChain.stop j h]

/-- Bijection for a square of arbitrary nonnegative multiplicities.
The two interlacing chains include the empty boundary and the full square. -/
def squareEquiv (n : ℕ) : Square n ≃ Boundary n :=
  ⟨boundary, read, read_boundary, boundary_read⟩

end SymFun.HookRibbon.Circular.PrefixSignature
