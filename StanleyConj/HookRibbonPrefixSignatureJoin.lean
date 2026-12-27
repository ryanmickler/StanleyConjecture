import StanleyConj.HookRibbonPrefixSignatureHeight

/-!
# Signed chains from two arrays

The joining and splitting operations of §2 of `prefix_count.md` at
`6ea539c` for the two arrays in `bdd_circular_heights.md` §3 at
`52e4bc7`. The negative parts are reversed within the current row
length, which changes by one at each interlacing step.
-/

namespace SymFun.HookRibbon.Circular.PrefixSignature

/-- A signed row is read only through its prescribed length. -/
abbrev Signed := ℕ → ℤ

/-- Positive and reversed negative parts in a row of length k. -/
def join (k : ℕ) (r s : Row) (i : ℕ) : ℤ :=
  if i < k then (r i : ℤ) - s (k-1-i) else 0

/-- The positive part, padded with zeros. -/
def positive (k : ℕ) (x : Signed) (i : ℕ) : ℕ :=
  if i < k then (x i).toNat else 0

/-- Reverse the negative part, padding it with zeros. -/
def negative (k : ℕ) (x : Signed) (i : ℕ) : ℕ :=
  if i < k then (-x (k-1-i)).toNat else 0

/-- The two partitions do not overlap when written at opposite ends. -/
def Separate (k : ℕ) (r s : Row) : Prop := ∀ i, i < k → r i = 0 ∨ s (k-1-i) = 0

/-- Signed interlacing between rows of lengths k+1 and k. -/
def Between (k : ℕ) (x y : Signed) : Prop :=
  ∀ i, i < k → x (i+1) ≤ y i ∧ y i ≤ x i

variable {n i j k l m : ℕ} {r s u v : Row} {x y : Signed}

/-- The sum of the two lengths fits exactly when there is no overlap.
Each given length is assumed to fit individually. -/
theorem separate_iff (hr : HasLength r l) (hs : HasLength s m) (hl : l ≤ k) (hm : m ≤ k) :
    Separate k r s ↔ l + m ≤ k := by
  constructor
  · intro h
    by_contra! bad
    have := h (l-1) (by omega)
    have a := hr (l-1)
    have b := hs (k-1-(l-1))
    omega
  · intro h i hi
    have := hr i
    have := hs (k-1-i)
    omega

/-- Splitting a joined row recovers its positive partition. -/
theorem positive_join (h : Separate k r s) (f : Fits k r) :
    positive k (join k r s) = r := by
  funext i
  by_cases hi : i < k
  · have := h i hi
    rw [positive,ite_eq_left hi,join,ite_eq_left hi]
    omega
  simp [positive,hi,f i (le_of_not_gt hi)]

/-- Splitting a joined row recovers the partition written in reverse. -/
theorem negative_join (h : Separate k r s) (f : Fits k s) :
    negative k (join k r s) = s := by
  funext i
  by_cases hi : i < k
  · have hj : k-1-i < k := by omega
    have e : k-1-(k-1-i) = i := by omega
    have w := h _ hj
    rw [e] at w
    rw [negative,ite_eq_left hi,join,ite_eq_left hj,e]
    omega
  simp [negative,hi,f i (le_of_not_gt hi)]

/-- Splitting a signed row never creates overlapping parts. -/
theorem separate_split (k : ℕ) (x : Signed) :
    Separate k (positive k x) (negative k x) := by
  intro i hi
  rw [positive,negative,ite_eq_left hi,ite_eq_left (by omega : k-1-i < k),
    show k-1-(k-1-i)=i by omega]
  omega

/-- A signed row with zero padding is recovered from its two parts. -/
theorem join_split (h : ∀ i, k ≤ i → x i = 0) :
    join k (positive k x) (negative k x) = x := by
  funext i
  by_cases hi : i < k
  · rw [join,ite_eq_left hi,positive,negative,ite_eq_left hi,
      ite_eq_left (by omega : k-1-i < k),show k-1-(k-1-i)=i by omega]
    omega
  rw [join,ite_eq_right hi,h i (by omega)]

/-- Interlacing in both unsigned chains implies signed interlacing. -/
theorem between_join (h : Inter r u) (g : Inter s v) (k : ℕ) :
    Between k (join (k+1) r s) (join k u v) := by
  intro i hi
  have a := h i
  have b := g (k-1-i)
  simp only [join,ite_eq_left hi,ite_eq_left (Nat.succ_lt_succ hi),
    ite_eq_left (show i < k+1 by omega),Nat.add_sub_cancel,
    show k-(i+1)=k-1-i by omega,show k-i=k-1-i+1 by omega]
  omega

/-- Positive parts of interlacing signed rows interlace even across zero. -/
theorem Between.pos_inter (h : Between k x y) :
    Inter (positive (k+1) x) (positive k y) := by
  intro i
  by_cases hi : i < k
  · have := h i hi
    simp only [positive,ite_eq_left hi,ite_eq_left (Nat.succ_lt_succ hi),
      ite_eq_left (show i < k+1 by omega)]
    omega
  simp [positive,hi]

/-- The reversed negative parts interlace in the same direction. -/
theorem Between.neg_inter (h : Between k x y) :
    Inter (negative (k+1) x) (negative k y) := by
  intro i
  by_cases hi : i < k
  · have := h (k-1-i) (by omega)
    simp only [negative,ite_eq_left hi,ite_eq_left (Nat.succ_lt_succ hi),
      ite_eq_left (show i < k+1 by omega),Nat.add_sub_cancel,
      show k-(i+1)=k-1-i by omega,show k-i=k-1-i+1 by omega]
    omega
  simp [negative,hi]

/-- An interlacing chain of integral signatures with its unused entries
zero and its last row repeated beyond the square. -/
structure SignedChain (n : ℕ) (c : ℕ → Signed) : Prop where
  /-- Values beyond the current length are zero. -/
  pad : ∀ k, k ≤ n → ∀ i, k ≤ i → c k i = 0
  /-- Interlacing up to the last row. -/
  step : ∀ k, k < n → Between k (c (k+1)) (c k)
  /-- Repetition beyond the last row. -/
  stop : ∀ k, n ≤ k → c k = c n

/-- Pointwise joining, with lengths capped at the size of the square. -/
def combine (n : ℕ) (u v : ℕ → Row) (k : ℕ) : Signed := join (min k n) (u k) (v k)

/-- The two unsigned chains give a signed chain. -/
theorem combine_chain {u v : ℕ → Row} (h : Chain n u) (g : Chain n v) :
    SignedChain n (combine n u v) where
  pad k hk i hi := by simp [combine,join,min_eq_left hk,not_lt.mpr hi]
  step k hk := by
    simp only [combine,min_eq_left (show k+1 ≤ n from hk),min_eq_left hk.le]
    exact between_join (h.step k hk) (g.step k hk) k
  stop k hk := by simp [combine,min_eq_right hk,h.stop k hk,g.stop k hk]

/-- Read one unsigned boundary from a signed chain. -/
def project (f : ℕ → Signed → Row) (n : ℕ) (c : ℕ → Signed) (k : ℕ) : Row :=
  f (min k n) (c k)

/-- A projection preserving interlacing, with zero value at length zero,
gives an unsigned chain with the same last index. -/
theorem project_chain (f : ℕ → Signed → Row) (z : ∀ x, f 0 x = 0)
    (step : ∀ {k x y}, Between k x y → Inter (f (k+1) x) (f k y))
    {c : ℕ → Signed} (h : SignedChain n c) : Chain n (project f n c) where
  zero := by simp [project,z]
  step k hk := by
    simp only [project,min_eq_left (show k+1 ≤ n from hk),min_eq_left hk.le]
    exact step (h.step k hk)
  stop k hk := by simp [project,min_eq_right hk,h.stop k hk]

/-- Two chains of integral signatures meeting in a common top row
with the entry after the first a positions fixed at zero. -/
structure Signatures (a b : ℕ) where
  /-- Signatures along the row boundary. -/
  rows : ℕ → Signed
  /-- Signatures along the column boundary. -/
  cols : ℕ → Signed
  /-- Row interlacing. -/
  rowChain : SignedChain (a+b+1) rows
  /-- Column interlacing. -/
  colChain : SignedChain (a+b+1) cols
  /-- The common final signature. -/
  top : rows (a+b+1) = cols (a+b+1)
  /-- The pinned entry, indexed from zero. -/
  pin : rows (a+b+1) a = 0

variable {a b : ℕ}

/-- Equality of the two lists suffices to identify signature pairs. -/
@[ext] theorem Signatures.ext {x y : Signatures a b}
    (h : x.rows = y.rows) (g : x.cols = y.cols) : x = y := by
  cases x; cases y
  congr

/-- Split both chains by the same projection. -/
def Signatures.split (w : Signatures a b) (f : ℕ → Signed → Row)
    (z : ∀ x, f 0 x = 0)
    (step : ∀ {k x y}, Between k x y → Inter (f (k+1) x) (f k y)) :
    Boundary (a+b+1) where
  rows := project f _ w.rows
  cols := project f _ w.cols
  rowChain := project_chain f z step w.rowChain
  colChain := project_chain f z step w.colChain
  top := by simp only [project,w.top]

/-- The positive boundary of a signature pair. -/
def Signatures.pos (w : Signatures a b) :=
  w.split positive (by intro x; funext i; simp [positive]) Between.pos_inter

/-- The negative boundary of a signature pair, in decreasing absolute value. -/
def Signatures.neg (w : Signatures a b) :=
  w.split negative (by intro x; funext i; simp [negative]) Between.neg_inter

end SymFun.HookRibbon.Circular.PrefixSignature
