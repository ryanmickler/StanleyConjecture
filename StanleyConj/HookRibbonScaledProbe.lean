import StanleyConj.HookRibbonScaledEquivariant

/-!
# Horizontal changes of the staircase

For (10) of `notes/hook_family/scaled_dilation.md`, lengthen the first `k`
rows of the inner staircase by one. The added column is either empty in
the skew shape or occupied by a new box in row `k`. We compute the change
in the first input's arm sum in both cases.
-/

noncomputable section
namespace SymFun.HookRibbon.Scaled.Probe

open Finset UnionCorr UnionCorr.Window UnionCorr.StairTC Geo

variable {n k : ℕ} {e : Bool}

/-- Left endpoint in row `i` after growing the bottom `k` rows. -/
def left (n k i : ℕ) := n-i + if i < k then 1 else 0

/-- Right endpoint. A true flag widens the ribbon in row `k`. -/
def right (n k : ℕ) (e : Bool) (i : ℕ) := left n (k+e.toNat) i

/-- The two horizontal changes have one ribbon in each row. -/
def rows (n k : ℕ) (e : Bool) : Layout (n+1) where
  bot i := i.val
  top i := i.val
  left i := left n k i
  right i := right n k e i
  rows _ := le_rfl
  cols i := by simp only [right, left]; split_ifs <;> omega
  sep i j h := by
    refine ⟨h,?_⟩
    have := e.toNat_le
    simp only [left,right]
    split_ifs <;> omega

/-- The skew cells are the closed row intervals. -/
theorem mem (c : ℕ × ℕ) :
    c ∈ skewCells (rows n k e).inner (rows n k e).outer ↔
      c.1 ≤ n ∧ left n k c.1 ≤ c.2 ∧ c.2 ≤ right n k e c.1 := by
  rw [Layout.mem]
  simp only [Layout.part, rows]
  constructor
  · rintro ⟨i,h₁,h₂,h₃,h₄,_⟩
    rw [show c.1 = i.val by omega]
    exact ⟨by omega,h₃,h₄⟩
  · rintro ⟨h,h₁,h₂⟩
    exact ⟨⟨c.1,by omega⟩,le_rfl,le_rfl,h₁,h₂,.inl rfl⟩

/-- The inner shape depends only on the number of lengthened rows. -/
theorem row_length (hk : k ≤ n) (i : ℕ) :
    (rows n k e).inner.rowLen i = left n k i := by
  apply rowLen_eq_of_mem
  intro j
  have hs := mem (n := n) (k := k) (e := e) (i,j)
  simp only [skewCells, mem_sdiff] at hs
  change (i,j) ∈ (rows n k e).inner.cells ↔ _
  constructor
  · intro hij
    have ho := (rows n k e).le hij
    have hm : (i,j) ∈ (rows n k e).outer.cells := ho
    simp only [Layout.outer, rows, mem_biUnion, mem_univ, true_and, mem_union,
      mem_Iic, Prod.le_def] at hm
    obtain ⟨u,hu⟩ := hm
    by_contra! h
    apply (hs.mpr ⟨by omega,h,?_⟩).2 hij
    have := e.toNat_le
    simp only [right, left] at hu ⊢
    split_ifs at hu ⊢ <;> omega
  · intro h
    have hi : i ≤ n := by unfold left at h; split_ifs at h <;> omega
    have ho : (i,j) ∈ (rows n k e).outer.cells := by
      refine mem_biUnion.mpr ⟨⟨i,by omega⟩,mem_univ _,mem_union.mpr (.inr ?_)⟩
      exact mem_Iic.mpr ⟨le_rfl,le_of_lt h⟩
    by_contra hn
    exact (not_le.mpr h) (hs.mp ⟨ho,hn⟩).2.1

/-- Summing arms row by row gives a sum of binomial coefficients. -/
theorem arm_rows (μ : YoungDiagram) (h : μ.colLen 0 ≤ n) :
    armSum μ = ∑ i ∈ range n, (μ.rowLen i).choose 2 := by
  rw [armSum, UnionCorr.Table.sum_cells_rows μ h]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.choose_two_right, ← sum_range_id, ← sum_range_reflect (fun k => k) (μ.rowLen i)]
  refine sum_congr rfl fun j _ => ?_
  simp only [YoungDiagram.arm]
  omega

/-- The bottom `k` rows add `kn - binom(k,2)` to the arm sum. -/
theorem arm_change (hk : k ≤ n) :
    (armSum (rows n k e).inner : ℤ) - armSum (staircase n) =
      (k : ℤ) * n - k.choose 2 := by
  have h₁ : (rows n k e).inner.colLen 0 ≤ n := by
    by_contra! hn
    have he := YoungDiagram.mem_iff_lt_colLen.mpr
      (show (n,0).1 < (rows n k e).inner.colLen (n,0).2 from hn)
    rw [YoungDiagram.mem_iff_lt_rowLen, row_length hk] at he
    simp [left,not_lt.mpr hk] at he
  have h₂ : (staircase n).colLen 0 ≤ n := by
    by_contra! hn
    have he := YoungDiagram.mem_iff_lt_colLen.mpr
      (show (n,0).1 < (staircase n).colLen (n,0).2 from hn)
    change (n,0) ∈ (staircase n).cells at he
    rw [mem_staircase] at he
    simp at he
  have hr (i : ℕ) : (staircase n).rowLen i = n-i := by
    apply rowLen_eq_of_mem
    intro j
    change (i,j) ∈ (staircase n).cells ↔ _
    rw [mem_staircase]; simp; omega
  rw [arm_rows _ h₁,arm_rows _ h₂, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  have hi (i : ℕ) (h : i ∈ range n) :
      (((rows n k e).inner.rowLen i).choose 2 : ℤ) - ((staircase n).rowLen i).choose 2 =
      if i < k then (n : ℤ) - i else 0 := by
    rw [row_length hk, hr, left]
    split
    · rw [Nat.choose_succ_succ _ 1, Nat.choose_one_right, Nat.cast_add, show Nat.succ 1 = 2 by rfl]
      rw [mem_range] at h
      omega
    · simp
  rw [sum_congr rfl hi, ← sum_filter, show (range n).filter (· < k) = range k by
    ext i; simp; omega, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    ← Nat.cast_sum, sum_range_id, Nat.choose_two_right]

variable {a b : ℕ}

/-- A diagram with an added column, specified by the two horizontal lengths
and their physical endpoint equations. -/
def diagram (a b k : ℕ) (e : Bool) (x : Profile (a+b+1))
    (h₁ : ∀ i : Fin (a+b+1), right (a+b) k e i = left (a+b) k i + x (.span i))
    (h₂ : ∀ i j : Fin (a+b+1), i.val+1 = j.val →
      left (a+b) k i = right (a+b) k e j + 1 + x (.gap i)) : Diagram a b where
  μ := (rows (a+b) k e).inner
  lam := (rows (a+b) k e).outer
  le := (rows (a+b) k e).le
  sq := (rows (a+b) k e).sq
  src := Equiv.ofBijective _ (rows (a+b) k e).source_bijective
  tgt := Equiv.ofBijective _ (rows (a+b) k e).target_bijective
  x := x
  y := 0
  diag i := ⟨h₁ i,rfl⟩
  gap i j h := ⟨h₂ i j h,h.symm⟩

/-- Widen one span by one box. -/
def widen (i : Fin (a+b+1)) : Diagram a b :=
  diagram a b i true (Pi.single (.span i) 1)
    (by
      intro j
      simp [right, left, Pi.single_apply, Fin.ext_iff]
      split_ifs <;> omega)
    (by
      intro j l h
      simp [right, left]
      split_ifs <;> omega)

/-- Insert an empty column after the ribbon indexed by `i`. -/
def insertGap (i : Fin (a+b+1)) : Diagram a b :=
  diagram a b (i.val+1) false (Pi.single (.gap i) 1)
    (by intro j; simp [right])
    (by
      intro j l h
      simp [right, left, Pi.single_apply, Fin.ext_iff]
      split_ifs <;> omega)

/-- Every one-step horizontal realization measures the same ratio
exponent. This allows the staircase counts to use explicit row lengths. -/
theorem exponent (S : Diagram a b) {v : HookVar (a+b+1)} (hx : S.x = Pi.single v 1) :
    ratioExponent a b v = (base a b).first - S.first := by
  obtain ⟨P⟩ := Partition.exists_partition a b
  obtain ⟨i,hi⟩ := P.least_exists
  have hz (T : Diagram a b) :
      T.first + (P.unit i .q + ∑ j, (T.x j : ℤ) * P.slope i j) = 0 := by
    change P.power T i .q = 0
    exact congrFun ((P.mem_origin T i).mp (P.least_origin T hi)) 0
  have h₀ := hz (base a b)
  have h₁ := hz S
  have hb : (base a b).x = 0 := rfl
  simp only [hb, Pi.zero_apply, Nat.cast_zero, zero_mul, sum_const_zero, add_zero] at h₀
  simp [hx, Pi.single_apply] at h₁
  rw [← P.least_slope hi]
  omega

end SymFun.HookRibbon.Scaled.Probe
