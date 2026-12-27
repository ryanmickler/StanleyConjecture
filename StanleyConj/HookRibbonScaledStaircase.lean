import StanleyConj.HookRibbonScaledRealization

/-!
# The zero profiles on the staircase core

At the core every span and gap is one and there are no skew pair
normals. We compute the remaining plane exponents of (2) in
`notes/hook_family/scaled_dilation.md` at `da87d9f` by comparing arm and
leg sums on successive staircases. Only their difference is needed.
-/

noncomputable section
namespace SymFun.HookRibbon.Scaled

open Finset Geo UnionCorr UnionCorr.Window UnionCorr.StairTC UnionCorr.TanChar

/-- Single-cell ribbons in staircase order. -/
def stairs (n : ℕ) : Layout (n+1) where
  bot i := i.val
  top i := i.val
  left i := n - i.val
  right i := n - i.val
  rows _ := le_rfl
  cols _ := le_rfl
  sep _ _ h := ⟨h, by omega⟩

/-- The lower closure of the staircase diagonal is the outer staircase. -/
theorem stairs_outer (n : ℕ) : (stairs n).outer = staircase (n+1) := by
  ext c
  simp only [mem_staircase, Layout.outer, mem_biUnion, mem_univ, true_and, mem_union,
    mem_Iic, Prod.le_def, stairs, or_self]
  constructor
  · rintro ⟨i,hi⟩; omega
  · intro hc
    exact ⟨⟨c.1,by omega⟩,le_rfl,by simp; omega⟩

/-- Removing the staircase diagonal leaves the smaller staircase. -/
theorem stairs_inner (n : ℕ) : (stairs n).inner = staircase n := by
  ext c
  have he : c ∈ skewCells (stairs n).inner (stairs n).outer ↔ c.1+c.2=n := by
    rw [Layout.mem]
    simp only [Layout.part, stairs]
    constructor
    · rintro ⟨i,hi⟩; omega
    · intro h; exact ⟨⟨c.1,by omega⟩,by simp; omega⟩
  rw [skewCells, mem_sdiff, stairs_outer, mem_staircase] at he
  have h := (stairs n).le
  rw [stairs_outer] at h
  have hh : c ∈ (stairs n).inner.cells → c.1+c.2 < n+1 := fun h' => mem_staircase.mp (h h')
  rw [mem_staircase]
  by_cases h : c ∈ (stairs n).inner.cells <;> simp [h] at * <;> omega

/-- The core triple with zero horizontal and vertical profiles. -/
def base (a b : ℕ) : Diagram a b where
  μ := (stairs (a+b)).inner
  lam := (stairs (a+b)).outer
  le := (stairs (a+b)).le
  sq := (stairs (a+b)).sq
  src := Equiv.ofBijective _ (stairs (a+b)).source_bijective
  tgt := Equiv.ofBijective _ (stairs (a+b)).target_bijective
  x := 0
  y := 0
  diag _ := ⟨rfl,rfl⟩
  gap i j h := by
    change a+b-i.val = a+b-j.val+1+0 ∧ j.val = i.val+1+0
    omega

/-- The active part of the staircase contains every input box, and
none of the diagonal boxes has a neighbour in the skew diagram. -/
theorem ribbon_stairs (n : ℕ) : ribbonNormalWts (staircase n) (staircase (n+1)) = 0 := by
  classical
  have ha : ∀ c ∈ (staircase n).cells, Active (staircase n) (staircase (n+1)) c := by
    intro c hc
    rw [mem_staircase] at hc
    exact ⟨⟨(c.1,n-c.1),mem_skewCells_staircase.mpr (by simp; omega),rfl⟩,
      ⟨(n-c.2,c.2),mem_skewCells_staircase.mpr (by simp; omega),rfl⟩⟩
  have hp : normalPairs (staircase n) (staircase (n+1)) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨x,y⟩ h
    simp only [normalPairs, mem_filter, mem_product, mem_skewCells_staircase,
      NormalPair, UnionCorr.step] at h
    obtain ⟨⟨hx,hy⟩,h⟩ := h
    rcases h with ⟨_,⟨h,_⟩|⟨_,z,hz,e⟩⟩ | ⟨_,⟨_,z,hz,e⟩|⟨h,_⟩⟩
    all_goals try rw [Prod.ext_iff] at e
    all_goals omega
  have he : (staircase n).cells.filter (fun c => ¬Active (staircase n) (staircase (n+1)) c) = ∅ :=
    eq_empty_of_forall_notMem fun c h => (mem_filter.mp h).2 (ha c (mem_filter.mp h).1)
  simp [ribbonNormalWts, he, hp]

/-- Successive staircase sizes differ by the length of the new diagonal. -/
theorem stair_size (n : ℕ) : (staircase n).size = (n+1).choose 2 := by
  induction n with
  | zero => simp [YoungDiagram.size, staircase]
  | succ n ih =>
    have h : (staircase n).cells ⊆ (staircase (n+1)).cells := by
      intro c hc; rw [mem_staircase] at hc ⊢; omega
    have he := card_sdiff_add_card_eq_card h
    rw [show (staircase (n+1)).cells \ (staircase n).cells =
      skewCells (staircase n) (staircase (n+1)) from rfl, card_skewCells_staircase] at he
    rw [Nat.choose_succ_succ (n+1) 1, Nat.choose_one_right, ← ih]
    exact he.symm

/-- In the larger staircase each old box gains one leg unit relative
to its former arm length. All new boxes have zero leg length. -/
theorem stair_difference (n : ℕ) :
    legSum (staircase (n+1)) = armSum (staircase n) + (staircase n).size := by
  have h : (staircase n).cells ⊆ (staircase (n+1)).cells := by
    intro c hc; rw [mem_staircase] at hc ⊢; omega
  have hr (i : ℕ) : (staircase n).rowLen i = n-i := by
    apply rowLen_eq_of_mem
    intro j
    change (i,j) ∈ (staircase n).cells ↔ _
    rw [mem_staircase]; simp; omega
  have hc (j : ℕ) : (staircase (n+1)).colLen j = n+1-j := by
    apply colLen_eq_of_mem
    intro i
    change (i,j) ∈ (staircase (n+1)).cells ↔ _
    rw [mem_staircase]; simp; omega
  unfold legSum armSum YoungDiagram.size
  rw [← sum_sdiff h, sum_eq_zero (fun c h' => by
    have he := mem_skewCells_staircase.mp h'
    rw [YoungDiagram.leg,hc]; omega), zero_add]
  exact (sum_congr rfl (fun c h' =>
    show (staircase (n+1)).leg c = (staircase n).arm c + 1 by
      rw [mem_staircase] at h'
      rw [YoungDiagram.leg, YoungDiagram.arm, hr, hc]; omega)).trans
        (by simp [sum_add_distrib])


/-- The first row of the hook contributes all its arm lengths. -/
theorem arm_hook (r l : ℕ) : armSum (hookShape r l) = (r+1).choose 2 := by
  have hz : ∑ i ∈ range l, ∑ j ∈ range ((hookShape r l).rowLen (i+1)),
      (hookShape r l).arm (i+1,j) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    simp [YoungDiagram.arm,hookShape_rowLen_succ (mem_range.mp hi)]
  rw [armSum, UnionCorr.Table.sum_cells_rows (hookShape r l) (R := l+1) (by rw [hookShape_colLen_zero]),
    sum_range_succ', hookShape_rowLen_zero, hz, zero_add, Nat.choose_two_right,
    ← sum_range_id, ← sum_range_reflect (fun k => k) (r+1)]
  apply sum_congr rfl
  intro j _
  simp only [YoungDiagram.arm, hookShape_rowLen_zero]
  omega

/-- The sum of the positive integers from one to `n`. -/
theorem triangular (n : ℕ) :
    (∑ i ∈ range n, ((i : ℤ)+1)) = ((n+1).choose 2 : ℤ) := by
  have h : (∑ i ∈ range n, (i+1)) = (n+1).choose 2 := by
    rw [Nat.choose_two_right, ← sum_range_id, sum_range_succ']
    simp
  exact_mod_cast h

end SymFun.HookRibbon.Scaled
