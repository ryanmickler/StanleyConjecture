import StanleyConj.UnionHorizontal

/-!
# Monomial points on the double cover

Section 2 of `notes/skew_flag_lr/flag_pushforward.md` (29 December 2026).
Build the Young diagram upstairs, and compute its invariant tangent product
from its ordinary arms and legs.
-/

noncomputable section
namespace UnionCorr.Horizontal
open Finset YoungDiagram EnumerativeCombinatorics

variable {μ ν : YoungDiagram}

/-- Move a cell into a doubled row with offset b. -/
def move (b : ℕ) (c : ℕ × ℕ) : ℕ × ℕ := (2*c.1+b,c.2)

/-- Within either parity no two cells are identified. -/
theorem move_inj (b : ℕ) : Function.Injective (move b) := by
  rintro ⟨i,j⟩ ⟨r,s⟩ h
  simp only [move, Prod.mk.injEq] at h
  congr 1 <;> omega

/-- The two parity sets used for the even and odd monomials upstairs. -/
def doubledCells (μ ν : YoungDiagram) :=
  ν.cells.image (move 0) ∪ μ.cells.image (move 1)

/-- For a horizontal pair the two interlaced columns fill an initial interval. -/
theorem mem_doubledCells (h : IsHorizontalStrip μ ν) (i j : ℕ) :
    (i,j) ∈ doubledCells μ ν ↔ i < ν.colLen j + μ.colLen j := by
  have hg := column_gap h j
  rw [doubledCells, mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨⟨r,s⟩,hr,he⟩ | ⟨⟨r,s⟩,hr,he⟩) <;>
      simp only [move, Prod.mk.injEq] at he <;> obtain ⟨rfl,rfl⟩ := he <;>
      have ht := mem_iff_lt_colLen.mp (show (r,s) ∈ _ from hr) <;> omega
  · intro hi
    by_cases hp : i % 2 = 0
    · exact Or.inl ⟨(i/2,j),mem_iff_lt_colLen.mpr (by omega),
        Prod.ext (by simp [move]; omega) rfl⟩
    · exact Or.inr ⟨(i/2,j),mem_iff_lt_colLen.mpr (by omega),
        Prod.ext (by simp [move]; omega) rfl⟩

/-- The diagram of the monomial ideal J + zI. -/
def doubled (h : IsHorizontalStrip μ ν) : YoungDiagram where
  cells := doubledCells μ ν
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨a,b⟩ ⟨ha,hb⟩ hi
    change a ≤ i at ha
    change b ≤ j at hb
    exact (mem_doubledCells h a b).mpr (lt_of_le_of_lt ha
      (((mem_doubledCells h i j).mp hi).trans_le
        (Nat.add_le_add (ν.colLen_anti _ _ hb) (μ.colLen_anti _ _ hb))))

/-- The doubled column height is the sum of the old and new heights. -/
theorem doubled_col (h : IsHorizontalStrip μ ν) (j : ℕ) :
    (doubled h).colLen j = ν.colLen j + μ.colLen j := by
  have ht (i : ℕ) : i < (doubled h).colLen j ↔ i < ν.colLen j + μ.colLen j :=
    mem_iff_lt_colLen.symm.trans (mem_doubledCells h i j)
  have := ht ((doubled h).colLen j)
  have := ht (ν.colLen j + μ.colLen j)
  omega

/-- The rows upstairs alternate between the new diagram and the old one. -/
theorem doubled_rows (h : IsHorizontalStrip μ ν) (i : ℕ) :
    (doubled h).rowLen (2*i) = ν.rowLen i ∧
    (doubled h).rowLen (2*i+1) = μ.rowLen i := by
  have he (j : ℕ) : j < (doubled h).rowLen (2*i) ↔ j < ν.rowLen i := by
    rw [← mem_iff_lt_rowLen, ← mem_iff_lt_rowLen, mem_iff_lt_colLen, mem_iff_lt_colLen,
      doubled_col]
    have := column_gap h j
    omega
  have ho (j : ℕ) : j < (doubled h).rowLen (2*i+1) ↔ j < μ.rowLen i := by
    rw [← mem_iff_lt_rowLen, ← mem_iff_lt_rowLen, mem_iff_lt_colLen, mem_iff_lt_colLen,
      doubled_col]
    have := column_gap h j
    omega
  have := he (ν.rowLen i)
  have := he ((doubled h).rowLen (2*i))
  have := ho (μ.rowLen i)
  have := ho ((doubled h).rowLen (2*i+1))
  omega

/-- The product identity in equation (3), computed directly from the cells
upstairs. -/
theorem doubled_euler (h : IsHorizontalStrip μ ν) :
    (∏ c ∈ (doubled h).cells, invariant ((doubled h).arm c) ((doubled h).leg c)) =
      (-1)^μ.size * hooks μ * hooks ν := by
  have hd : Disjoint (ν.cells.image (move 0)) (μ.cells.image (move 1)) := by
    rw [disjoint_left]
    intro c hc hc'
    obtain ⟨a,_,rfl⟩ := mem_image.mp hc
    obtain ⟨b,_,he⟩ := mem_image.mp hc'
    simp only [move, Prod.mk.injEq] at he
    omega
  rw [← stripEuler_eq h, show (doubled h).cells = doubledCells μ ν from rfl, doubledCells,
    prod_union hd, prod_image (move_inj 0).injOn, prod_image (move_inj 1).injOn]
  unfold stripEuler
  congr 1
  · apply prod_congr rfl
    intro c _
    simp only [arm, leg, move, add_zero, (doubled_rows h c.1).1, doubled_col]
    congr 1
  · apply prod_congr rfl
    intro c _
    simp only [arm, leg, move, (doubled_rows h c.1).2, doubled_col]
    congr 1

end UnionCorr.Horizontal
