import StanleyConj.MacdonaldFlowGeneratorLinear
import StanleyConj.MacdonaldFlowPairing

/-!
# A map commuting with y and killed by y^s is determined by few entries

Let B be the matrix of multiplication by y on the skew module
W := I_ν/I_λ in the basis of the cells of λ/ν. In this basis B moves each
cell up by one row within its column, and sends the top cell of each
column of λ/ν to zero; the cells of λ/ν in one column form a *chain*.
This module proves `MacdonaldFlow.Cone.Generators.chain_zero`: a matrix M
with MB = BM and MB^s = 0 is zero if its entries M(a, b) vanish for every
cell b at the bottom of its chain and every cell a among the top s cells
of its chain. Such entries correspond to the direct slots with s levels of
(5) in `notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §2
(`MacdonaldFlowGeneratorGraph`). No hypothesis on the commuting pair is
used beyond these two equations.

## Notation

Diagrams are in French notation and Lean cells are pairs (row, column),
counted from zero. The entry M(a, b) is the coefficient of the cell a in
the image of the cell b.

## Sources

`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §2, (5);
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
"Constructing the presentation", item 3.
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr

namespace MacdonaldFlow.Cone.Generators

open Classical


open WGA Window YoungDiagram

variable {ν μ lam : YoungDiagram} {s : ℕ}

/-- A cell (r, c) of λ/ν satisfies V_c ≤ r < L_c, where V_c and L_c are the
lengths of column c in ν and in λ. -/
theorem bounds (a : Skew ν lam) :
    ν.colLen a.val.2 ≤ a.val.1 ∧ a.val.1 < lam.colLen a.val.2 := by
  have ha := mem_sdiff.mp a.property
  exact ⟨le_of_not_gt fun h => ha.2 (mem_iff_lt_colLen.mpr h),mem_iff_lt_colLen.mp ha.1⟩

/-- Let B be the matrix of multiplication by y on W. If B^s M = 0, then M(a, b) = 0
for every cell b and every cell a of λ/ν with at least s cells of λ/ν above
it in its column, that is, with the row of a plus s less than the length
of that column in λ. So only the top s cells of a chain can have nonzero
coefficients in the image of M. The proof is an induction on s. -/
theorem cutoff_entry (M : Matrix (Skew ν lam) (Skew ν lam) ℂ)
    (h : skewMat ν lam .y ^ s * M = 0) (a b : Skew ν lam)
    (ha : a.val.1 + s < lam.colLen a.val.2) : M a b = 0 := by
  induction s generalizing a M with
  | zero =>
    rw [pow_zero,one_mul] at h
    rw [h]
    rfl
  | succ k ih =>
    have hs : step .y a.val ∈ lam.cells \ ν.cells := by
      have hh := bounds a
      simp only [step,mem_sdiff,mem_cells,mem_iff_lt_colLen]
      omega
    let c : Skew ν lam := ⟨step .y a.val,hs⟩
    have ht : skewMat ν lam .y ^ k * (skewMat ν lam .y * M) = 0 := by
      rwa [← Matrix.mul_assoc,← pow_succ]
    have he := ih (skewMat ν lam .y * M) ht c (by simp only [c,step]; omega)
    rw [Onto.skewMat_eq,Onto.shift_mul .y _ c a rfl b] at he
    exact he

/-- Let M satisfy MB = BM and MB^s = 0. If M(a, b) = 0 whenever b is the bottom
cell of its chain (the row of b is the length in ν of its column) and a is
among the top s cells of its chain (the length in λ of its column is at
most the row of a plus s), then M = 0. Commutation gives
B^s M = 0, so `cutoff_entry` shows that the image of a bottom cell is a
combination of top cells, hence zero; MB = BM then gives zero on the other
cells of each chain, by induction up the column. The statement includes
s = 0. -/
theorem chain_zero (M : Matrix (Skew ν lam) (Skew ν lam) ℂ)
    (hc : M * skewMat ν lam .y = skewMat ν lam .y * M)
    (ht : M * skewMat ν lam .y ^ s = 0)
    (hm : ∀ a b : Skew ν lam, b.val.1 = ν.colLen b.val.2 →
      lam.colLen a.val.2 ≤ a.val.1 + s → M a b = 0) : M = 0 := by
  have hp : skewMat ν lam .y ^ s * M = 0 :=
    (Commute.pow_right (show Commute M (skewMat ν lam .y) from hc) s).eq.symm.trans ht
  have hcol (r : ℕ) (b : Skew ν lam) (hb : b.val.1 = r) : ∀ a, M a b = 0 := by
    induction r using Nat.strong_induction_on generalizing b with
    | h r ih =>
      have hh := bounds b
      by_cases hi : b.val.1 = ν.colLen b.val.2
      · intro a
        exact (le_or_gt (lam.colLen a.val.2) (a.val.1+s)).elim
          (hm a b hi) (cutoff_entry M hp a b)
      have hprev : (b.val.1-1,b.val.2) ∈ lam.cells \ ν.cells := by
        simp only [mem_sdiff,mem_cells,mem_iff_lt_colLen]
        omega
      let c : Skew ν lam := ⟨_,hprev⟩
      have he : step .y c.val = b.val := Prod.ext (by simp only [step,c]; omega) rfl
      have hz := ih (b.val.1-1) (by omega) c rfl
      intro a
      have ha : (M * skewMat ν lam .y) a c = 0 := by
        rw [hc,Matrix.mul_apply]
        simp [hz]
      rw [Onto.skewMat_eq,Onto.mul_shift] at ha
      split at ha
      next hs =>
        rwa [show (⟨step .y c.val,hs⟩ : Skew ν lam) = b from Subtype.ext he] at ha
      next hs => exact (hs (he.symm ▸ b.property)).elim
  ext a b
  exact hcol _ b rfl a

end MacdonaldFlow.Cone.Generators
