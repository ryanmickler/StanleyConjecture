import StanleyConj.MacdonaldFlowGeneratorLinear
import StanleyConj.MacdonaldFlowPairing

/-!
# Direct slots detect truncated chain maps

A y-linear map killed by y^s is determined by its values on
the initial cell of each chain. Only the final s entries in a target
chain can occur there. We use the corresponding direct slots in
§2, (5), of `879bab1:notes/macdonald_flow_tangent_cone.md`.
No rank or smoothness assumption on the commuting pair is used.
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr

namespace MacdonaldFlow.Cone.Generators

open Classical


open WGA Window YoungDiagram

variable {ν μ lam : YoungDiagram} {s : ℕ}

/-- The skew interval in each growing column starts at the initial
height and ends just below the final height. -/
theorem bounds (a : Skew ν lam) :
    ν.colLen a.val.2 ≤ a.val.1 ∧ a.val.1 < lam.colLen a.val.2 := by
  have ha := mem_sdiff.mp a.property
  exact ⟨le_of_not_gt fun h => ha.2 (mem_iff_lt_colLen.mpr h),mem_iff_lt_colLen.mp ha.1⟩

/-- Write B for the upward shift in each column of λ ∖ ν. If B^s M = 0,
an entry of M whose target has at least s cells above it must vanish.
Induction on s reads that entry in the row reached by shifting upwards.
Only the last s cells of a target chain can have nonzero coefficients. -/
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

/-- Let M commute with the vertical shift B and satisfy M B^s = 0.
Its values on the first cell of each source chain determine M.
Commutation gives B^s M = 0, so `cutoff_entry` restricts those values
to the last s cells of the target chains. If these selected entries
vanish, induction up each source column proves M = 0. This is the
injectivity needed for the direct-slot bound, including s = 0. -/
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
