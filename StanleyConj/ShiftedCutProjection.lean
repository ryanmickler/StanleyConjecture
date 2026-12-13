import StanleyConj.ShiftedDifference
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Projecting the difference at a common corner

The restriction to subdiagrams of the output makes it possible to replace
one input by its difference at the corner. The other shifted Jack factor
is supported on the interval where the corner can be deleted.
-/

open SymFun MvPolynomial Finset UnionCorr.GrojProofs
open scoped Classical

noncomputable section
namespace ShiftedJack

local notation "K" => RatFunc ℚ
local notation "α" => jackAlpha
local notation "J" => jackJ α
variable {μ ν lam η β γ : YoungDiagram} {P : YoungDiagram → SymFun K}

variable {N t j d : ℕ} {b : ℕ × ℕ}

/-- Between two diagrams with the same removable corner, the corner
is removable from every intermediate shape. -/
theorem corner_between (hn : Corner ν b) (hl : Corner lam b) (h₁ : ν ≤ μ) (h₂ : μ ≤ lam) :
    Corner μ b := Molev.restrict_corner hl h₂ (h₁ hn.mem)

/-- If μ contains b and b is removable from ν and λ, the projection is
unchanged on replacing the first interpolant by its finite difference.
The construction supplies both the degree estimate and the new top term. -/
theorem difference_lift (hP : IsJackP α P) (hm : (t,j) ∈ μ) (hn : Corner ν (t,j))
    (hl : Corner lam (t,j)) :
    ∃ (N : ℕ) (R : NodePoly N), 0 < N ∧ lam.size ≤ N ∧ R.IsSymmetric ∧
      R.totalDegree ≤ μ.size-1+ν.size ∧
      homogeneousComponent (μ.size-1+ν.size) R =
        toPoly N (pderiv 1 (J P μ) * J P ν) ∧
      pairing P μ ν lam = project P lam (fun κ => eval (node N κ) R) := by
  let N := lam.size + μ.size + ν.size + t + 1
  have hN : 0 < N := Nat.succ_pos _
  have hs := lassalle_math_0703487v2_sec_3_shift_top_part hP
  obtain ⟨F,hF,hFd,hFt,hFv⟩ := hs N _ hN (by unfold N; omega) _ (homogeneousJ hP μ)
  obtain ⟨G,hG,hGd,hGt,hGv⟩ := hs N _ hN (by unfold N; omega) _ (homogeneousJ hP ν)
  obtain ⟨Q,hQ⟩ := Difference.polynomial (j := j) (show t < N by unfold N; omega)
    (homogeneousJ hP μ) hF hFd hFt
  refine ⟨N,Q*G,hN,by unfold N; omega,hQ.sym.mul hG,
    (totalDegree_mul _ _).trans (Nat.add_le_add hQ.deg hGd),?_,?_⟩
  · rw [top_mul hQ.deg hGd,hQ.top,hGt,map_mul]
  rw [pairing,← sub_eq_zero,← map_sub]
  apply project_of_zero_below hP
  intro ρ hρ
  have hr : ρ.size ≤ lam.size := card_le_card (show ρ.cells ⊆ lam.cells from hρ)
  have hk : ρ.length ≤ N := ρ.length_le_size.trans (by unfold N; omega)
  simp only [Pi.sub_apply,Pi.mul_apply,map_mul,hGv ρ hk]
  rw [← shiftedJ]
  by_cases hh : ν ≤ ρ
  · obtain ⟨τ,he⟩ := (corner_between hn hl hh hρ).exists_cut
    have hτ : τ.length ≤ N := τ.length_le_size.trans (by rw [he.size] at hr; unfold N; omega)
    rw [hQ.val ρ τ he,hFv ρ hk,hFv τ hτ,← shiftedJ,
      extra hP (show ¬ μ ≤ τ from fun h => he.absent (h hm)),sub_zero,sub_self]
  · rw [extra hP hh,mul_zero,mul_zero,sub_self]

/-- In defect one only the derivative of the first input contributes. -/
theorem difference_pair (hP : IsJackP α P) (hm : b ∈ μ) (hn : Corner ν b)
    (hl : Corner lam b) (hd : μ.size + ν.size = lam.size+1) :
    pairing P μ ν lam = jackForm α (pderiv 1 (J P μ) * J P ν) (J P lam) := by
  rcases b with ⟨t,j⟩
  have hp : 0 < μ.size := card_pos.mpr ⟨_,hm⟩
  obtain ⟨N,R,hN,hL,hs,hr,ht,he⟩ := difference_lift hP hm hn hl
  have h₁ : μ.size-1+ν.size = lam.size := by omega
  rw [h₁] at hr ht
  rw [he]
  apply project_leading hP (lassalle_math_0703487v2_sec_3_shift_top_part hP) hN hL hs hr _ ht
  rw [← h₁]
  exact IsWeightedHomogeneous.mul (IsWeightedHomogeneous.pderiv (homogeneousJ hP μ)
    (show μ.size-1+(↑(1 : ℕ+) : ℕ) = μ.size by simp; omega)) (homogeneousJ hP ν)

/-- In top degree a common corner of ν and λ excludes every first
input containing it. This removes the unwanted derivative terms. -/
theorem jackPair_zero_corner (hP : IsJackP α P) (hm : b ∈ μ) (hn : Corner ν b)
    (hl : Corner lam b) (hd : μ.size + ν.size = lam.size) :
    jackPair α P μ ν lam = 0 := by
  rcases b with ⟨t,j⟩
  have hp : 0 < μ.size := card_pos.mpr ⟨_,hm⟩
  obtain ⟨N,R,hN,hL,hs,hr,_,he⟩ := difference_lift hP hm hn hl
  rw [← pairing_eq_jackPair hP hd, he]
  exact project_below hP (lassalle_math_0703487v2_sec_3_shift_top_part hP) hN hL _ le_rfl hs (fun m hm => (le_totalDegree hm).trans_lt
    (hr.trans_lt (by omega))) (fun _ _ => rfl)

end ShiftedJack
