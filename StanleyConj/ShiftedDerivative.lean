import StanleyConj.ShiftedCutProjection

/-!
# The derivative contribution at a shared corner

Adjunction and vertical Pieri express the p₁ derivative as a sum of
corner deletions. The top-degree vanishing lemma excludes every term
other than the common corner.
-/

open SymFun MvPolynomial Finset UnionCorr.GrojProofs
open scoped Classical

noncomputable section
namespace ShiftedJack

local notation "K" => RatFunc ℚ
local notation "α" => jackAlpha
local notation "J" => jackJ α
variable {μ ν lam η β γ : YoungDiagram} {P : YoungDiagram → SymFun K}

variable {b : ℕ × ℕ}

/-- Restoring a corner is a vertical one-strip. -/
theorem Cut.strip (m : Cut μ η b) : μ ∈ vStrips η 1 := by
  rcases b with ⟨t,j⟩
  refine (SchurFacts.mem_vStrips_iff _ _ _).mpr ⟨m.size,m.sub,fun i => ?_⟩
  by_cases hi : i = t
  · rw [hi,m.before.row,m.row]
  rw [m.row_eq hi]; omega

/-- The coefficient for deleting one box, before simplifying the Pieri factors. -/
def removeFactor (μ η : YoungDiagram) : K :=
  jackVPieriCoeff α η μ * jackCU α μ / (α * jackCU α η)

/-- The ordinary derivative coefficient for any candidate predecessor. -/
theorem derivative_coefficient (hP : IsJackP α P) (μ η : YoungDiagram) :
    jackForm α (pderiv 1 (J P μ)) (J P η) / jackNorm α η =
      if μ ∈ vStrips η 1 then removeFactor μ η else 0 := by
  have ha : α ≠ 0 := RatFunc.X_ne_zero
  have hx : jackForm α (pderiv 1 (J P μ)) (J P η) * α =
      jackC α η * jackC α μ *
        ∑ ρ ∈ vStrips η 1, jackVPieriCoeff α η ρ * jackForm α (P ρ) (P μ) := by
    rw [adjoint_one,← elem_one,jackJ,jackJ,smul_mul_assoc,
      knop_sahi1996_thm_6_3_jack_vertical_pieri_holds P hP η 1 le_rfl,
      jackForm_smul_left,jackForm_smul_right,jackForm,diagForm_comm,diagForm_sum_smul_left]
    simp only [jackForm]
    ring
  rw [← mul_div_cancel_right₀ (jackForm α (pderiv 1 (J P μ)) (J P η)) ha,hx]
  have hz (ρ : YoungDiagram) (_ : ρ ∈ vStrips η 1) (hne : ρ ≠ μ) :
      jackVPieriCoeff α η ρ * jackForm α (P ρ) (P μ) = 0 := by
    rw [hP.orthogonal _ _ hne,mul_zero]
  split_ifs with hm
  · rw [sum_eq_single_of_mem μ hm hz, jackForm_P_self hP,removeFactor,
      show jackNorm α η = jackCU α η * jackC α η from prod_mul_distrib]
    have := jackC_ne_zero μ
    have := jackC_ne_zero η
    have := JackWindow.upper_ne η
    field_simp
  rw [sum_eq_zero (fun ρ hρ => hz ρ hρ (by rintro rfl; contradiction))]
  simp

/-- The only predecessor contained in μ that avoids b is μ with b deleted. -/
theorem Cut.predecessor (m : Cut μ η b) (h : ν ≤ μ) (hs : ν.size = η.size)
    (hn : b ∉ ν) : ν = η := by
  apply YoungDiagram.ext
  exact eq_of_subset_of_card_le (fun c hc => m.mem.mpr
    ⟨fun he => hn (he ▸ hc), h hc⟩) hs.ge

/-- In defect one the shifted pairing reduces to an ordinary pairing
with the common corner deleted from the first input only. -/
theorem pairing_first_cut (hP : IsJackP α P) (m : Cut μ η b) (hn : Corner ν b)
    (hl : Corner lam b) (hd : μ.size + ν.size = lam.size+1) :
    pairing P μ ν lam = removeFactor μ η * jackPair α P η ν lam := by
  have hd' : η.size + ν.size = lam.size := by rw [m.size] at hd; omega
  have hh : SymFun.IsHomogeneous (pderiv 1 (J P μ)) η.size :=
    IsWeightedHomogeneous.pderiv (homogeneousJ hP μ) m.size.symm
  rw [difference_pair hP m.corner.mem hn hl hd,eq_sum_J hP hh,sum_mul]
  simp only [smul_mul_assoc]
  rw [jackForm_sum_smul_left,sum_eq_single_of_mem η (MacCongruence.mem_sizeEq.mpr rfl)]
  · rw [derivative_coefficient hP,if_pos m.strip]; rfl
  intro ρ hρ hne
  rw [derivative_coefficient hP]
  split_ifs with hs
  · have he := MacCongruence.mem_sizeEq.mp hρ
    have hb : b ∈ ρ := by
      by_contra hn
      exact hne (m.predecessor ((SchurFacts.mem_vStrips_iff _ _ _).mp hs).2.1 he hn)
    exact mul_eq_zero_of_right _ (jackPair_zero_corner hP hb hn hl (by rw [he,hd']))
  exact zero_mul _

end ShiftedJack
