import StanleyConj.DolegaMultiplicity
import StanleyConj.DolegaEndpointsProjector
import StanleyConj.UnionFibreHallPairing
import StanleyConj.GenKTTSchur

/-!
# Frobenius characteristics of representations of the symmetric group

This file computes with the Frobenius characteristic of a finite-dimensional representation of the
symmetric group on a finite set. The coefficient of a power-sum monomial recovers the character. The
Hall product of two characteristics is the dimension of the space of equivariant maps. The trivial
representation has the complete function as its characteristic, by the power-sum expansion in
Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., I (2.14′), p. 25.
-/

namespace Dolega.Endpoints.Schur
noncomputable section

open Equiv Equiv.Perm MvPolynomial SymFun UnionCorr.Isospectral Finset CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {ι : Type}

/-- For a class function χ, the coefficient of the power-sum monomial of g in the Frobenius
characteristic, times the order of the centralizer of g, is χ(g). -/
theorem coeff_frobenius [Fintype ι] (χ : Perm ι → ℂ)
    (hχ : ∀ g h, IsConj g h → χ g = χ h) (g : Perm ι) :
    coeff (permutationPowerType g) (frobenius χ) * ((permutationPowerType g).zee : ℂ) = χ g := by
  classical
  let ρ := permutationPowerType g
  let S := Finset.univ.filter fun h : Equiv.Perm ι => IsConj g h
  have hcard : S.card * ρ.zee = Fintype.card (Equiv.Perm ι) := by
    simpa only [S, ρ, permutationPowerType_zee, Fintype.card_perm,
      Nat.card_eq_fintype_card, Fintype.card_subtype, Set.mem_ofPred_eq] using card_isConj_mul_eq g
  have hterm (h : Equiv.Perm ι) : coeff ρ (χ h • pMon (permutationPowerType h)) =
      if IsConj g h then χ g else 0 := by
    rw [coeff_smul, pMon, coeff_monomial]
    by_cases hc : IsConj g h
    · have he := permutationPowerType_eq_iff_isConj.mpr hc
      rw [ite_eq_left hc, ite_eq_left (show permutationPowerType h = ρ from he.symm), smul_eq_mul, mul_one]
      exact (hχ g h hc).symm
    · have he : permutationPowerType h ≠ ρ := fun he => hc (permutationPowerType_eq_iff_isConj.mp he.symm)
      rw [ite_eq_right hc, ite_eq_right he, smul_zero]
  change coeff ρ (frobenius χ) * (ρ.zee : ℂ) = χ g
  rw [frobenius, coeff_smul, coeff_sum, smul_eq_mul]
  change (Fintype.card (Equiv.Perm ι) : ℂ)⁻¹ *
    (∑ h : Equiv.Perm ι, coeff ρ (χ h • pMon (permutationPowerType h))) * (ρ.zee : ℂ) = χ g
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (Fintype.card (Equiv.Perm ι) : ℂ)⁻¹ * ((S.card : ℂ) * χ g) * (ρ.zee : ℂ) = χ g
  have hc : (S.card : ℂ) * (ρ.zee : ℂ) = (Fintype.card (Equiv.Perm ι) : ℂ) := by exact_mod_cast hcard
  have hn : (Fintype.card (Equiv.Perm ι) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    _ = (Fintype.card (Equiv.Perm ι) : ℂ)⁻¹ * ((S.card : ℂ) * (ρ.zee : ℂ)) * χ g := by ring
    _ = _ := by rw [hc, inv_mul_cancel₀ hn, one_mul]

/-- A permutation and its inverse have the same cycle type. -/
theorem powerType_inv [Fintype ι] (g : Equiv.Perm ι) :
    permutationPowerType g⁻¹ = permutationPowerType g := by
  classical
  simp [permutationPowerType, parts_partition, cycleType_inv, support_inv]

variable [Fintype ι]

/-- The Frobenius characteristic of a representation of the permutations of a finite set. -/
def ch (V : FDRep ℂ (Perm ι)) : SymFun ℂ := frobenius V.character

/-- The Hall product with the power-sum monomial of g is the trace of the inverse of g. -/
theorem hall_ch (V : FDRep ℂ (Perm ι)) (g : Perm ι) :
    hallForm (pMon (permutationPowerType g)) (ch V) = V.character g⁻¹ := by
  have hc (a b : Perm ι) (h : IsConj a b) : V.character a = V.character b := by
    obtain ⟨x, rfl⟩ := isConj_iff.mp h
    exact (V.char_conj _ _).symm
  have he := coeff_frobenius V.character hc g⁻¹
  rw [powerType_inv] at he
  rw [← he]
  simp [ch, hallForm, diagForm, pMon, support_monomial, coeff_monomial, mul_comm]

/-- The Hall product of the characteristics of two representations is the dimension of the space of
equivariant maps between them. -/
theorem hall_ch_ch (V W : FDRep ℂ (Perm ι)) :
    hallForm (ch W) (ch V) = (Module.finrank ℂ (V ⟶ W) : ℂ) := by
  let _ : Invertible (Nat.card (Perm ι) : ℂ) :=
    invertibleOfNonzero (by rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_pos.ne')
  have h := FDRep.scalar_product_char_eq_finrank_equivariant V W
  rw [Nat.card_eq_fintype_card] at h
  have he := hall_ch V
  unfold hallForm at he
  change hallForm (frobenius W.character) (ch V) = _
  rw [frobenius, hallForm, diagForm_comm, diagForm_smul_right,
    diagForm_comm, diagForm_sum_smul_left]
  simp_rw [he]
  exact h

/-- The average of the power-sum monomials does not depend on the enumeration of the group. -/
theorem constant_average [e : Fintype (Perm ι)] :
    (Fintype.card (Perm ι) : ℂ)⁻¹ •
      ∑ g : Perm ι, (pMon (permutationPowerType g) : SymFun ℂ) =
      frobenius (fun _ : Perm ι => (1 : ℂ)) := by
  let d : Fintype (Perm ι) := by clear e; infer_instance
  rw [Subsingleton.elim e d, frobenius]
  simp only [one_smul]

set_option maxHeartbeats 650000 in
/-- The complete function of degree n is the average of the power-sum monomials over the
permutations of n labels. The proof uses the expansion of the complete functions in Macdonald,
*Symmetric Functions and Hall Polynomials*, 2nd ed., I (2.14′), p. 25, proved in the library. -/
theorem average_pMon (n : ℕ) :
    (Fintype.card (Perm (Fin n)) : ℂ)⁻¹ •
      ∑ g : Perm (Fin n), (pMon (permutationPowerType g) : SymFun ℂ) = hFun n := by
  let χ := fun _ : Perm (Fin n) => (1 : ℂ)
  rw [constant_average]
  change frobenius χ = hFun n
  have hf : SymFun.IsHomogeneous (frobenius χ) n := by
    let M := weightedHomogeneousSubmodule ℂ (fun k : ℕ+ => (k : ℕ)) n
    change frobenius χ ∈ M
    apply M.smul_mem
    apply M.sum_mem
    intro g _
    apply M.smul_mem
    exact isWeightedHomogeneous_monomial _ _ _
      ((MacCongruence.weight_eq_size _).trans ((permutationPowerType_size g).trans (Fintype.card_fin n)))
  ext ρ
  by_cases h : PowType.size ρ = n
  · have hg : ∃ g : Perm (Fin n), permutationPowerType g = ρ := by
      rw [← h]
      exact exists_permutationPowerType ρ
    obtain ⟨g, rfl⟩ := hg
    have hc := coeff_frobenius χ (fun _ _ _ => rfl) g
    have hh := congrArg (algebraMap ℚ ℂ)
      (UnionCorr.KTT.macdonald1995_i_eq_2_14_prime_h_power_sum_coeff n _
        ((MacCongruence.weight_eq_size _).trans h))
    rw [map_mul, map_natCast, map_one, ← coeff_map, map_hFun] at hh
    exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hh) (hc.trans hh.symm)
  · have hw := mt ((MacCongruence.weight_eq_size ρ).symm.trans ·) h
    exact (not_ne_iff.mp (mt (@hf ρ) hw)).trans
      (not_ne_iff.mp (mt (@isHomogeneous_hFun ℂ _ n ρ) hw)).symm

end
end Dolega.Endpoints.Schur
