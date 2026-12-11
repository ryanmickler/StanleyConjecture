import StanleyConj.UnionKoszulCycleFactors
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# The Hall pairing for the fixed dual kernel

In Haiman's Frobenius formula (§3.9, equation (53)), the coefficient of
a power sum is the class character divided by the centralizer order.
This identifies the geometric output functional with a Hall scalar
product after inserting the two Koszul factors.
-/

namespace UnionCorr.Isospectral
noncomputable section
open Equiv.Perm MvPolynomial SymFun
variable {ι : Type*}
set_option backward.isDefEq.respectTransparency false

/-- For a multiset of positive cycle lengths the denominator `z_ρ` of
Macdonald I §2 is the product of the lengths and the factorials of
their multiplicities, here indexed by natural-valued lengths. -/
private theorem zee_toFinsupp_parts (s : Multiset ℕ+) :
    PowType.zee (Multiset.toFinsupp s) =
      (s.map (fun k : ℕ+ => (k : ℕ))).prod *
        ∏ n ∈ (s.map (fun k : ℕ+ => (k : ℕ))).toFinset, ((s.map (fun k : ℕ+ => (k : ℕ))).count n).factorial := by
  classical
  let ρ := Multiset.toFinsupp s
  have hp : (s.map (fun k : ℕ+ => (k : ℕ))).prod = ρ.prod fun k m => (k : ℕ)^m := by
    induction s using Multiset.induction_on with
    | empty => simp [ρ]
    | cons a s ih =>
      dsimp [ρ] at *
      rw [← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton, Finsupp.prod_add_index'
        (fun k : ℕ+ => pow_zero (k : ℕ)) (fun k => pow_add (k : ℕ)),
        ← ih]
      simp [Finsupp.prod, Finsupp.support_single]
  rw [PowType.zee, Finsupp.prod_mul, hp]
  congr 1
  rw [Multiset.toFinset_map, Finset.prod_image (fun i _ j _ he => PNat.coe_injective he)]
  simp only [Finsupp.prod, Multiset.toFinsupp_apply, Multiset.count_map_eq_count' _ _ PNat.coe_injective]
  rfl

open Classical in
/-- The centralizer order in the Frobenius formula includes the full symmetric
group on the fixed labels. In terms of the nontrivial cycle type this gives
the factor `(n - |support|)!` in the class-size theorem. -/
private theorem permutationPowerType_zee [Fintype ι] (g : Equiv.Perm ι) :
    (permutationPowerType g).zee = (Fintype.card ι - g.cycleType.sum).factorial *
      g.cycleType.prod * ∏ n ∈ g.cycleType.toFinset, (g.cycleType.count n).factorial := by
  classical
  rw [permutationPowerType, zee_toFinsupp_parts,
    MacCongruence.ShiftedInterp.map_val_map_toPNat' (fun _ h => g.partition.parts_pos h),
    parts_partition, ← sum_cycleType]
  let f := Fintype.card ι - g.cycleType.sum
  change (g.cycleType + Multiset.replicate f 1).prod *
    (∏ n ∈ (g.cycleType + Multiset.replicate f 1).toFinset,
      ((g.cycleType + Multiset.replicate f 1).count n).factorial) = f.factorial * _ * _
  have h1 : 1 ∉ g.cycleType := fun h => by have := two_le_of_mem_cycleType h; omega
  have hn : ∀ n ∈ g.cycleType.toFinset, n ≠ 1 := fun n hn he => h1 (he ▸ Multiset.mem_toFinset.mp hn)
  cases hf : f with
  | zero => simp
  | succ m =>
    rw [Multiset.prod_add, Multiset.prod_replicate, one_pow, mul_one, Multiset.toFinset_add,
      Multiset.toFinset_replicate, if_neg (Nat.succ_ne_zero m), Finset.prod_union]
    · simp only [Multiset.count_add, Finset.prod_singleton, Multiset.count_replicate_self,
        Multiset.count_eq_zero.mpr h1, zero_add]
      have hprod : (∏ n ∈ g.cycleType.toFinset,
          (g.cycleType.count n + (Multiset.replicate (m+1) 1).count n).factorial) =
          ∏ n ∈ g.cycleType.toFinset, (g.cycleType.count n).factorial := by
        exact Finset.prod_congr rfl fun n hn' => by rw [Multiset.count_replicate, if_neg (Ne.symm (hn n hn')), add_zero]
      rw [hprod]
      ring
    · simpa using h1

/-- Permutations with the same full cycle type have the same trace on the
monomial fibre. Conjugation acts by changing the labels in its coordinate algebra. -/
private theorem orderedMonomialFibreCharacter_of_powerType_eq [Fintype ι]
    (lam : YoungDiagram) (t : PlaneTorus) {g h : Equiv.Perm ι}
    (he : permutationPowerType g = permutationPowerType h) :
    orderedMonomialFibreCharacter lam t g = orderedMonomialFibreCharacter lam t h := by
  obtain ⟨u, hu⟩ := isConj_iff.mp (permutationPowerType_eq_iff_isConj.mp he)
  rw [← hu, ← Equiv.permCongr_eq_mul]
  exact (orderedMonomialFibreCharacter_relabel lam u t g).symm

/-- The power-sum coefficient of the geometric Frobenius series, multiplied by
the centralizer order `z_ρ`, recovers the trace on any permutation of type `ρ`.
This is class-size inversion of Haiman (2001), §3.9, equation (53). -/
theorem fibreFrobenius_coeff_mul_zee [Fintype ι] (lam : YoungDiagram) (t : PlaneTorus)
    (g : Equiv.Perm ι) :
    coeff (permutationPowerType g) (fibreFrobenius lam t ι) * ((permutationPowerType g).zee : ℂ) =
      orderedMonomialFibreCharacter lam t g := by
  classical
  let ρ := permutationPowerType g
  let χ : Equiv.Perm ι → ℂ := orderedMonomialFibreCharacter lam t
  let S := Finset.univ.filter fun h : Equiv.Perm ι => IsConj g h
  have hcard : S.card * ρ.zee = Fintype.card (Equiv.Perm ι) := by
    simpa only [S, ρ, permutationPowerType_zee, Fintype.card_perm,
      Nat.card_eq_fintype_card, Fintype.card_subtype, Set.mem_ofPred_eq] using card_isConj_mul_eq g
  have hterm (h : Equiv.Perm ι) : coeff ρ (χ h • pMon (permutationPowerType h)) =
      if IsConj g h then χ g else 0 := by
    rw [coeff_smul, pMon, coeff_monomial]
    by_cases hc : IsConj g h
    · have he := permutationPowerType_eq_iff_isConj.mpr hc
      rw [if_pos hc, if_pos (show permutationPowerType h = ρ from he.symm), smul_eq_mul, mul_one]
      exact (orderedMonomialFibreCharacter_of_powerType_eq lam t he).symm
    · have he : permutationPowerType h ≠ ρ := fun he => hc (permutationPowerType_eq_iff_isConj.mp he.symm)
      rw [if_neg hc, if_neg he, smul_zero]
  change coeff ρ (fibreFrobenius lam t ι) * (ρ.zee : ℂ) = χ g
  rw [fibreFrobenius, coeff_smul, coeff_sum, smul_eq_mul]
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

/-- Inversion preserves the full cycle type, including all fixed labels.
It therefore preserves the character of each ordered monomial fibre. -/
private theorem permutationPowerType_inv [Fintype ι] (g : Equiv.Perm ι) :
    permutationPowerType g⁻¹ = permutationPowerType g := by
  classical
  simp [permutationPowerType, parts_partition, cycleType_inv, support_inv]


/-- On the entire homogeneous component of degree `n`, the geometric output
functional is the Hall pairing with the output fibre series on `n` labels
after the two substitutions `X ↦ (1-tᵢ)X`. The formula follows by class-size
inversion of Haiman's Frobenius formula and the two-coordinate Koszul determinant. -/
theorem outputFibreFunctional_eq_hallForm (lam : YoungDiagram) (t : PlaneTorus)
    {n : ℕ} {f : SymFun ℂ} (hf : SymFun.IsHomogeneous f n) :
    outputFibreFunctional lam t f =
      hallForm f (koszulPlethysm (t 0) (koszulPlethysm (t 1) (fibreFrobenius lam t (Fin n)))) := by
  classical
  let L := outputFibreFunctional lam t
  have hex : L f = ∑ ρ ∈ f.support, coeff ρ f * L (pMon ρ) := by
    conv_lhs => rw [f.as_sum, map_sum]
    apply Finset.sum_congr rfl
    intro ρ _
    have hm (a : ℂ) : monomial ρ a = a • (pMon ρ : SymFun ℂ) := by simp [pMon, smul_monomial]
    rw [hm, map_smul, smul_eq_mul]
  change L f = _
  rw [hex, hallForm, diagForm]
  apply Finset.sum_congr rfl
  intro ρ hρ
  have hn : PowType.size ρ = n := (MacCongruence.weight_eq_size ρ).symm.trans (hf (mem_support_iff.mp hρ))
  have hg : ∃ g : Equiv.Perm (Fin n), permutationPowerType g = ρ := by
    rw [← hn]; exact exists_permutationPowerType ρ
  obtain ⟨g, rfl⟩ := hg
  have he := fibreFrobenius_coeff_mul_zee lam t g
  have hi := permutationPowerType_inv g
  change coeff _ f * outputFibreFunctional lam t (pMon _) = _
  rw [outputFibreFunctional_pMon, outputPermutationWeight, orderedKoszulDet_eq_cycleFactors,
    hi, orderedMonomialFibreCharacter_of_powerType_eq lam t hi, ← he,
    coeff_koszulPlethysm, coeff_koszulPlethysm]
  ring


end
end UnionCorr.Isospectral
