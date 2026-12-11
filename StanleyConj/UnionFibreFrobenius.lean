import StanleyConj.UnionFixedFibreCharacter
import StanleyConj.ShiftedMacExistence
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Frobenius characteristics for the block restriction

Haiman's equation (53) in §3.9 of *Hilbert schemes, polygraphs, and the
Macdonald positivity conjecture* expands the Frobenius characteristic in
power sums by averaging over all permutations. A fixed label contributes
a part of size one. Juxtaposing the input permutations adds their full
cycle types, which turns the product of the two Frobenius characteristics
into a block average.
-/

namespace UnionCorr.Isospectral
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Equiv.Perm
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

open Classical in
/-- The exponent of the power sum associated to a permutation in the
Frobenius formula. Its parts include every singleton cycle. -/
def permutationPowerType (g : Equiv.Perm ι) : PowType :=
  (g.partition.parts.map Nat.toPNat').toFinsupp

/-- The weighted degree of the cycle monomial equals the number of labels. -/
theorem permutationPowerType_size (g : Equiv.Perm ι) :
    (permutationPowerType g).size = Fintype.card ι := by
  classical
  rw [permutationPowerType, MacCongruence.ShiftedInterp.size_toFinsupp,
    MacCongruence.ShiftedInterp.map_val_map_toPNat' (fun _ h => g.partition.parts_pos h),
    g.partition.parts_sum]

/-- On a fixed label set the exponent of the cycle monomial is a complete
invariant for conjugacy, also when some or all labels are fixed. -/
theorem permutationPowerType_eq_iff_isConj {g h : Equiv.Perm ι} :
    permutationPowerType g = permutationPowerType h ↔ IsConj g h := by
  classical
  rw [Equiv.Perm.partition_eq_of_isConj]
  constructor
  · intro he
    have hparts := congrArg (Multiset.map (fun k : ℕ+ => (k : ℕ))) (Multiset.toFinsupp.injective he)
    rw [MacCongruence.ShiftedInterp.map_val_map_toPNat' (fun _ h => g.partition.parts_pos h),
      MacCongruence.ShiftedInterp.map_val_map_toPNat' (fun _ hx => h.partition.parts_pos hx)] at hparts
    exact Nat.Partition.ext_iff.mpr hparts
  · intro he
    simp only [permutationPowerType, he]

/-- Juxtaposition of permutations concatenates their cycle partitions.
The support counts the nontrivial cycles, and the remaining labels give
the singleton parts independently in each block. -/
theorem permutationPowerType_sumCongr (g : Equiv.Perm ι) (h : Equiv.Perm κ) :
    permutationPowerType (g.sumCongr h) = permutationPowerType g + permutationPowerType h := by
  classical
  let : DecidableEq (ι ⊕ κ) := Classical.decEq _
  let l := g.extendDomain (Equiv.sumIsLeft (α := ι) (β := κ)).symm
  let r := h.extendDomain (Equiv.sumIsRight (α := ι) (β := κ)).symm
  have hli (i : ι) : l (Sum.inl i) = Sum.inl (g i) := g.extendDomain_apply_image _ i
  have hlr (j : κ) : l (Sum.inr j) = Sum.inr j := g.extendDomain_apply_not_subtype _ (by simp)
  have hri (i : ι) : r (Sum.inl i) = Sum.inl i := h.extendDomain_apply_not_subtype _ (by simp)
  have hrr (j : κ) : r (Sum.inr j) = Sum.inr (h j) := h.extendDomain_apply_image _ j
  have hm : g.sumCongr h = l * r := by
    ext (i | j) <;> simp [Equiv.Perm.mul_apply, hli, hlr, hri, hrr]
  have hd : Equiv.Perm.Disjoint l r := fun x => by
    cases x with
    | inl i => exact Or.inr (hri i)
    | inr j => exact Or.inl (hlr j)
  have hcy : (g.sumCongr h).cycleType = g.cycleType + h.cycleType := by
    rw [hm, hd.cycleType_mul, cycleType_extendDomain, cycleType_extendDomain]
  have hfix : Fintype.card (ι ⊕ κ) - (g.sumCongr h).support.card =
      (Fintype.card ι - g.support.card) + (Fintype.card κ - h.support.card) := by
    rw [← sum_cycleType, hcy, Multiset.sum_add, sum_cycleType, sum_cycleType, Fintype.card_sum]
    have := g.support.card_le_univ
    have := h.support.card_le_univ
    omega
  have he : (g.sumCongr h).partition.parts = g.partition.parts + h.partition.parts := by
    simp only [parts_partition, hcy, hfix, Multiset.replicate_add]
    ac_rfl
  simp only [permutationPowerType, he, Multiset.map_add, map_add]

open Classical in
/-- The Frobenius characteristic evaluated at a torus parameter, written in
the project's power-sum basis using Haiman (2001), §3.9, equation (53). -/
def fibreFrobenius (lam : YoungDiagram) (t : PlaneTorus) (ι : Type*) [Fintype ι] : SymFun ℂ :=
  (Fintype.card (Equiv.Perm ι) : ℂ)⁻¹ • ∑ g : Equiv.Perm ι,
    orderedMonomialFibreCharacter lam t g • SymFun.pMon (permutationPowerType g)

/-- The Frobenius characteristic is homogeneous of degree the number of
labels in the power-sum grading. Thus for a label per box it lies in the
homogeneous component containing Haiman's modified Macdonald function. -/
theorem fibreFrobenius_homogeneous (lam : YoungDiagram) (t : PlaneTorus) (ι : Type*) [Fintype ι] :
    SymFun.IsHomogeneous (fibreFrobenius lam t ι) (Fintype.card ι) := by
  classical
  let M := MvPolynomial.weightedHomogeneousSubmodule ℂ (fun k : ℕ+ => (k : ℕ)) (Fintype.card ι)
  change fibreFrobenius lam t ι ∈ M
  apply M.smul_mem
  apply M.sum_mem
  intro g _
  apply M.smul_mem
  exact MvPolynomial.isWeightedHomogeneous_monomial _ _ _
    ((MacCongruence.weight_eq_size _).trans (permutationPowerType_size g))

section TrivialCharacter
variable (lam : YoungDiagram)
local notation "p" => monomialChartPoint lam
local notation "I" => orderedSpectrumFibreIdeal lam ι p
local notation "A" => MvPolynomial (ι × Fin 2) ℂ ⧸ I

open Classical in
/-- With one label per box the trivial permutation representation occurs
once, in torus weight zero. Equivalently, Haiman's normalized permutation
average of the joint characters equals one for every plane scaling.
This is the normalization condition in the proof of (56) in §3.9. -/
theorem orderedMonomialFibreCharacter_average (t : PlaneTorus)
    (hn : Fintype.card ι = lam.size) :
    (Fintype.card (Equiv.Perm ι) : ℂ)⁻¹ * ∑ g : Equiv.Perm ι,
      orderedMonomialFibreCharacter lam t g = 1 := by
  classical
  let S := orderedQuotientTorusEquiv I (orderedSpectrumFibreIdeal_homogeneous lam ι) t
  let c := (Fintype.card (Equiv.Perm ι) : ℂ)⁻¹
  let r : Module.End ℂ A := c • ∑ g : Equiv.Perm ι, (orderedSpectrumFibreRelabel g p).toLinearMap
  let ℓ : A →ₗ[ℂ] ℂ := (Module.finrank ℂ A : ℂ)⁻¹ • Algebra.trace ℂ A
  let _ : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr
    (orderedSpectrumFibreIdeal_ne_top_of_card p (hn.trans (Fintype.card_coe lam.cells).symm))
  let _ : Module.Finite ℂ A := orderedSpectrumFibre_finite p
  have hdim : (Module.finrank ℂ A : ℂ) ≠ 0 := by
    exact_mod_cast ((Module.finrank_pos_iff_of_free ℂ A).mpr inferInstance).ne'
  have hℓ (b : ℂ) : ℓ (algebraMap ℂ A b) = b := by
    change (Module.finrank ℂ A : ℂ)⁻¹ * Algebra.trace ℂ A (algebraMap ℂ A b) = b
    rw [Algebra.trace_algebraMap, nsmul_eq_mul, inv_mul_cancel_left₀ hdim]
  have happly (x : A) : r x = c • ∑ g : Equiv.Perm ι, orderedSpectrumFibreRelabel g p x := by
    simp only [r, LinearMap.smul_apply, LinearMap.sum_apply]
    rfl
  have h1 : r 1 = 1 := by
    rw [happly]
    simp [c, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Fintype.card_ne_zero]
  have hr : S.toLinearMap.comp r = (ℓ.comp r).smulRight 1 := by
    apply LinearMap.ext
    intro x
    obtain ⟨a, ha⟩ := orderedSpectrumFibre_average_eq_scalar (ι := ι) p x
    have hx : algebraMap ℂ A a = r x := by
      rw [happly]
      exact ha
    change S (r x) = ℓ (r x) • 1
    rw [← hx, S.commutes, hℓ, Algebra.algebraMap_eq_smul_one]
  have he : c • ∑ g : Equiv.Perm ι, (orderedMonomialFibreAction lam t g).toLinearMap =
      S.toLinearMap.comp r := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, happly, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    rfl
  change c • ∑ g : Equiv.Perm ι, LinearMap.trace ℂ A (orderedMonomialFibreAction lam t g).toLinearMap = 1
  rw [← map_sum, ← map_smul, he, hr, LinearMap.trace_smulRight, LinearMap.comp_apply, h1]
  simpa using hℓ 1

end TrivialCharacter

/-- Evaluation of the ordered-fibre Frobenius characteristic at the
one-letter alphabet `{1}` is one. In power-sum coordinates every `p_k`
evaluates to one, so this is exactly the trivial-character average. -/
theorem fibreFrobenius_eval_one (lam : YoungDiagram) (t : PlaneTorus)
    (hn : Fintype.card ι = lam.size) :
    MvPolynomial.aeval (fun _ : ℕ+ => (1 : ℂ)) (fibreFrobenius lam t ι) = 1 := by
  classical
  simpa [fibreFrobenius, map_smul, SymFun.pMon, MvPolynomial.aeval_monomial, Finsupp.prod,
    map_sum, smul_eq_mul] using orderedMonomialFibreCharacter_average lam t hn

/-- The Frobenius series for one label is `p₁` for any torus parameter.
There is a single cycle and its character is one by invariant normalization. -/
theorem fibreFrobenius_of_size_one {κ : YoungDiagram} (hk : κ.size = 1) (t : PlaneTorus) :
    fibreFrobenius κ t (Fin κ.size) = MvPolynomial.X 1 := by
  rw [hk]
  classical
  have hs (g : Equiv.Perm (Fin 1)) : permutationPowerType g = Finsupp.single 1 1 := by
    have he : g = 1 := Subsingleton.elim _ _
    simp [permutationPowerType, he, Nat.toPNat']
    rfl
  have hn : Fintype.card (Fin 1) = κ.size := by simp [hk]
  have hav := orderedMonomialFibreCharacter_average κ t hn
  rw [fibreFrobenius]
  simp only [hs, ← Finset.sum_smul, smul_smul, hav, one_smul, SymFun.pMon, MvPolynomial.X]

/-- For the empty partition with no labels the entire Frobenius series is
the constant one. The empty permutation has no cycles and the invariant
normalization computes its only character. -/
theorem fibreFrobenius_empty (t : PlaneTorus) (ι : Type*) [Fintype ι] [IsEmpty ι] :
    fibreFrobenius ⊥ t ι = 1 := by
  classical
  have hs (g : Equiv.Perm ι) : permutationPowerType g = 0 := by
    simpa only [← PowType.size_eq_zero_iff, permutationPowerType_size] using Fintype.card_eq_zero
  have h := orderedMonomialFibreCharacter_average (ι := ι) ⊥ t
    (by simp [YoungDiagram.size])
  rw [fibreFrobenius]
  simp only [hs, SymFun.pMon_zero, ← Finset.sum_smul, smul_smul, h, one_smul]

open Classical in
/-- The product of the two fibre Frobenius characteristics has a single
block-group average in the power-sum basis. Each term uses the cycle
monomial of the output permutation on the disjoint union of labels. -/
theorem fibreFrobenius_mul (μ ν : YoungDiagram) (t : PlaneTorus) :
    fibreFrobenius μ t ι * fibreFrobenius ν t κ =
      (Fintype.card (Equiv.Perm ι × Equiv.Perm κ) : ℂ)⁻¹ •
        ∑ g : Equiv.Perm ι × Equiv.Perm κ,
          (orderedMonomialFibreCharacter μ t g.1 * orderedMonomialFibreCharacter ν t g.2) •
            SymFun.pMon (permutationPowerType (g.1.sumCongr g.2)) := by
  classical
  rw [fibreFrobenius, fibreFrobenius, smul_mul_smul_comm, Fintype.card_prod, Nat.cast_mul, mul_inv]
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [smul_mul_smul_comm, permutationPowerType_sumCongr]
  simp [SymFun.pMon, MvPolynomial.monomial_mul]

/-- Relabelling a permutation preserves its full cycle monomial, including
the singleton cycles. Extending the domain onto the whole target label
set preserves the nontrivial cycle lengths. -/
theorem permutationPowerType_relabel (e : ι ≃ κ) (g : Equiv.Perm ι) :
    permutationPowerType (e.permCongr g) = permutationPowerType g := by
  classical
  let f := e.trans (Equiv.Set.univ κ).symm
  have he : e.permCongr g = g.extendDomain f := by
    ext j
    obtain ⟨i, rfl⟩ := e.surjective j
    simpa [f] using (g.extendDomain_apply_image f i).symm
  have hc : (e.permCongr g).cycleType = g.cycleType := by rw [he, cycleType_extendDomain]
  simp only [permutationPowerType, parts_partition, ← sum_cycleType, hc, Fintype.card_congr e]

/-- The output contribution attached to a permutation in the dual block
average. Its determinant records the exterior directions and its character
records the output ordered algebra, both at the inverse permutation. -/
def outputPermutationWeight (lam : YoungDiagram) (t : PlaneTorus) (g : Equiv.Perm ι) : ℂ :=
  LinearMap.det (1 - orderedKoszulDirections t g⁻¹) * orderedMonomialFibreCharacter lam t g⁻¹

/-- The output contribution depends only on the isomorphism class of a
finite set with a permutation. This permits one functional to apply to
all decompositions of a label set into two input blocks. -/
theorem outputPermutationWeight_relabel (lam : YoungDiagram) (t : PlaneTorus)
    (e : ι ≃ κ) (g : Equiv.Perm ι) :
    outputPermutationWeight lam t (e.permCongr g) = outputPermutationWeight lam t g := by
  have hi : (e.permCongr g)⁻¹ = e.permCongr g⁻¹ := (e.permCongrHom.map_inv g).symm
  rw [outputPermutationWeight, hi, orderedKoszulDet_relabel, orderedMonomialFibreCharacter_relabel]
  rfl

/-- The output weight as a function of the power-sum exponent. We choose a
representative on a standard label set of the indicated size. The relabelling
and conjugacy lemmas make its value independent of the choice. -/
private def outputPowerTypeWeight (lam : YoungDiagram) (t : PlaneTorus) (ρ : PowType) : ℂ := by
  classical
  exact if h : ∃ g : Equiv.Perm (Fin ρ.size), permutationPowerType g = ρ
    then outputPermutationWeight lam t h.choose else 0

/-- Evaluating the power-sum weight on the full cycle type of an actual
permutation recovers its output contribution on the original label set. -/
private theorem outputPowerTypeWeight_perm (lam : YoungDiagram) (t : PlaneTorus) (g : Equiv.Perm ι) :
    outputPowerTypeWeight lam t (permutationPowerType g) = outputPermutationWeight lam t g := by
  classical
  let e := Fintype.equivFinOfCardEq (permutationPowerType_size g).symm
  have he := permutationPowerType_relabel e g
  have h : ∃ h : Equiv.Perm (Fin (permutationPowerType g).size),
      permutationPowerType h = permutationPowerType g := ⟨_, he⟩
  rw [outputPowerTypeWeight, dif_pos h]
  have hc := permutationPowerType_eq_iff_isConj.mp (h.choose_spec.trans he.symm)
  obtain ⟨u, hu⟩ := isConj_iff.mp hc
  rw [← outputPermutationWeight_relabel lam t e g, ← hu, ← Equiv.permCongr_eq_mul,
    outputPermutationWeight_relabel]

/-- The output monomial ideal defines a linear functional on symmetric
functions. On a power sum it weights the inverse cycle permutation by
the output character and the Koszul determinant. The input labels do
not occur in the definition. -/
def outputFibreFunctional (lam : YoungDiagram) (t : PlaneTorus) : SymFun ℂ →ₗ[ℂ] ℂ :=
  (MvPolynomial.basisMonomials ℕ+ ℂ).constr ℂ (outputPowerTypeWeight lam t)

/-- On the power sum of a permutation the output functional is its
actual geometric output factor, for every finite choice of labels. -/
theorem outputFibreFunctional_pMon (lam : YoungDiagram) (t : PlaneTorus) (g : Equiv.Perm ι) :
    outputFibreFunctional lam t (SymFun.pMon (permutationPowerType g)) =
      outputPermutationWeight lam t g := by
  change (MvPolynomial.basisMonomials ℕ+ ℂ).constr ℂ _ ((MvPolynomial.basisMonomials ℕ+ ℂ) _) = _
  rw [Module.Basis.constr_basis, outputPowerTypeWeight_perm]

/-- The degree-zero output functional sends one to one. There are no Koszul
directions for the empty label set and the empty fibre has its sole trivial
character. -/
theorem outputFibreFunctional_empty_one (t : PlaneTorus) : outputFibreFunctional ⊥ t 1 = 1 := by
  classical
  let g : Equiv.Perm (Fin 0) := 1
  have hs : permutationPowerType g = 0 :=
    (PowType.size_eq_zero_iff _).mp (by simp [permutationPowerType_size])
  have hχ := orderedMonomialFibreCharacter_average (ι := Fin 0) ⊥ t (by simp [YoungDiagram.size])
  have hc : orderedMonomialFibreCharacter ⊥ t g⁻¹ = 1 := by
    simpa only [Fintype.sum_unique, Fintype.card_unique, Nat.cast_one, inv_one, one_mul,
      Subsingleton.elim (default : Equiv.Perm (Fin 0)) g⁻¹] using hχ
  rw [← SymFun.pMon_zero, ← hs, outputFibreFunctional_pMon, outputPermutationWeight, hc,
    Subsingleton.elim (1 - orderedKoszulDirections t g⁻¹) 1, map_one, mul_one]

/-- The Euler trace on the homology of the ordered dual kernel is the
output functional evaluated on the ordinary product of the two fibre
Frobenius characteristics. This puts the fixed complex in the ring of
symmetric functions appearing in Haiman's equation (56). -/
theorem fixedDualHomology_eulerTrace_eq_frobeniusProduct (μ ν lam : YoungDiagram) (t : PlaneTorus) :
    let m := 2 * (Fintype.card ι + Fintype.card κ)
    ∑ n ∈ Finset.range (m+1), (-1 : ℂ)^n * LinearMap.trace ℂ _
        (fixedDualHomologyTorus (ι := ι) (κ := κ) μ ν lam n t) =
      outputFibreFunctional lam t (fibreFrobenius μ t⁻¹ ι * fibreFrobenius ν t⁻¹ κ) := by
  classical
  intro m
  rw [fixedDualHomology_eulerTrace_eq_fibreCharacters, fibreFrobenius_mul, map_smul, map_sum]
  simp only [map_smul, outputFibreFunctional_pMon, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  change _ = _ * (LinearMap.det (1 - blockKoszulDirections t g) *
    orderedMonomialFibreCharacter lam t (g.1⁻¹.sumCongr g.2⁻¹))
  ring

end
end UnionCorr.Isospectral
